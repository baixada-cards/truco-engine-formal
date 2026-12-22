"""Black-box differential checks. A frame can contain any bytes, including LF."""
import json
from pathlib import Path
import subprocess as sp

HERE = Path(__file__).resolve().parent
INVALID = "INVALID_INITIAL_STATE"


def samples(spec):
    init = b'{"op":"init","dealer":1,"score":{"0":3,"1":4}}'
    yield init, None
    for end in range(len(init)):
        yield init[:end], INVALID
    for extra in (b"\0", b"[]", b"{}", b",", b" \xfe", b"\r\ntrue"):
        yield init + extra, INVALID
    for space in (b" ", b"\n", b"\r\n", b"\t", b" \n\t "):
        yield space + init.replace(b",", b"," + space) + space, None
    for token in (b"-0", b"1.0", b"1E0", b"1.2e1", b"01", b"+1", b"1.", b".1", b"1e+",
                  b"1e999", b"00", b"0x0", b"1e-999", b"0e45", b"18446744073709551616"):
        yield init.replace(b":1,", b":" + token + b","), INVALID
    for depth in (1, 50, 125, 126, 127, 128, 129):
        yield init[:-1] + b',"extra":' + b'['*depth + b'0' + b']'*depth + b'}', (
            None if depth < 127 else INVALID)
    for token, valid in ((b"1e999", False), (b"1e-999", True), (b"1e308", True),
                         (b"1e309", False), (b"1.7976931348623157e308", True)):
        yield init[:-1] + b',"ignored":' + token + b'}', None if valid else INVALID
    yield init.replace(b'"dealer":1', b'"dealer":3,"deal\\u0065r":1'), None
    yield init.replace(b'"dealer":1', b'"dealer":1,"dealer":3'), INVALID
    yield b"\xef\xbb\xbf" + init, INVALID

    seed = spec / "engine/fixtures/hand-resolution/first-round-tie-second-round-win.json"
    state = json.loads(seed.read_text())["initial_state"]
    frame = json.dumps({"op": "load", "state": state}).encode()
    for i in range(256):
        yield frame.replace(b"p0c0", b"prefix" + bytes([i]) + b"suffix"), (
            None if 32 <= i < 128 and i not in (34, 92) else INVALID)
    for text in (b"\x80", b"\xc0\x80", b"\xc1\xbf", b"\xe0\x80\x80", b"\xed\xa0\x80",
                 b"\xf0\x80\x80\xaf", b"\xf4\x90\x80\x80", b"\xf5\x80\x80\x80", b"\xf0\x9f",
                 b"\\ud800", b"\\udfff", b"\\ud800\\ud800", b"\\udfff\\ud800", b"\\u00zz",
                 b"\\x20", b"\\a", b"\n", b"\r", b"\0"):
        yield frame.replace(b"p0c0", text), INVALID
    for text in (b"\\u0000", b"\\u007f", b"\\uD7FF", b"\\uE000", b"\\ud800\\udc00",
                 b"\\udbff\\udfff", b"\\\\ud800", b"\\r\\n", b"\\b\\f\\t", b"\\/\\\\\\\"",
                 "🂡".encode(), "é".encode(), b"\xc2\x80", b"\xf4\x8f\xbf\xbf"):
        yield frame.replace(b"p0c0", text), None


def check_public_raiser(reply, *, legacy_rust=False):
    """Check all three public records against the retained bidding state.

    Only the historical Rust oracle predates the field. Synthesize it there
    from the private test export so comparison still covers the whole reply.
    """
    result = reply["result"]
    current = result["saved"]["current_hand"]
    if current is None:
        return
    state = current["state"]
    pending = state["pending_raise"]
    expected = (pending["raised_by"] if pending is not None else
                None if state["hand_value"] == 1 else state.get("last_raised_by"))
    records = [result["view"]["hand"]] + [
        player["hand"]["public_state"] for player in result["players"]]
    for record in records:
        if legacy_rust:
            assert "last_raised_by" not in record
            record["last_raised_by"] = expected
        actual = record["last_raised_by"]
        assert type(actual) is type(expected) and actual == expected, (actual, expected)


def check_bytes(oracle, spec, *, baseline=False):
    commands = (["lake", "env", "lean", "-DwarningAsError=true", "--run", "Driver.lean", "frames"],
                [oracle, "--frames"])
    streams = dict(cwd=HERE, stdin=sp.PIPE, stdout=sp.PIPE)
    with sp.Popen(commands[0], **streams) as lean, sp.Popen(commands[1], **streams) as rust:
        previous = None
        for count, (data, expected) in enumerate(samples(spec), start=1):
            for proc in (lean, rust):
                proc.stdin.write(len(data).to_bytes(4, "big") + data)
                proc.stdin.flush()
            a, b = (json.loads(proc.stdout.readline()) for proc in (lean, rust))
            check_public_raiser(a)
            check_public_raiser(b, legacy_rust=baseline)
            if a != b or a["error"] != expected:
                raise AssertionError((count, data, a["error"], b["error"], expected, a == b))
            if expected and previous != a["result"]:
                raise AssertionError(("mutated on failure", count, data))
            previous = a["result"]
        for proc in (lean, rust):
            proc.stdin.close()
            assert proc.wait() == 0
    print(f"{count} length-framed byte comparisons", flush=True)
    return count
