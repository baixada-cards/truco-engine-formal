"""Locate locked Rust inputs for Lean. No Rust expressions are translated here."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tarfile
import tomllib

HERE = Path(__file__).resolve().parent
LAKE = HERE / ".lake"
ENGINE = HERE.parent / "truco-engine"
LOCKED = {
    "serde_json": ("1.0.157", "debc07d7854b58dfc9e9b75c1ed833dbc8fa7e5a1458fc0c7e33d217567eb9cc"),
    "serde_core": ("1.0.229", "67dca2c9c51e58a4791a4b1ed58308b39c64224d349a935ab5039aa360942a48"),
}


def cargo(*args):
    return subprocess.check_output(["cargo", *args], cwd=ENGINE)


def write_input(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists() or path.read_bytes() != data:
        path.write_bytes(data)


def sources():
    lock = tomllib.loads((ENGINE / "Cargo.lock").read_text())
    meta = json.loads(cargo("metadata", "--offline", "--locked", "--format-version", "1"))
    for name, (version, checksum) in LOCKED.items():
        entry, = [p for p in lock["package"] if p["name"] == name]
        if (entry["version"], entry["checksum"]) != (version, checksum):
            raise ValueError(f"unreviewed {name} lock entry")
        pkg, = [p for p in meta["packages"] if p["name"] == name and p["version"] == version]
        if name == "serde_json":
            node, = [n for n in meta["resolve"]["nodes"] if n["id"] == pkg["id"]]
            if set(node["features"]) != {"default", "std"}:
                raise ValueError(f"unreviewed serde_json features {node['features']}")
        root = Path(pkg["manifest_path"]).parent
        archive = root.parents[2] / "cache" / root.parent.name / (root.name + ".crate")
        if hashlib.sha256(archive.read_bytes()).hexdigest() != checksum:
            raise ValueError(f"wrong cached archive for {name}")
        with tarfile.open(archive) as crate:
            for member in crate:
                rel = Path(member.name).relative_to(root.name)
                if not member.isfile() or rel.parts[:1] != ("src",):
                    continue
                data = crate.extractfile(member).read()
                if (root / rel).read_bytes() != data:
                    raise ValueError(f"modified registry source {root / rel}")
                write_input(LAKE / name / rel, data)


def compiler_dump(package):
    # Retain the entire function, including declarations, basic blocks and
    # both allocations. Fail closed on a changed or ambiguous MIR layout.
    output = cargo("rustc", "--locked", "--offline", "-p", package, "--lib",
                   "--message-format=json-render-diagnostics", "--", "--emit=mir")
    name = package.replace("-", "_")
    lib, = [Path(f) for event in map(json.loads, output.splitlines())
            if event.get("target", {}).get("name") == name
            for f in event.get("filenames", []) if f.endswith(".rlib")]
    artifact, = [p for p in (lib.parent / "deps").glob(name + "-*.mir")
                 if p.with_name("lib" + p.stem + ".rlib").is_file()
                 and p.with_name("lib" + p.stem + ".rlib").read_bytes() == lib.read_bytes()]
    return artifact.read_bytes()


def mir():
    dump = compiler_dump("serde_json")
    marker = b"\nfn decode_four_hex_digits("
    if dump.count(marker) != 1:
        raise ValueError("expected one hex decoder")
    start = dump.index(marker) + 1
    end = dump.index(b"\nfn ", start)
    write_input(LAKE / "hex.mir", dump[start:end])
    engine = compiler_dump("truco-engine")
    parts = []
    for name in ("MATCH_TARGET", "ELEVEN_AUTO_HAND_VALUE", "INITIAL_HAND_VALUE"):
        line, = [line for line in engine.splitlines(keepends=True)
                 if line.startswith(b"const " + name.encode() + b":")]
        parts.append(line)
    for name in ("is_player", "other_player", "score_triggers_eleven_hand",
                 "both_players_on_eleven", "starting_hand_value",
                 "eleven_hand_decision_player", "score_winner"):
        marker = b"\nfn " + name.encode() + b"("
        if engine.count(marker) != 1:
            raise ValueError(f"expected one MIR definition of {name}")
        start = engine.index(marker) + 1
        end = engine.index(b"\n}\n", start) + 3
        parts.append(engine[start:end])
    write_input(LAKE / "rules.mir", b"".join(parts))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--engine", type=Path, default=ENGINE)
    args = parser.parse_args()
    ENGINE = args.engine.resolve(strict=True)
    sources()
    mir()
    write_input(LAKE / "engine-path", str(ENGINE).encode())
