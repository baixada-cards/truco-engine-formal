"""Advance only across squash commits with a successful public engine check."""
import json
import re
import subprocess
from pathlib import Path
from urllib.request import Request, urlopen

REPO = "baixada-cards/truco-engine"
LOCK = Path("engine.lock.json")
ENGINE = Path("../truco-engine")


def sha(value):
    if not re.fullmatch("[a-f0-9]{40}", value):
        raise ValueError("Full commit required")
    return value


def api(path):
    request = Request(f"https://api.github.com/repos/{REPO}/{path}",
                      headers={"User-Agent": "Truco-engine-pin-verifier"})
    with urlopen(request, timeout=20) as response:
        return json.load(response)


def git(*args):
    return subprocess.check_output(["git", "-C", ENGINE, *args], text=True).strip()


def verify(commit, tree):
    pulls = api(f"commits/{sha(commit)}/pulls")
    pr, = [p for p in pulls if p["merged_at"] and p["merge_commit_sha"] == commit
           and p["base"]["ref"] == "main" and p["base"]["repo"]["full_name"] == REPO]
    head = sha(pr["head"]["sha"])
    if api(f"git/commits/{head}")["tree"]["sha"] != tree:
        raise ValueError("Merged tree differs from the tested head")
    checks = api(f"commits/{head}/check-runs?check_name=Engine%20proof")
    job, = [j for j in checks["check_runs"] if j["name"] == "Engine proof"
            and j["app"]["id"] == 15368 and j["head_sha"] == head]
    url = re.fullmatch(rf"https://github.com/{REPO}/actions/runs/(\d+)/job/\d+", job["details_url"])
    if not url or job["conclusion"] != "success":
        raise ValueError("Missing successful Engine proof")
    run = api(f"actions/runs/{url[1]}")
    if (run["path"], run["event"], run["head_sha"], run["conclusion"]) != (
            ".github/workflows/verification.yml", "pull_request", head, "success"):
        raise ValueError("Unexpected verification run")
    print(f"Verified {commit} via {job['details_url']}")


def advance():
    old = sha(json.loads(LOCK.read_text())["engine"])
    if not ENGINE.exists():
        subprocess.run(["git", "init", "-q", ENGINE], check=True)
    git("fetch", "--no-tags", f"https://github.com/{REPO}.git", "refs/heads/main")
    head = sha(git("rev-parse", "FETCH_HEAD"))
    if head == old:
        print("Engine already current")
        return
    git("merge-base", "--is-ancestor", old, head)
    for row in git("rev-list", "--reverse", "--parents", f"{old}..{head}").splitlines():
        commit, parent = row.split()
        if parent != old:
            raise ValueError("Nonlinear engine history")
        verify(commit, git("rev-parse", f"{commit}^{{tree}}"))
        old = commit
    spec = json.loads(git("show", f"{head}:spec.lock.json"))
    if old != head or spec["repository"] != "https://github.com/baixada-cards/truco-spec.git":
        raise ValueError("Unexpected revision or spec")
    LOCK.write_text(json.dumps(dict(engine=head, spec=sha(spec["revision"])), indent=2) + "\n")


if __name__ == "__main__":
    advance()
