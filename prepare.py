"""Fetch immutable, public sibling checkouts for a clean CI workspace."""
import json
from pathlib import Path
import re
import subprocess


def prepare():
    pins = json.loads(Path("engine.lock.json").read_text())
    for component in ("engine", "spec"):
        revision = pins[component]
        if not re.fullmatch("[a-f0-9]{40}", revision):
            raise ValueError("Full commit required")
        name = "truco-" + component
        repo = Path("..", name)
        if repo.exists():
            raise FileExistsError(f"Refusing to overwrite {repo}")
        subprocess.run(["git", "init", "-q", repo], check=True)
        git = ["git", "-C", repo]
        url = f"https://github.com/baixada-cards/{name}.git"
        subprocess.run(git + ["fetch", "--depth=1", url, revision], check=True)
        subprocess.run(git + ["checkout", "--detach", revision], check=True)


if __name__ == "__main__":
    prepare()
