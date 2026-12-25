#!/usr/bin/env python3
"""Restore pinned dependency sources without contacting GitHub or changing existing checkouts."""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

PROJECT = Path(__file__).resolve().parents[1]
ROOT = PROJECT.parent
DATA = PROJECT / "dependencies"
SPEC_HASH = "503183113627f59ede137c4b60d1e3b544910a441cc27e517101b020df480f0e"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path: Path) -> str:
    require(path.is_file() and not path.is_symlink(), f"Missing regular file: {path.name}")
    result = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            result.update(block)
    return result.hexdigest()


def read_pins() -> list[dict]:
    """The Git commit and URL must agree with the Lake lock, independently of the packs."""
    metadata = DATA / "sources.json"
    require(digest(metadata) == SPEC_HASH, "The package inventory changed")
    spec = json.loads(metadata.read_text(encoding="utf-8"))
    lock = ROOT / "lake-manifest.json"
    require(digest(lock) == spec["lake_manifest_sha256"], "The dependency lock changed")
    upstream = json.loads(lock.read_text(encoding="utf-8"))["packages"]
    pins = spec["packages"]
    require(len(upstream) == len(pins) == len({p["name"] for p in pins}) == 9,
            "Expected nine distinct dependencies")
    for lib, pin in zip(upstream, pins):
        name = pin["name"]
        require(re.fullmatch(r"[A-Za-z0-9_-]+", name), f"Invalid package name: {name}")
        require((name, pin["commit"], pin["url"]) == (lib["name"], lib["rev"], lib["url"]),
                f"Package differs from Lake lock: {name}")
        pack = DATA / "source" / (name + ".pack")
        require(digest(pack) == pin["pack_sha256"] and pack.stat().st_size == pin["pack_bytes"],
                f"Incorrect source pack: {name}")
        require(digest(DATA / "licenses" / (name + ".txt")) == pin["license_sha256"],
                f"Incorrect license: {name}")
    return pins


def offline_environment() -> dict[str, str]:
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR",
                "LAKE_CACHE_DIR", "LAKE_HOME", "LEAN_GITHASH"):
        env.pop(key, None)
    env.update(GIT_ALLOW_PROTOCOL="file", GIT_CONFIG_NOSYSTEM="1",
               GIT_CONFIG_GLOBAL=os.devnull, GIT_TERMINAL_PROMPT="0",
               GIT_NO_REPLACE_OBJECTS="1", LAKE_NO_CACHE="1", PYTHONDONTWRITEBYTECODE="1")
    return env


def git(folder: Path, *args: str, stdin=None) -> str:
    proc = subprocess.run(
        ["git", "-c", "core.autocrlf=false", "-c", "core.hooksPath=/dev/null", *args],
        cwd=folder, env=offline_environment(), stdin=stdin or subprocess.DEVNULL,
        stdout=subprocess.PIPE, check=True)
    return proc.stdout.decode("utf-8").strip()


def validate(directory: Path, pin: dict) -> str:
    name = pin["name"]
    package = directory / name
    require(package.is_dir() and not package.is_symlink() and (package / ".git").is_dir(),
            f"Missing checkout: {name}")
    require(git(package, "rev-parse", "HEAD") == pin["commit"], f"Wrong commit: {name}")
    require(git(package, "rev-parse", "HEAD^{tree}") == pin["tree"], f"Wrong tree: {name}")
    require(git(package, "remote", "get-url", "origin") == pin["url"], f"Wrong origin: {name}")
    require(not git(package, "status", "--porcelain", "--untracked-files=no"),
            f"Tracked files modified in {name}")
    require(digest(package / "LICENSE") == pin["license_sha256"], f"Wrong license: {name}")
    return name


def install_one(directory: Path, pin: dict) -> str:
    name, rev = pin["name"], pin["commit"]
    package = directory / name
    package.mkdir()
    git(package, "init", "--quiet", "--template=")
    git(package, "remote", "add", "origin", pin["url"])
    with (DATA / "source" / (name + ".pack")).open("rb") as src:
        git(package, "index-pack", "--stdin", stdin=src)
    # Each pack contains just the selected commit and its complete file tree.
    (package / ".git" / "shallow").write_text(rev + "\n", encoding="ascii")
    git(package, "-c", "advice.detachedHead=false", "checkout", "--quiet", "--detach", rev)
    git(package, "fsck", "--full", "--no-reflogs", "--no-progress")
    require(not (package / ".lake/build").exists() and not any(package.rglob("*.olean")),
            f"Unexpected compiled Lean files in {name}")
    return validate(directory, pin)


def parallel(action, parent: Path, pins: list[dict]):
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(len(pins), os.cpu_count() or 1)) as pool:
        names = list(pool.map(lambda p: action(parent, p), pins))
    require(names == [p["name"] for p in pins], "Incomplete package list")


def restore(pins: list[dict], root: Path = ROOT):
    """Install in an empty workspace. A repeated call only validates the existing packages."""
    lake = root / ".lake"
    require(not lake.is_symlink(), "Use a real, local .lake directory")
    lake.mkdir(exist_ok=True)
    packages = lake / "packages"
    require(not packages.is_symlink(), "Use a real, local packages directory")
    if packages.exists() and any(packages.iterdir()):
        parallel(validate, packages, pins)
        print("Verified the existing nine pinned checkouts. No files replaced.", flush=True)
        return
    with tempfile.TemporaryDirectory(dir=lake, prefix="prepare-") as staging:
        temp = Path(staging) / "packages"
        temp.mkdir()
        parallel(install_one, temp, pins)
        # Only an absent or empty directory can be replaced.
        require(not packages.is_symlink(), "Unexpected packages symlink")
        temp.rename(packages)
    print("Restored nine upstream source trees. No compiled cache was installed.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-only", action="store_true", help="Inspect archives only")
    args = parser.parse_args()
    pins = read_pins()
    print("Verified Lake lock, nine source packs and nine licenses.", flush=True)
    if not args.check_only:
        restore(pins)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, subprocess.CalledProcessError) as exc:
        sys.exit(f"Dependency restore stopped: {exc}")
