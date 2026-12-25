#!/usr/bin/env python3
"""Maintain the outer and nested SHA-256 lists. Reads only paths already added to Git."""

from __future__ import annotations

import argparse
import subprocess
import sys

from restore import ROOT, PROJECT, digest


def collect():
    listing = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode("utf-8")
    files = [ROOT / name for name in listing.split("\0") if name]
    if not files or not all(p.is_file() and not p.is_symlink() for p in files):
        raise ValueError("Use a complete checkout with all intended paths added")
    return files


def write(files, directory):
    output = directory / "SHA256SUMS"
    relative = sorted(p.relative_to(directory).as_posix() for p in files
                      if p != output and p.is_relative_to(directory))
    lines = [f"{digest(directory / name)}  {name}\n" for name in relative]
    output.write_text("".join(lines), encoding="utf-8")
    if output not in files:
        files.append(output)
    print(f"Recorded {len(lines)} files in {output.relative_to(ROOT)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", required=True,
                        help="Regenerate inventories from the current files on disk")
    parser.parse_args()
    try:
        paths = collect()
        for root in [PROJECT / "Review", PROJECT, ROOT]:
            write(paths, root)
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
