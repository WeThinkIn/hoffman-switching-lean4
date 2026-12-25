"""Build the archived sources separately. Share external dependencies only."""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import zipfile

from proof_data import ARCHIVE, P, ROOT, modules, original_files, read_json
from restore import offline_environment, require


def checked(args, cwd, env):
    result = subprocess.run(args, cwd=cwd, env=env, text=True, capture_output=True)
    if result.returncode:
        raise ValueError(f"Command {args[0]} failed\n{result.stdout}\n{result.stderr}")
    return result.stdout


def external_objects():
    pins = read_json(ROOT / "lake-manifest.json")["packages"]
    paths = [ROOT / ".lake/packages" / pin["name"] / ".lake/build/lib/lean" for pin in pins]
    return [str(p) for p in reversed(paths)]


def compile_supplement(source, objects, mods, workers):
    # A raw 'lean' process sees just the new output directory, locked packages and sysroot.
    env = offline_environment()
    env["LEAN_PATH"] = os.pathsep.join([str(objects), *external_objects()])
    env["LEAN_NUM_THREADS"] = "2"
    sources = {m["name"]: source / m["path"] for m in mods}
    pending = {}
    for name, path in sources.items():
        deps = re.findall(r"^import (\S+)$", path.read_text(encoding="utf-8"), re.M)
        pending[name] = set(deps) & sources.keys()

    def build(name):
        srcroot = source / "Lean" if sources[name].parent.name == "Lean" else source
        out = objects / (name.replace(".", "/") + ".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        checked(["lean", "-R", str(srcroot), "-o", str(out), str(sources[name])], source, env)
        return name

    active, done = set(), set()
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while pending or active:
            for name, deps in list(pending.items()):
                if deps <= done:
                    active.add(pool.submit(build, name))
                    del pending[name]
            require(active, f"Import cycle: {sorted(pending)}")
            finished, active = wait(active, return_when=FIRST_COMPLETED)
            for task in finished:
                done.add(task.result())
    require(done == sources.keys(), "Incomplete rebuild of the supplement")


def compare(workers):
    original_files()
    mods = [m for m in modules() if m["group"] != "review"]
    with tempfile.TemporaryDirectory(prefix="hoffman original ") as folder:
        tmp = Path(folder)
        # The ZIP hash, member names and all original file digests were checked above.
        with zipfile.ZipFile(ARCHIVE) as original:
            original.extractall(tmp)
        source, objects = tmp / "hoffman-supplement", tmp / "objects"
        compile_supplement(source, objects, mods, workers)
        out = checked(["lake", "env", "lean", "--run", "Hoffman_Lean4/scripts/check_declarations.lean",
                       str(objects), str(ROOT / ".lake/build/lib/lean"), *[m["name"] for m in mods]],
                      ROOT, offline_environment())
    return json.loads(out)


if __name__ == "__main__":
    try:
        report = compare(min(6, os.cpu_count() or 1))
        require(report == read_json(P / "verification/Preservation.json"),
                "Preservation counts differ from the published record")
        print(f"Matched {report['types']} types and {report['proof_bodies']} theorem bodies.")
    except (ValueError, OSError, KeyError) as exc:
        sys.exit(f"Comparison failed: {exc}")
