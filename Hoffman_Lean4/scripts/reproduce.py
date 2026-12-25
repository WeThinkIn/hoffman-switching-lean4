#!/usr/bin/env python3
"""Verify the archived proof, new Lean statements, reading indices and executable examples."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import zipfile

from build_indices import build as check_indices
from proof_data import (AUDITS, P, ROOT, inspect_modules, inventory, metric, modules,
                        parse_axioms, pretty, read_json)
from rebuild_baseline import compare
from restore import (digest, offline_environment, parallel, read_pins, require, restore, validate)

LEAN = "leanprover/lean4:v4.33.1"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
PROJECT = "Hoffman_Lean4/"
JSON_ERROR = "A checked report no longer matches the elaborated Lean environment."


def note(message):
    print(message, flush=True)


def command(*args, env, stdin=None, cwd=ROOT, show=False):
    result = subprocess.run(args, cwd=cwd, input=stdin, text=True, encoding="utf-8", env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode or show:
        print(result.stdout, end="", flush=True)
    require(result.returncode == 0, "Command failed: " + " ".join(args))
    return result.stdout


def run_lean(path, env, *args, stdin=None):
    return command("lake", "env", "lean", *args, PROJECT + path, env=env, stdin=stdin)


def audit(mods, env):
    note("Checking the 60 frozen signatures and three sets of axiom reports…")
    reports = {}
    for group, (path, count) in AUDITS.items():
        targets = [e for m in mods if m["group"] == group for e in m["endpoints"]]
        reports.update(parse_axioms(run_lean(path, env), targets))
        note(f"  {group}: {count} reports")
    core = run_lean("CheckModules.lean", env)
    require("CHECKED 55 926 665 " in core, "Original module audit failed")
    audited = {g for g in re.findall(r"^MODULE (\S+) \d+ \d+$", core, re.M)}
    require(audited == {m["name"] for m in mods if m["group"] == "core"}, "Core audit coverage")
    records = [json.loads(line) for line in run_lean("scripts/Inspect.lean", env).splitlines()]
    info = inspect_modules(records, mods)
    require(reports == {t: v["axioms"] for t, v in info["endpoints"].items()},
            "Axiom reports differ between the printed queries and environment inspection")
    require(read_json(P / "verification/Declarations.json") == info, JSON_ERROR)
    note(f"Inspected {len(records)} modules and {info['distinct_names']} distinct local names.")
    raw = run_lean("Review/scripts/definition_closure.lean", env)
    graph = metric([json.loads(line) for line in raw.splitlines()], info)
    require(graph == read_json(P / "Review/verification/StatementDefinitions.json"), JSON_ERROR)
    check_indices(records, info, graph)
    note(f"Recomputed the reading indices and statement dependencies of all {len(reports)} endpoints.")
    return records, info, graph


def examples(env):
    note("Checking downstream contracts, integer identities, exact cycle and threshold tests…")
    run_lean("tests/Contracts.lean", env)
    small = run_lean("tests/Finite.lean", env)
    require("(1, 16, 413)" in small and "cost := 15" in small, "Finite example failed")
    other = run_lean("examples/BoundParts.lean", env)
    require("(16, 32, 10, 210, 442)" in other and "(860161, 2049, 9, 1327106)" in other,
            "Integer subroutines failed")
    for name in ["cycle.py", "threshold.py"]:
        command(sys.executable, "-B", name, env=env, cwd=P, show=True)
    raw = (P / "examples/cycle5.json").read_text(encoding="utf-8")
    cycle = json.loads(run_lean("Select.lean", env, "--run", stdin=raw))
    require(cycle == {"n": 5, "queries": 15, "signs": [1, 1, 1, 1, -1]}, "Cycle output")
    large = json.loads(run_lean("IndexedExample.lean", env, "--run"))
    require(large == {"allSignsPositive": True, "n": 32768, "outputLength": 32768,
                      "queries": 1769479}, "Large indexed example failed")
    batch = json.loads(command(sys.executable, "-B", PROJECT + "tests/selector.py", env=env))
    require(batch == {"exhaustive_orders_1_to_4": 1098, "invalid_inputs_rejected": 4,
                      "larger_examples": 55}, "Incomplete executable coverage")
    note("  Lean selector agrees with the direct implementation on 1,153 matrices.")
    return {"five_cycle": cycle, "indexed_example": large, "selector_cross_checks": batch}


def verify(args):
    proof = inventory()
    note("Source inventory, archived supplement, 70 original Lean files and nine packs match.")
    if args.files_only:
        return
    pins = read_pins()
    if args.offline:
        restore(pins)
        env = offline_environment()
    else:
        env = os.environ.copy()
        for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR"):
            env.pop(key, None)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env.pop("PYTHONOPTIMIZE", None)
    require((ROOT / "lean-toolchain").read_text().strip() == LEAN, "Wrong toolchain")
    version = command("lean", "--version", env=env)
    require("4.33.1," in version and LEAN_COMMIT in version, f"Unexpected toolchain: {version}")
    note(version.strip())
    mods = modules()
    fresh_local = not (ROOT / ".lake/build/lib/lean").exists()
    no_objects = args.offline and not any(
        (ROOT / ".lake/packages" / pin["name"] / ".lake/build").exists() for pin in pins)
    opts = ["--no-cache"] if args.offline else []
    note("Building ReviewRoot and both original import roots…")
    log = command("lake", *opts, "build", env=env, show=args.verbose)
    require("Build completed successfully" in log, "Lake did not complete")
    parallel(validate, ROOT / ".lake/packages", pins)
    built = set(re.findall(r"\] Built ([^\s]+)", log))
    rebuilt = sorted({m["name"] for m in mods} & built)
    note(f"Lake checked 78 local modules, recompiling {len(rebuilt)} in this invocation.")
    records, info, graph = audit(mods, env)
    if args.fresh:
        note("Rebuilding the original supplement independently and comparing elaborated bodies…")
        require(compare(args.workers) == read_json(P / "verification/Preservation.json"),
                "The original declaration comparison changed")
        note("  65 original modules, 1,057 types, 269 definitions and 773 theorem bodies matched.")
    outputs = examples(env)
    if args.fresh:
        note("Replaying ReviewRoot and its full import closure in a fresh kernel…")
        command("lake", "env", "leanchecker", "--fresh", "--verbose", "ReviewRoot", env=env, show=True)
    require(inventory() == proof, "Repository inputs changed during verification")
    summary = {"toolchain": LEAN, "lean_commit": LEAN_COMMIT,
               "dependency_commits": {p["name"]: p["commit"] for p in pins},
               "mode": {"offline": args.offline, "fresh_replay": args.fresh,
                        "separate_original_build": args.fresh,
                        "no_existing_local_object_directory": fresh_local,
                        "no_existing_package_build_directories": no_objects},
               "recompiled_modules": rebuilt, "archived_source": proof,
               "groups": info["groups"], "distinct_names": info["distinct_names"],
               "axiom_reports": len(info["endpoints"]),
               "statement_definitions": sum(n["counted"] for n in graph["nodes"].values()),
               "examples": outputs, "passed": True,
               "inputs": {m["path"]: digest(P / m["path"]) for m in mods}}
    if args.report:
        report = args.report.expanduser().resolve()
        report.parent.mkdir(parents=True, exist_ok=True)
        with report.open("x", encoding="utf-8") as out:
            out.write(pretty(summary))
    note("All requested checks passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--files-only", action="store_true", help="Check inventories without Lean")
    mode.add_argument("--fresh", action="store_true",
                      help="Also compare the archived proof and replay all imported modules")
    parser.add_argument("--offline", action="store_true", help="Restore pinned sources and skip caches")
    parser.add_argument("--verbose", action="store_true", help="Print the full Lake build log")
    parser.add_argument("--report", type=Path, help="Write an additional new JSON file on success")
    parser.add_argument("--workers", type=int, default=min(os.cpu_count() or 1, 6),
                        help="Parallel workers for the independent supplement build")
    args = parser.parse_args()
    if args.files_only and (args.report or args.offline):
        parser.error("Use --files-only alone")
    if args.workers < 1:
        parser.error("--workers must be positive")
    if args.report and args.report.exists():
        parser.error("Choose a new report file")
    verify(args)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, IndexError, subprocess.CalledProcessError,
            zipfile.BadZipFile) as exc:
        sys.exit(f"Verification failed: {exc}")
