#!/usr/bin/env python3
"""Export a searchable offline HTML reading copy from the checked sources. Standard library only."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "scripts"))

from build_indices import annotations
from proof_data import P, ROOT, inventory, modules, read_json, require


def comparisons(names, defs, recursions):
    """Group related source ranges. Check every bridge against its elaborated type."""
    pairs = []
    for original, bridge in recursions.items():
        pairs.append([original, bridge.removesuffix("_eq"), bridge])
    for original, version in [
            ("Hoffman.Eff.bound", "Constants.bound"), ("Hoffman.Eff.majorant", "majorant"),
            ("Hoffman.Alg.start", "Selector.start"), ("Hoffman.Alg.cut", "Selector.cut"),
            ("Hoffman.Alg.finish", "Selector.finish"), ("Hoffman.Alg.run", "Selector.run"),
            ("Hoffman.Alg.signs", "word"), ("FixedParameters.select", "fixedRun"),
            ("FixedParameters.word", "fixedWord")]:
        current = "HoffmanReview." + version
        pairs.append([original, current, current + "_eq"])
    for old, new, bridge in pairs:
        require(old in defs and new in defs and {old, new} <= set(names[bridge]["defs"]),
                f"Invalid formula comparison for {bridge}")
    for old, new in [
            ("HoffmanRoots.byRoots", "hoffman"), ("Hoffman.Eff.hoffman", "explicit"),
            ("HoffmanExamples.allIndices", "allIndices"),
            ("FixedParameters.linearSelector", "fixedExact"),
            ("Decomposition.finiteAlphabet", "localInertia"),
            ("Decomposition.onGrid", "gridInertia"), ("Hoffman.Five.tight", "optimum_vs_rule")]:
        current = "HoffmanReview." + new
        require(old in names and current in names, f"Missing comparison for {new}")
        pairs.append([old, current])
    return pairs


def payload():
    labels = annotations()
    info = read_json(P / "verification/Declarations.json")
    graph = read_json(P / "Review/verification/StatementDefinitions.json")
    guide = read_json(P / "Review/metadata/reading.json")
    files = modules()
    groups = {m["name"]: m["group"] for m in files}
    sources = {m["path"]: (P / m["path"]).read_text(encoding="utf-8").splitlines() for m in files}
    names = {}
    defs = guide["locations"]
    for n, d in defs.items():
        d["kind"] = graph["nodes"][n]["kind"]
        d["uses"] = sorted(t for t, r in graph["targets"].items() if n in r["definitions"])
    refs = guide["nearest_theorems"]
    for name, meta in info["endpoints"].items():
        target = graph["targets"][name]
        require(name.split(".")[-1] in sources[meta["path"]][meta["line"] - 1], name)
        names[name] = dict(**labels[name], **meta, group=groups[meta["module"]],
                           defs=target["definitions"], rec=target["recursive_sources"],
                           prior=refs[name], later=sorted(t for t, ds in refs.items() if name in ds))
    library = {}
    for m in files:
        name, path = m["name"], m["path"]
        library[name] = {"path": path, "group": "module", "kind": path, "line": 1,
                         "last": len(sources[path]), "imports": info["modules"][name]["imports"],
                         "theorems": m["endpoints"],
                         "definitions": sorted(n for n, d in defs.items() if d["path"] == path)}
    return {"theorems": names, "definitions": defs, "sources": sources, "library": library,
            "license": (ROOT / "LICENSE").read_text(encoding="utf-8"),
            "recursions": info["original_recursions"],
            "comparisons": comparisons(names, defs, info["original_recursions"])}


def rendered():
    page = (HERE / "reader.template.html").read_text(encoding="utf-8")
    data = json.dumps(payload(), ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")
    require(page.count("__HOFFMAN_CONTENT__") == 1, "Missing data slot")
    return page.replace("__HOFFMAN_CONTENT__", data)


def export(destination):
    inventory()
    page = rendered()
    destination.parent.mkdir(parents=True, exist_ok=True)
    with destination.open("x", encoding="utf-8") as stream:
        stream.write(page)
    print(f"Wrote {destination.name} with original and review sources.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="New output file outside the tracked sources")
    try:
        export(parser.parse_args().output)
    except (ValueError, OSError, KeyError) as error:
        sys.exit(str(error))
