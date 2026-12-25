"""Shared, deterministic checks for the verification and reading tools."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import zipfile

from restore import ROOT, PROJECT as P, digest, read_pins, require

ARCHIVE = P / "publication" / "hoffman-journal-lean4.zip"
ORIGINAL = "3bad177a6c4e623e6c6a34f2cce5afe6c5838f276ac9e33b786231df8d273c6a"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
RECURSIONS = {
    "Hoffman.Eff.width": "HoffmanReview.Constants.width_eq",
    "Hoffman.Eff.scale": "HoffmanReview.Constants.scale_eq",
    "Hoffman.Eff.levels": "HoffmanReview.Constants.levels_eq",
    "Hoffman.Alg.record": "HoffmanReview.Selector.record_eq",
    "Hoffman.Alg.chooseRow": "HoffmanReview.Selector.chooseRow_eq",
    "Hoffman.Alg.rounds": "HoffmanReview.Selector.rounds_eq",
    "Hoffman.SelectorAux.rounds": "HoffmanReview.keepMajority_eq",
}
# Each file is relative to the proof directory. Only the first script
# is part of the original collection of 60 signature probes.
AUDITS = {"core": ("Audit.lean", 60), "client": ("scripts/ClientAudit.lean", 27),
          "review": ("Review/scripts/ReviewAudit.lean", 63)}


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def pretty(value):
    return json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n"


def hashes(path):
    table = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        require(re.fullmatch(r"[0-9a-f]{64}", expected) and name not in table
                and Path(name).as_posix() == name and not name.startswith("/")
                and ".." not in Path(name).parts, f"Invalid inventory entry: {name}")
        table[name] = expected
    return table


def original_files():
    """Compare every original proof, check, example and lock to actual archive bytes."""
    require(digest(ARCHIVE) == ORIGINAL, "Original Lean supplement ZIP differs")
    index = P / "metadata/OriginalSHA256SUMS"
    original = hashes(index)
    lean = {n for n in original if n.endswith(".lean")}
    require(len(original) == 79 and len(lean) == 70, "Invalid supplement inventory")
    with zipfile.ZipFile(ARCHIVE) as archive:
        prefix = "hoffman-supplement/"
        names = archive.namelist()
        require(len(names) == 80 and set(names) ==
                {prefix + n for n in [*original, "SHA256SUMS"]}, "Incomplete supplement")
        require(archive.read(prefix + "SHA256SUMS") == index.read_bytes(), "Original inventory changed")
        for name, value in original.items():
            raw = archive.read(prefix + name)
            require(hashlib.sha256(raw).hexdigest() == value, f"Archived file changed: {name}")
            if name in {"README.md", "verify.py", "lakefile.toml"}:
                continue  # Kept in the supplement. The repository has one root project.
            current = (ROOT if name in {"lean-toolchain", "lake-manifest.json"} else P) / name
            require(not current.is_symlink() and current.read_bytes() == raw, f"Changed: {name}")
    return {"archive_sha256": ORIGINAL, "inventory_entries": len(original),
            "matching_lean_files": len(lean), "matching_extracted_files": len(original) - 3}


def without_comments(text):
    """Remove nested block and line comments for the supplementary source lint."""
    i = level = 0
    parts = []
    while i < len(text):
        if level == 0 and text.startswith("--", i):
            i = text.find("\n", i)
            if i < 0:
                break
        elif text.startswith("/-", i):
            level += 1
            i += 2
        elif level and text.startswith("-/", i):
            level -= 1
            parts.append(" ")
            i += 2
        else:
            if not level:
                parts.append(text[i])
            i += 1
    return "".join(parts)


def modules():
    data = read_json(P / "metadata/modules.json")
    groups = {"core": 55, "client": 9, "collection": 1, "review": 13}
    require(len(data) == len({m["name"] for m in data}) == sum(groups.values()),
            "Unexpected number of modules")
    for group, count in groups.items():
        subset = [m for m in data if m["group"] == group]
        require(len(subset) == count, f"Missing {group} modules")
        if group in AUDITS:
            path, n = AUDITS[group]
            requests = re.findall(r"^#print axioms (\S+)$", (P / path).read_text(encoding="utf-8"), re.M)
            targets = [e for m in subset for e in m["endpoints"]]
            require(len(requests) == len(set(requests)) == len(targets) == n
                    and set(requests) == set(targets), f"Incorrect {group} probes")
    names = {m["name"] for m in data}
    edges = {}
    for m in data:
        source = P / m["path"]
        require(not source.is_symlink() and source.resolve().is_relative_to(P), f"Bad source {source}")
        text = source.read_text(encoding="utf-8")
        imports = set(re.findall(r"^import (\S+)$", text, re.M))
        edges[m["name"]] = imports & names
        require(all(i in names or i.startswith("Mathlib.") for i in imports),
                f"Unknown import: {imports - names}")
        require(not re.search(r"\b(sorry|admit|native_decide|unsafe|axiom|implemented_by)\b", without_comments(text)),
                f"Disallowed token in proof source {m['path']}")
        if m["group"] == "review":
            surface = set(re.findall(r"^theorem (\S+)", text, re.M))
            require(surface == {e.split(".")[-1] for e in m["endpoints"]},
                    f"Review theorem missing from audit in {source.name}")
    for root, groups_used in [("GoalRoot", {"core"}),
                             ("AllProofs", {"core", "client", "collection"}),
                             ("ReviewRoot", set(groups))]:
        reachable = closure(root, edges)
        require(reachable == {m["name"] for m in data if m["group"] in groups_used},
                f"Mismatch in import graph for {root}")
    return data


def closure(name, edges):
    todo, found = [name], set()
    while todo:
        x = todo.pop()
        if x not in found:
            found.add(x)
            todo.extend(edges[x])
    return found


def inventory():
    """Check exact original files first. Verify the complete current input inventory separately."""
    result = original_files()
    read_pins()
    modules()
    table = hashes(ROOT / "SHA256SUMS")
    for name, value in table.items():
        path = ROOT / name
        require(path.resolve().is_relative_to(ROOT) and digest(path) == value,
                f"Source inventory failed: {name}")
    for ext in ("*.lean", "*.py", "*.toml", "*.pack", "*.html", "*.tsv", "*.cff", "*.yaml"):
        for top in [P, ROOT]:
            files = top.rglob(ext) if top == P else top.glob(ext)
            for f in files:
                if ".lake" not in f.relative_to(ROOT).parts:
                    require(f.relative_to(ROOT).as_posix() in table, f"Unlisted source: {f.name}")
    for subtree in [P, P / "Review"]:
        local = hashes(subtree / "SHA256SUMS")
        prefix = subtree.relative_to(ROOT).as_posix() + "/"
        expected = {n.removeprefix(prefix): v for n, v in table.items()
                    if n.startswith(prefix) and n != prefix + "SHA256SUMS"}
        require(local == expected, f"Inconsistent inventory in {subtree.name}")
    return result


def parse_axioms(text, targets):
    reports = re.findall(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]"
                         r"|does not depend on any axioms)", text)
    require(len(reports) == len(targets) and {n for n, _ in reports} == set(targets),
            "Missing, duplicate, or unexpected axiom report")
    result = {}
    for name, raw in reports:
        actual = {a.strip() for a in raw.split(",") if a.strip()}
        require(actual <= ALLOWED, f"Unexpected axiom in {name}: {actual - ALLOWED}")
        result[name] = sorted(actual)
    return result


def inspect_modules(records, mods):
    meta = {m["name"]: m for m in mods}
    require(len(records) == len(meta) and {m["module"] for m in records} == meta.keys(),
            "Wrong inspection scope")
    recursions, all_names, by_module, details = set(), set(), {}, {}
    counts = {}
    for row in records:
        mod = row["module"]
        m = meta[mod]
        group = m["group"]
        expected_imports = {i for i in re.findall(
            r"^import (\S+)$", (P / m["path"]).read_text(encoding="utf-8"), re.M) if i in meta}
        require(expected_imports == set(row["imports"]), f"Unexpected imports in {mod}")
        entries = row["declarations"]
        named = {d["name"]: d for d in entries}
        require(len(named) == len(entries), f"Duplicate name within {mod}")
        decls = len(entries)
        thms = sum(d["kind"] == "theorem" for d in entries)
        for d in entries:
            require(d["kind"] != "axiom" and set(d["axioms"]) <= ALLOWED, f"Unsafe entry: {d['name']}")
            if d["backend"]:
                require(group == "core" and d["backend"] in RECURSIONS,
                        f"Unexpected backend in {mod}")
                recursions.add(d["backend"])
        for target in m["endpoints"]:
            d = named.get(target)
            require(d and d["kind"] == "theorem" and d["line"] and target not in details,
                    f"Target missing or changed: {target}")
            details[target] = dict(module=mod, path=m["path"], line=d["line"],
                                   last=d["last"], axioms=d["axioms"])
        counts.setdefault(group, {"modules": 0, "entries": 0, "theorem_entries": 0, "endpoints": 0})
        c = counts[group]
        c["modules"] += 1
        c["entries"] += decls
        c["theorem_entries"] += thms
        c["endpoints"] += len(m["endpoints"])
        all_names.update(named)
        by_module[mod] = {"imports": sorted(row["imports"]), "entries": decls,
                          "theorem_entries": thms}
    require(recursions == RECURSIONS.keys(), "Recursive definition list changed")
    require((counts["core"]["entries"], counts["core"]["theorem_entries"]) == (926, 665),
            "Core totals do not match the original verifier")
    return {"groups": counts, "modules": by_module, "endpoints": details,
            "distinct_names": len(all_names), "original_recursions": RECURSIONS}


def metric(nodes, info):
    graph = {d["name"]: d for d in nodes}
    targets = info["endpoints"]
    require(len(graph) == len(nodes) and set(targets) <= graph.keys(), "Missing or repeated nodes")
    edges = {n: set(node["local"]) for n, node in graph.items()}
    result = {}
    for name in targets:
        require(graph[name]["kind"] == "theorem", f"Unexpected target type: {name}")
        follow = closure(name, edges)
        defs = sorted(d for d in follow if graph[d]["counted"])
        result[name] = {"definition_count": len(defs), "definitions": defs,
                        "recursive_sources": sorted(set(defs) & RECURSIONS.keys())}
    for original, bridge in RECURSIONS.items():
        require(original in result[bridge]["definitions"], f"Broken bridge: {bridge}")
    for t in ["HoffmanReview.hoffman", "HoffmanReview.explicit", "HoffmanReview.allIndices",
              "HoffmanReview.algorithm", "HoffmanReview.fixedExact", "HoffmanReview.localInertia",
              "HoffmanReview.gridInertia", "HoffmanReview.fromDecomposition", "HoffmanReview.oneChoice"]:
        require(not result[t]["recursive_sources"], f"Recursive statement dependency: {t}")
    return {"targets": result, "nodes": graph}
