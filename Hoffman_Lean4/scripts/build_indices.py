#!/usr/bin/env python3
"""Render the bilingual theorem and definition indices from checked Lean declarations."""

from __future__ import annotations

import argparse
import csv
import json
import sys

from proof_data import P, RECURSIONS, modules, pretty, read_json, require

GUIDE = P / "Review/metadata/guide.tsv"
INDEX = P / "THEOREM_INDEX.md"
GLOSSARY = P / "Review/DEFINITION_INDEX.md"


def annotations():
    with GUIDE.open(encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    names = {r["theorem"]: r for r in rows}
    require(len(rows) == len(names) and all(all(r.values()) for r in rows), "Guide TSV is incomplete")
    return names


def locations(records, files):
    paths = {m["name"]: m["path"] for m in files}
    loc = {}
    for row in records:
        for d in row["declarations"]:
            if d["line"]:
                loc[d["name"]] = {
                    "path": paths[row["module"]], "line": d["line"], "last": d["last"]}
    return loc


def link(location, relative_to_review):
    base = location["path"]
    if relative_to_review:
        base = base[7:] if base.startswith("Review/") else "../" + base
    return f"{base}#L{location['line']}-L{location['last']}"


def theorem_markdown(info, graph, files, labels):
    table = info["endpoints"]
    require(table.keys() == labels.keys() == graph["targets"].keys(), "Endpoint set differs")
    out = ["# Theorem index · 定理索引", "",
           "Each name links to its Lean declaration and proof. The reference column follows the "
           "[Zenodo preprint](https://zenodo.org/records/25594660). "
           "T, L, P and C stand for theorem, lemma, proposition and corollary. "
           "A and B refer to appendices. A section link records a mathematical connection, "
           "including supporting implications or a derived consequence, without asserting a "
           "one-to-one transcription.", "",
           "先看复核层，再按需追到原证明。每一行给出 Lean 源码位置、论文对应处及陈述所依赖的项目定义数。"
           "数字不含证明体。部分中间引理带前提，完整结论可从主定理入口查阅。", "",
           "[Reading guide](READING_GUIDE.md) · [中文导读](Review/REVIEW_GUIDE.zh-CN.md) · "
           "[Definition index](Review/DEFINITION_INDEX.md) · "
           "[Counting method](Review/scripts/DEFINITION_METRIC.md)", ""]
    for key, heading in [("review", "Review theorems · 复核层"), ("core", "Original library · 原库"),
                         ("client", "Original applications · 原应用")]:
        count = info["groups"][key]["endpoints"]
        out.extend([f"## {heading} ({count})", ""])
        for m in files:
            if m["group"] != key or not m["endpoints"]:
                continue
            out.extend([f"### [{m['name']}]({m['path']})", "",
                        "| Theorem | Paper | What to check / 核对内容 | Defs |",
                        "| --- | --- | --- | ---: |"])
            for t in m["endpoints"]:
                dest = link(table[t], False)
                size = graph["targets"][t]["definition_count"]
                label = labels[t]
                out.append(f"| [`{t}`]({dest}) | {label['paper']} | "
                           f"{label['en']}<br>{label['zh']} | {size} |")
            out.append("")
    return "\n".join(out)


def definition_markdown(info, graph, files, loc):
    nodes = graph["nodes"]
    targets = graph["targets"]
    chosen = sorted(n for n in nodes if nodes[n]["counted"])
    out = ["# Statement definitions · 陈述中的定义", "",
           f"The {len(targets)} audited theorem types reach **{len(chosen)} distinct counted names**. "
           "Use the source links to read each definition. A generated matcher links to the "
           "definition or theorem for which Lean generated it. The last column counts how many "
           "of the audited types reach that name, transitively. The raw graph contains the "
           "direct references and external boundary for each node.", "",
           "下表统计阅读定理陈述时需要追溯的本项目定义。自动生成的模式匹配辅助项链接到对应的源声明。"
           "右栏是引用此项的定理陈述数，含间接引用。", "",
           "[Theorem index](../THEOREM_INDEX.md) · [Method](scripts/DEFINITION_METRIC.md) · "
           "[Full graph](verification/StatementDefinitions.json)", "",
           "## Seven original recursions · 七个递归定义", "",
           "| Original | Proved reading formula |", "| --- | --- |"]
    for name, eq in RECURSIONS.items():
        out.append(f"| [`{name}`]({link(loc[name], True)}) | "
                   f"[`{eq}`]({link(info['endpoints'][eq], True)}) |")
    out.append("")
    for m in sorted(files, key=lambda m: (m["group"] != "review", m["name"])):
        names = [n for n in chosen if nodes[n]["module"] == m["name"]]
        if not names:
            continue
        out.extend([f"## {m['name']}", "", "| Declaration | Kind | Types |", "| --- | --- | ---: |"])
        for n in names:
            kind = nodes[n]["kind"]
            owner = n.rsplit(".match_", 1)[0] if kind == "matcher" else n
            dest = link(loc[owner], True)
            count = sum(n in d["definitions"] for d in targets.values())
            out.append(f"| [`{n}`]({dest}) | {kind} | {count} |")
        out.append("")
    return "\n".join(out)


def reader_data(records, info, graph, loc):
    """First audited theorems on each branch, skipping local intermediate declarations."""
    deps = {}
    for row in records:
        for d in row["declarations"]:
            deps.setdefault(d["name"], set()).update(d["references"])
    witnesses = {}
    for theorem in info["endpoints"]:
        found, seen, pending = set(), {theorem}, list(deps[theorem])
        while pending:
            child = pending.pop()
            if child in seen:
                continue
            seen.add(child)
            if child in info["endpoints"]:
                found.add(child)
            else:
                pending.extend(deps.get(child, ()))
        witnesses[theorem] = sorted(found)
    definitions = {}
    for n, node in graph["nodes"].items():
        if node["counted"]:
            owner = n.rsplit(".match_", 1)[0] if node["kind"] == "matcher" else n
            definitions[n] = loc[owner]
    return {"locations": definitions, "nearest_theorems": witnesses}


def build(records, info, graph, write=False):
    files = modules()
    loc = locations(records, files)
    for target, d in info["endpoints"].items():
        require(loc[target] == {k: d[k] for k in ("path", "line", "last")},
                f"Changed source range for {target}")
    for path, text in [(INDEX, theorem_markdown(info, graph, files, annotations())),
                       (GLOSSARY, definition_markdown(info, graph, files, loc)),
                       (P / "Review/metadata/reading.json", pretty(reader_data(records, info, graph, loc)))]:
        if write:
            path.write_text(text, encoding="utf-8")
        else:
            require(path.read_text(encoding="utf-8") == text, f"Stale index {path.name}")


if __name__ == "__main__":
    from reproduce import run_lean
    from restore import offline_environment
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Refresh both indices")
    args = parser.parse_args()
    try:
        raw = run_lean("scripts/Inspect.lean", offline_environment())
        build([json.loads(s) for s in raw.splitlines()], read_json(P / "verification/Declarations.json"),
              read_json(P / "Review/verification/StatementDefinitions.json"), args.write)
        print("The theorem and definition indices match the declaration reports.")
    except (OSError, KeyError, ValueError) as exc:
        sys.exit(str(exc))
