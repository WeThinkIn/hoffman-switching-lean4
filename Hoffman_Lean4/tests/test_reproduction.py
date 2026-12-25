#!/usr/bin/env python3
"""Offline tests for the public files and for failures the verifier should detect."""

from __future__ import annotations

from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest.mock import patch
from urllib.parse import unquote, urlsplit

LIBRARY = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(LIBRARY / "scripts"), str(LIBRARY / "Review/scripts")]

from build_indices import annotations, definition_markdown, theorem_markdown
import proof_data
from proof_data import (ARCHIVE, ROOT, P, closure, hashes, metric, modules,
                        original_files, parse_axioms, read_json, without_comments)
from reader import rendered
from restore import digest, read_pins, restore


class ReadingMaterial(unittest.TestCase):
    """All checks use local files, independently of the presence of Git metadata."""

    @classmethod
    def setUpClass(cls):
        cls.files = modules()
        cls.info = read_json(P / "verification/Declarations.json")
        cls.graph = read_json(P / "Review/verification/StatementDefinitions.json")
        cls.reading = read_json(P / "Review/metadata/reading.json")
        cls.table = hashes(ROOT / "SHA256SUMS")

    def test_indices_are_current(self):
        self.assertEqual(metric(list(self.graph["nodes"].values()), self.info), self.graph)
        expected = theorem_markdown(self.info, self.graph, self.files, annotations())
        self.assertEqual((P / "THEOREM_INDEX.md").read_text(encoding="utf-8"), expected)
        # A generated matcher can belong to a theorem, e.g. gridInertia.
        loc = {**self.info["endpoints"], **self.reading["locations"]}
        expected = definition_markdown(self.info, self.graph, self.files, loc)
        self.assertEqual((P / "Review/DEFINITION_INDEX.md").read_text(encoding="utf-8"), expected)

    def test_recorded_build_covers_this_proof(self):
        report = read_json(P / "verification/ColdBuild.json")
        self.assertTrue(report["passed"])
        for key in ["offline", "fresh_replay", "separate_original_build",
                    "no_existing_package_build_directories", "no_existing_local_object_directory"]:
            self.assertIs(report["mode"][key], True)
        self.assertEqual(report["archived_source"], original_files())
        self.assertEqual(report["groups"], self.info["groups"])
        self.assertEqual(report["toolchain"], (ROOT / "lean-toolchain").read_text().strip())
        self.assertEqual(report["inputs"], {m["path"]: digest(P / m["path"]) for m in self.files})
        self.assertEqual(report["dependency_commits"], {p["name"]: p["commit"] for p in read_pins()})
        self.assertEqual(report["recompiled_modules"], sorted(m["name"] for m in self.files))
        self.assertEqual(report["axiom_reports"], len(self.info["endpoints"]))
        self.assertEqual(report["statement_definitions"], len(self.reading["locations"]))

    def test_reader_matches_sources(self):
        html = P / "Review/Reader.html"
        self.assertTrue(html.read_bytes() == rendered().encode("utf-8"),
                        "Rebuild the offline reader from the verified sources")

    def test_navigation(self):
        names = {e for m in self.files for e in m["endpoints"]}
        self.assertEqual(names, self.info["endpoints"].keys())
        self.assertEqual(names, self.reading["nearest_theorems"].keys())
        self.assertEqual(self.reading["locations"].keys(),
                         {n for n, d in self.graph["nodes"].items() if d["counted"]})
        for name, uses in self.reading["nearest_theorems"].items():
            self.assertLessEqual(set(uses), names - {name})
        for name, d in {**self.info["endpoints"], **self.reading["locations"]}.items():
            lines = (P / d["path"]).read_text(encoding="utf-8").splitlines()
            self.assertTrue(1 <= d["line"] <= d["last"] <= len(lines), name)
            owner = name.split(".match_")[0].split(".")[-1]
            self.assertIn(owner, lines[d["line"] - 1], name)

    def test_local_markdown_links(self):
        # Project documents use inline links and GitHub's Lx or Lx-Ly line ranges.
        for source in sorted(ROOT / n for n in self.table if n.endswith(".md")):
            raw = source.read_text(encoding="utf-8")
            for target in re.findall(r"\]\(([^)\s]+)\)", raw):
                ref = urlsplit(target)
                if ref.scheme:
                    self.assertEqual(ref.scheme, "https", target)
                    continue
                dest = (source.parent / unquote(ref.path)).resolve() if ref.path else source
                reason = f"{source.name} -> {target}"
                self.assertTrue(dest.is_relative_to(ROOT) and dest.exists(), reason)
                if dest.is_file():
                    self.assertIn(dest.relative_to(ROOT).as_posix(), self.table, reason)
                if ref.fragment and dest.suffix == ".lean":
                    part = re.fullmatch(r"L(\d+)(?:-L(\d+))?", ref.fragment)
                    self.assertIsNotNone(part, reason)
                    start, end = int(part[1]), int(part[2] or part[1])
                    self.assertTrue(1 <= start <= end <= len(dest.read_bytes().splitlines()), reason)

    def test_license_and_citation(self):
        self.assertEqual(digest(ROOT / "LICENSE"),
                         "b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1")
        cff = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
        metadata = (ROOT / "formalization.yaml").read_text(encoding="utf-8")
        lake = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
        self.assertIn("license: Apache-2.0", cff.split("preferred-citation:")[0])
        self.assertIn('license: "Apache-2.0"', metadata)
        self.assertIn('license = "Apache-2.0"', lake)
        for text in [cff, metadata, (ROOT / "README.md").read_text(encoding="utf-8")]:
            self.assertIn("https://zenodo.org/records/25594660", text)
            self.assertIn("10.5281/zenodo.25594660", text)

    def test_source_correspondence(self):
        record = read_json(P / "metadata/source-correspondence.json")
        proof = record["formalization"]
        self.assertEqual(record["paper"]["doi"], "10.5281/zenodo.25594660")
        self.assertEqual(record["paper"]["location"], "https://zenodo.org/records/25594660")
        self.assertEqual(record["archived_supplement"]["sha256"], digest(ARCHIVE))
        self.assertEqual(ROOT / record["archived_supplement"]["location"], ARCHIVE)
        self.assertEqual(proof["license"], "Apache-2.0")
        self.assertEqual(proof["toolchain"], (ROOT / "lean-toolchain").read_text().strip())
        self.assertEqual(proof["mathlib"], read_pins()[0]["commit"])
        self.assertEqual(proof["root"], "ReviewRoot")
        self.assertEqual(proof["preserved_roots"], ["GoalRoot", "AllProofs"])
        self.assertEqual(sorted(record["verification"]["accepted_axioms"]), sorted(proof_data.ALLOWED))
        declarations = proof["primary_statements"]
        self.assertEqual(len(declarations), 16)
        self.assertEqual(len({d["theorem"] for d in declarations}), len(declarations))
        for claim in declarations:
            target = self.info["endpoints"][claim["theorem"]]
            self.assertEqual(claim["module"], target["module"])
            self.assertEqual(claim["source"],
                             f"Hoffman_Lean4/{target['path']}#L{target['line']}-L{target['last']}")
        for path in [proof["mapping"], proof["manifest"], proof["modules"],
                     *(v for v in record["verification"].values()
                       if isinstance(v, str) and v.startswith("Hoffman_Lean4/"))]:
            self.assertIn(path, self.table)

    def test_distribution_layout(self):
        self.assertEqual({name for name in self.table if name.lower().endswith(".zip")},
                         {ARCHIVE.relative_to(ROOT).as_posix()})
        for name in self.table:
            path = ROOT / name
            self.assertFalse({".git", ".lake", ".elan", "__pycache__"} & set(Path(name).parts))
            self.assertFalse(path.is_symlink(), name)
            self.assertFalse(name.lower().endswith((".pdf", ".tex", ".bib", ".olean", ".ilean",
                                                    ".tar", ".gz", ".bundle", ".log", ".pyc")), name)
            self.assertLess(path.stat().st_size, 50 * 1024**2, name)

    def test_readability_table(self):
        doc = (P / "Review/verification/README.md").read_text(encoding="utf-8")
        pairs = 0
        for row in doc.splitlines():
            if not row.startswith("| `"):
                continue
            parts = [v.strip().strip("`") for v in row.split("|")]
            if len(parts) != 9:
                continue
            for at, name in [(1, parts[1]), (4, "HoffmanReview." + parts[4])]:
                stats = self.graph["targets"][name]
                self.assertEqual(int(parts[at + 1]), stats["definition_count"], name)
                self.assertEqual(int(parts[at + 2]), len(stats["recursive_sources"]), name)
            pairs += 1
        self.assertEqual(pairs, 7)


class RejectChanges(unittest.TestCase):
    """Exercise failures on disposable inputs. Never edit a checked-out dependency."""

    def test_axiom_reports_cover_every_name(self):
        good = "'p' depends on axioms: [Quot.sound, propext]\n"
        self.assertEqual(parse_axioms(good, ["p"]), {"p": ["Quot.sound", "propext"]})
        self.assertEqual(parse_axioms("'p' does not depend on any axioms", ["p"]), {"p": []})
        for log in ["", good * 2, good.replace("'p'", "'q'"), good.replace("propext", "sorryAx")]:
            with self.subTest(log=log), self.assertRaises(ValueError):
                parse_axioms(log, ["p"])

    def test_original_zip_binding(self):
        with tempfile.TemporaryDirectory() as folder:
            changed = Path(folder) / "changed.zip"
            changed.write_bytes(ARCHIVE.read_bytes() + b"changed")
            with patch.object(proof_data, "ARCHIVE", changed), self.assertRaisesRegex(
                    ValueError, "ZIP differs"):
                original_files()

    def test_reject_duplicate_or_escaping_entries(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "inventory"
            for names in [["a", "a"], ["../a"], ["/a"], ["a//b"], ["./a"]]:
                path.write_text("".join("0" * 64 + "  " + n + "\n" for n in names), encoding="utf-8")
                with self.subTest(names=names), self.assertRaises(ValueError):
                    hashes(path)

    def test_partial_installation_is_preserved(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            marker = root / ".lake/packages/existing"
            marker.parent.mkdir(parents=True)
            marker.write_bytes(b"local work")
            with self.assertRaisesRegex(ValueError, "Missing checkout"):
                restore(read_pins(), root)
            self.assertEqual(marker.read_bytes(), b"local work")
            self.assertEqual(list(marker.parent.iterdir()), [marker])

    def test_transitive_dependencies(self):
        # A repeated edge and a cycle must not cause double counting.
        edges = {"a": ["b", "b", "c"], "b": ["c"], "c": ["a"], "other": []}
        self.assertEqual(closure("a", edges), {"a", "b", "c"})
        del edges["c"]
        with self.assertRaises(KeyError):
            closure("a", edges)

    def test_lean_comments(self):
        source = "/- a /- b -/ c -/ theorem p : True := by -- hint\n  sorry"
        code = without_comments(source)
        self.assertIn("sorry", code)
        self.assertNotIn("hint", code)
        self.assertNotIn(" b ", code)

    def test_missing_hash_input(self):
        with tempfile.TemporaryDirectory() as folder, self.assertRaises(ValueError):
            digest(Path(folder) / "missing")


if __name__ == "__main__":
    unittest.main()
