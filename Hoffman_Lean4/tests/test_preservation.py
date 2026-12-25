#!/usr/bin/env python3
"""Optional controls for the structural comparison. Run after a complete Lake build."""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from proof_data import P, ROOT, modules, original_files, read_json
from rebuild_baseline import external_objects
from restore import offline_environment


class StructuralComparison(unittest.TestCase):
    """Compare separately compiled, valid variations in a disposable object tree."""

    @classmethod
    def setUpClass(cls):
        original_files()
        cls.objects = ROOT / ".lake/build/lib/lean"
        cls.names = [m["name"] for m in modules() if m["group"] != "review"]
        if not (cls.objects / "AllProofs.olean").is_file():
            raise ValueError("Build the project before running these optional checks")

    def compare(self, path, old=None, new=None):
        source = P / path
        text = source.read_text(encoding="utf-8")
        if old is not None:
            self.assertEqual(text.count(old), 1)
            text = text.replace(old, new)
        with tempfile.TemporaryDirectory(prefix="Lean comparison ") as folder:
            root = Path(folder)
            out = root / "objects"
            shutil.copytree(self.objects, out)
            variant = root / source.name
            variant.write_text(text, encoding="utf-8")
            env = offline_environment()
            env["LEAN_PATH"] = os.pathsep.join([str(out), *external_objects()])
            env["LEAN_NUM_THREADS"] = "2"
            # Each control must compile. A compiler error is never a successful negative test.
            subprocess.run(["lean", "-R", str(root), "-o", str(out / (source.stem + ".olean")),
                            str(variant)], cwd=root, env=env, stdout=subprocess.DEVNULL, check=True)
            return subprocess.run(
                ["lake", "env", "lean", "--run", "Hoffman_Lean4/scripts/check_declarations.lean",
                 str(self.objects), str(out), *self.names], cwd=ROOT, env=offline_environment(),
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")

    def test_unchanged_recompilation(self):
        result = self.compare("HoffmanRoots.lean")
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertEqual(json.loads(result.stdout), read_json(P / "verification/Preservation.json"))

    def test_renamed_binder(self):
        result = self.compare("HoffmanRoots.lean", "(∀ t ≤ 0, f t = 0)", "(∀ u ≤ 0, f u = 0)")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Type changed: HoffmanRoots.byRoots", result.stdout)

    def test_different_proof_term(self):
        result = self.compare("Lean/HoffmanEResult.lean",
                              "  answerStep effective", "  id (answerStep effective)")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Body changed: Hoffman.Eff.hoffman", result.stdout)

    def test_different_definition_body(self):
        result = self.compare("Lean/HoffmanNatBound.lean",
                              "def mass (b M : ℕ) : ℕ := b * width b M",
                              "def mass (b M : ℕ) : ℕ := id (b * width b M)")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Body changed: Hoffman.Eff.mass", result.stdout)


if __name__ == "__main__":
    unittest.main()
