#!/usr/bin/env python3
"""Worktree and base-ref source-trust inventories must cover the same roots.

The worktree scan read only ArkLib/ while the base-ref scan also read
ArkLibTest/, so base admissions there always reported as "removed"; the
ArkLib.lean umbrella and any worktree ArkLibTest/ source were never
inventoried at all.
"""
from __future__ import annotations

import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts" / "source-trust-audit.py"
SPEC = importlib.util.spec_from_file_location("source_trust_audit_roots", SCRIPT)
assert SPEC and SPEC.loader
AUDIT = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = AUDIT
SPEC.loader.exec_module(AUDIT)


class SourceTrustAuditRootsTests(unittest.TestCase):
    def test_same_roots_in_both_inventories(self) -> None:
        previous = Path.cwd()
        with tempfile.TemporaryDirectory() as directory:
            try:
                os.chdir(directory)
                subprocess.run(["git", "init", "-q"], check=True)
                expected = {"ArkLib/A.lean", "ArkLib.lean", "ArkLibTest/T.lean"}
                for path in expected:
                    source = Path(path)
                    source.parent.mkdir(parents=True, exist_ok=True)
                    source.write_text("example : True := by sorry\n", encoding="utf-8")
                subprocess.run(["git", "add", "."], check=True)
                tree = subprocess.check_output(
                    ["git", "write-tree"], text=True).strip()
                for ref in [None, tree]:
                    self.assertEqual(
                        {path for path, _ in AUDIT.tracked_sources(ref)}, expected)
                    self.assertEqual(
                        AUDIT.counts(AUDIT.scan_tree(ref))["admission"], 3)
            finally:
                os.chdir(previous)


if __name__ == "__main__":
    unittest.main()
