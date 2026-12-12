#!/usr/bin/env python3
"""Regression tests for scripts/check-docs-integrity.py.

A documentation file that exists but cannot be read (e.g. chmod 000)
must be reported as an integrity issue, not crash the check with a
traceback: the traceback aborts the run, so files listed after the
unreadable one are never checked. The non-UTF-8 case is already
reported; OSError from read_text was not.
"""

import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPT = REPO_ROOT / "scripts" / "check-docs-integrity.py"


def build_fixture(root: Path) -> Path:
    (root / "scripts").mkdir(parents=True)
    (root / "docs").mkdir()
    (root / "docbuild").mkdir()
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.36.0", encoding="utf-8")
    (root / "docbuild/lakefile.toml").write_text(
        '[[require]]\nname = "doc-gen4"\nrev = "v4.36.0"\n', encoding="utf-8")
    (root / "ArkLib").mkdir()
    (root / "AGENTS.md").write_text("# Agents\n", encoding="utf-8")
    (root / "CLAUDE.md").symlink_to("AGENTS.md")
    (root / "README.md").write_text("# Readme\n", encoding="utf-8")
    (root / "CONTRIBUTING.md").write_text("# Contributing\n", encoding="utf-8")
    (root / "scripts" / "README.md").write_text("# Scripts\n", encoding="utf-8")
    shutil.copy(SCRIPT, root / "scripts" / "check-docs-integrity.py")
    unreadable = root / "docs" / "bad.md"
    unreadable.write_text("# Bad\n", encoding="utf-8")
    unreadable.chmod(0)
    # A broken link in a later file: still reported when the unreadable
    # file no longer aborts the run (docs are visited in sorted order).
    (root / "docs" / "good.md").write_text(
        "[missing](missing.md)\n", encoding="utf-8"
    )
    return unreadable


class DocsIntegrityUnreadableTests(unittest.TestCase):
    def test_unreadable_doc_is_reported_not_a_crash(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            unreadable = build_fixture(root)
            if os.access(unreadable, os.R_OK):
                unreadable.chmod(0o644)
                self.skipTest("running as a user who can read chmod-000 files")
            try:
                proc = subprocess.run(
                    [sys.executable, str(root / "scripts" / "check-docs-integrity.py")],
                    cwd=root, capture_output=True, text=True, timeout=60,
                )
            finally:
                unreadable.chmod(0o644)
            self.assertEqual(proc.returncode, 1)
            self.assertNotIn("Traceback", proc.stderr)
            self.assertIn("Unreadable documentation file", proc.stdout)
            self.assertIn("docs/bad.md", proc.stdout)
            self.assertIn("Broken link in docs/good.md: missing.md", proc.stdout)
            self.assertIn("2 issue(s) found:", proc.stdout)


if __name__ == "__main__":
    unittest.main()
