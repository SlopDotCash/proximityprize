#!/usr/bin/env python3
"""Regression tests for scripts/check-docs-integrity.py.

A documentation file that is not valid UTF-8 must be reported as an
integrity issue, not crash the check with a traceback: the traceback
aborts the run, so files listed after the bad one are never checked.
"""

import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPT = REPO_ROOT / "scripts" / "check-docs-integrity.py"


def build_fixture(root: Path) -> None:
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
    # Latin-1 bytes: not valid UTF-8.
    (root / "docs" / "bad.md").write_bytes(b"caf\xe9 latin-1 doc\n")
    # A broken link in a later file: still reported when the bad file no
    # longer aborts the run (docs are visited in sorted order).
    (root / "docs" / "good.md").write_text(
        "[missing](missing.md)\n", encoding="utf-8"
    )


class DocsIntegrityNonUtf8Tests(unittest.TestCase):
    def test_non_utf8_doc_is_reported_not_a_crash(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            build_fixture(root)
            proc = subprocess.run(
                [sys.executable, str(root / "scripts" / "check-docs-integrity.py")],
                cwd=root, capture_output=True, text=True, timeout=60,
            )
            self.assertEqual(proc.returncode, 1)
            self.assertNotIn("Traceback", proc.stderr)
            self.assertIn(
                "Unreadable documentation file (not UTF-8): docs/bad.md",
                proc.stdout,
            )
            self.assertIn("Broken link in docs/good.md: missing.md", proc.stdout)
            self.assertIn("2 issue(s) found:", proc.stdout)


if __name__ == "__main__":
    unittest.main()
