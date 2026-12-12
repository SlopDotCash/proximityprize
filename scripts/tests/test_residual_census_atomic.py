#!/usr/bin/env python3
"""Census outputs must publish as a pair, never half-updated.

`main` wrote the JSON census in place first and only then rendered the wiki
ledger (reading hand-maintained addenda from the old ledger). A non-UTF-8
ledger crashed the run after the JSON had already been replaced, leaving a
new JSON beside a stale wiki. In-place `write_text` also followed a
symlinked output path and truncated its target.
"""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "residual_census.py"


class ResidualCensusAtomicTests(unittest.TestCase):
    def fixture(self, root: Path) -> None:
        source = root / "ArkLib" / "Data" / "A.lean"
        source.parent.mkdir(parents=True)
        source.write_text("def FooResidual : Prop := True\n", encoding="utf-8")

    def run_census(self, root: Path, out: Path, wiki: Path):
        return subprocess.run(
            [sys.executable, str(SCRIPT), "--root", str(root),
             "--out", str(out), "--wiki-out", str(wiki)],
            capture_output=True, text=True)

    def test_bad_wiki_ledger_leaves_both_outputs_unchanged(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.fixture(root)
            out = root / "census.json"
            out.write_text("previous census\n", encoding="utf-8")
            wiki = root / "wiki.md"
            wiki.write_bytes(b"> addendum \xff\n")
            result = self.run_census(root, out, wiki)
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertNotIn("Traceback", result.stderr)
            self.assertEqual(out.read_text(encoding="utf-8"),
                             "previous census\n")
            self.assertEqual(wiki.read_bytes(), b"> addendum \xff\n")

    @unittest.skipUnless(os.name == "posix", "symlinks need POSIX")
    def test_symlinked_output_does_not_truncate_its_target(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.fixture(root)
            target = root / "important.txt"
            target.write_text("do not truncate\n", encoding="utf-8")
            out = root / "census.json"
            out.symlink_to(target)
            wiki = root / "wiki.md"
            result = self.run_census(root, out, wiki)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(target.read_text(encoding="utf-8"),
                             "do not truncate\n")
            self.assertFalse(out.is_symlink())
            self.assertIn("FooResidual", out.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
