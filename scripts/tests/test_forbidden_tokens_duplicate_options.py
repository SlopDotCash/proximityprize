#!/usr/bin/env python3
"""The forbidden-token precheck must refuse duplicate scalar options.

Plain argparse ``store`` is last-wins, so a repeated ``--allowlist`` or
``--root`` silently re-aimed this CI gate at the second manifest/root
and dropped the first instead of refusing the ambiguous command line.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/forbidden_tokens.py"


class ForbiddenTokensDuplicateOptions(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def fixture(self, directory):
        root = Path(directory)
        source = root / "Clean.lean"
        source.write_text("def clean : Nat := 0\n", encoding="utf-8")
        allowlist = root / "residual_axioms.txt"
        allowlist.write_text("", encoding="utf-8")
        other = root / "other.txt"
        other.write_text("", encoding="utf-8")
        return root, source, allowlist, other

    def test_duplicate_options_refused_before_scanning(self):
        with tempfile.TemporaryDirectory() as directory:
            root, source, allowlist, other = self.fixture(directory)
            for duplicated in (
                [str(source), "--allowlist", str(allowlist),
                 "--allowlist", str(other), "--root", str(root)],
                [str(source), "--allowlist", str(allowlist),
                 "--root", str(root), "--root", str(root)],
            ):
                with self.subTest(duplicated=duplicated):
                    result = self.run_script(*duplicated)
                    self.assertEqual(result.returncode, 2,
                                     result.stdout + result.stderr)
                    self.assertIn("may only be given once", result.stderr)
                    self.assertNotIn("forbidden-token precheck: clean",
                                     result.stdout)

    def test_exact_options_still_run(self):
        with tempfile.TemporaryDirectory() as directory:
            root, source, allowlist, _ = self.fixture(directory)
            result = self.run_script(
                str(source), "--allowlist", str(allowlist),
                "--root", str(root))
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertIn("forbidden-token precheck: clean", result.stdout)


if __name__ == "__main__":
    unittest.main()
