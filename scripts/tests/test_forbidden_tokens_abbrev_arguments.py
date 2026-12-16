#!/usr/bin/env python3
"""The forbidden-token precheck must refuse abbreviated option spellings.

argparse accepts any unambiguous prefix by default, so a truncated
``--allow``, ``--ro`` or ``--print`` silently ran this CI gate with a
different allowlist/root (or in manifest-printing mode) instead of
refusing the mistyped command line.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/forbidden_tokens.py"


class ForbiddenTokensAbbrevArguments(unittest.TestCase):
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
        return root, source, allowlist

    def test_abbreviated_options_refused_before_scanning(self):
        with tempfile.TemporaryDirectory() as directory:
            root, source, allowlist = self.fixture(directory)
            for abbreviated in (
                [str(source), "--allow", str(allowlist),
                 "--root", str(root)],
                [str(source), "--allowlist", str(allowlist),
                 "--ro", str(root)],
                [str(source), "--allowlist", str(allowlist),
                 "--root", str(root), "--print"],
            ):
                with self.subTest(abbreviated=abbreviated):
                    result = self.run_script(*abbreviated)
                    self.assertEqual(result.returncode, 2,
                                     result.stdout + result.stderr)
                    self.assertNotIn("forbidden-token precheck: clean",
                                     result.stdout)

    def test_exact_options_still_run(self):
        with tempfile.TemporaryDirectory() as directory:
            root, source, allowlist = self.fixture(directory)
            result = self.run_script(
                str(source), "--allowlist", str(allowlist),
                "--root", str(root))
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertIn("forbidden-token precheck: clean", result.stdout)


if __name__ == "__main__":
    unittest.main()


class ForbiddenTokensArgumentsTests(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        import os
        import subprocess
        import sys
        import tempfile
        from pathlib import Path

        script = Path(__file__).resolve().parents[2] / "scripts/forbidden_tokens.py"
        with tempfile.TemporaryDirectory() as tmp:
            args = [a.replace("{tmp}", tmp) for a in ['--print-residual-manifest', '--print-residual-manifest']]
            result = subprocess.run(
                [sys.executable, *[], str(script), *args],
                capture_output=True, text=True, timeout=60,
                env={**os.environ, **{}},
            )
            self.assertFalse(Path(tmp, "table.txt").exists())
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn('usage:', result.stderr)


if __name__ == "__main__":
    unittest.main()
