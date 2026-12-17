"""Argument validation for the SW1 sparse root locus probe.

Accepted forms: no arguments (full cell plan) or --quick (reduced
plan).  An unknown argument such as the typo --quik was silently
ignored and the full plan ran instead, so the caller who asked for
the quick check got the long run with no indication.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/sw1_sparse_root_locus.py"


class Sw1SparseRootLocusArguments(unittest.TestCase):
    def test_unknown_arguments_refused(self):
        for args in [("--quik",), ("--bogus",), ("--quick", "--bogus")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=30,
                )
                self.assertEqual(result.returncode, 2, f"args={args}")
                self.assertIn("usage:", result.stderr)
                self.assertNotIn("cell n=", result.stdout)


if __name__ == "__main__":
    unittest.main()


class Sw1SparseRootLocusAssertionsArgumentsTests(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        import os
        import subprocess
        import sys
        import tempfile
        from pathlib import Path

        script = Path(__file__).resolve().parents[2] / "scripts/probes/sw1_sparse_root_locus.py"
        with tempfile.TemporaryDirectory() as tmp:
            args = [a.replace("{tmp}", tmp) for a in []]
            result = subprocess.run(
                [sys.executable, *['-O'], str(script), *args],
                capture_output=True, text=True, timeout=60,
                env={**os.environ, **{}},
            )
            self.assertFalse(Path(tmp, "table.txt").exists())
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn('assertions', result.stderr)


if __name__ == "__main__":
    unittest.main()
