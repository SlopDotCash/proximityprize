"""Argument validation for the transfer-identities cyclotomic weights probe.

With no argument it tracebacked at args[0]; a bogus N/d/p
tracebacked in int(); a missing or malformed census file
tracebacked in open()/int(x, 16); and an empty file printed a
verdict over zero pencils, exit 0."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/transfer_identities/cyclotomic_weights.py"


class CyclotomicWeightsArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_arguments_refused(self):
        for args in [(), ('--sol',), ('bogus', '2', '17', 'x'), ('3', '2', '17', 'x'), ('8', '0', '17', 'x'), ('8', '3', '17', 'x'), ('8', '2', '15', 'x'), ('8', '2', '17', '/nonexistent-census-file'), ('8', '2', '17', 'x', 'extra')]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_valid_fixture_still_works(self):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            fixture = Path(tmp) / "census.txt"
            fixture.write_text("3 c 30\n", encoding="utf-8")
            result = subprocess.run(
                [sys.executable, str(PROBE), "8", "2", "17", str(fixture)],
                capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
            )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("N=8 d=2 p=17", result.stdout)


if __name__ == "__main__":
    unittest.main()
