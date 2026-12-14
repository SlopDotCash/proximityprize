"""Argument validation for the stopped cubic and primary 7225 probes.

Both probes take an optional ``agreements`` count that must lie between
their certificate threshold ``A`` and ``N``.  An out-of-range value died
with a bare ``AssertionError`` traceback from ``verify`` instead of a
usage error naming the accepted range.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBES = {
    "stopped_cubic.py": (474242855, "{11: 18253121185861983582922395759476112128"),
    "primary_7225.py": (722500000, "agreements, terminal triples, population 722500000 36"),
}
N = 1073741824


class FourthOrderListsAgreementsArguments(unittest.TestCase):
    def run_probe(self, name, *args):
        probe = ROOT / "scripts/probes/fourth_order_lists" / name
        return subprocess.run(
            [sys.executable, str(probe), *args],
            capture_output=True, text=True, timeout=120,
            cwd=probe.parent,
        )

    def test_out_of_range_agreements_refused(self):
        for name, (threshold, _) in PROBES.items():
            for value in ("0", "-1", str(threshold - 1), str(N + 1)):
                with self.subTest(probe=name, agreements=value):
                    result = self.run_probe(name, value)
                    self.assertEqual(result.returncode, 2, result.stdout)
                    self.assertEqual(result.stdout, "")
                    self.assertIn("usage:", result.stderr)
                    self.assertIn(
                        f"agreements must be between {threshold} and {N}",
                        result.stderr,
                    )
                    self.assertNotIn("Traceback", result.stderr)

    def test_valid_run_still_works(self):
        for name, (_, expected) in PROBES.items():
            with self.subTest(probe=name):
                result = self.run_probe(name)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn(expected, result.stdout)


if __name__ == "__main__":
    unittest.main()
