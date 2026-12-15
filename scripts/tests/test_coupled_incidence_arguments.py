"""Argument spelling for the coupled incidence probe.

The parser accepted undocumented prefixes of its long options, so
``--rat 2`` silently meant ``--rates 2``, ``--prim 4`` changed the
primary stride, ``--aux 4`` the auxiliary stride, ``--work`` the
work directory, ``--out`` the output path, and ``--hel`` printed
help, even though only the full spellings are documented.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fourth_order_lists/coupled_incidence.py"


class CoupledIncidenceArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def test_abbreviated_long_options_refused(self):
        for args in [("--rat", "2"), ("--prim", "4"), ("--aux", "4"),
                     ("--work", "/tmp"), ("--out", "/tmp/x"), ("--hel",)]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertNotEqual(result.returncode, 0, result.stderr)
                self.assertIn("unrecognized arguments", result.stderr)
                self.assertEqual(result.stdout, "")
                self.assertNotIn("Traceback", result.stderr)

    def test_help_still_works(self):
        result = self.run_probe("--help")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("--rates", result.stdout)
        self.assertIn("--primary-stride", result.stdout)


if __name__ == "__main__":
    unittest.main()
