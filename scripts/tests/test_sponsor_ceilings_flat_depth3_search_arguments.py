"""Argument validation for the sponsor-ceilings flat depth-3 search.

A lone CLOW was silently dropped and the defaults ran instead,
extra arguments were dropped, a bogus argument tracebacked in
int(), and parameters with no size-128 family tracebacked in
log2(0) or reported on an empty family."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/sponsor_ceilings/flat_depth3_search.py"


class FlatDepth3SearchArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_arguments_refused(self):
        for args in [('4',), ('4', '2', 'extra'), ('bogus', '2'), ('-1', '2'), ('4', '-1'), ('0', '0')]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
