"""Refuse unknown arguments to the g328 k2 field stability boundary probe."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/g328_k2_field_stability_boundary.py"


class TestG328K2FieldStabilityBoundaryArguments(unittest.TestCase):
    def assert_refused(self, *args: str) -> None:
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True,
            text=True,
            timeout=60,
            cwd=PROBE.parent,
            check=False,
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, "")
        self.assertIn("usage:", result.stderr)
        self.assertNotIn("Traceback", result.stderr)

    def test_bogus_flag_is_refused(self) -> None:
        self.assert_refused("--bogus")

    def test_extra_argument_is_refused(self) -> None:
        self.assert_refused("extra")

    def test_bogus_flag_and_extra_argument_are_refused(self) -> None:
        self.assert_refused("--bogus", "extra")


if __name__ == "__main__":
    unittest.main()
