"""Refuse unknown arguments to the g302_common_order7_normal_nogo probe."""

from __future__ import annotations

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/g302_common_order7_normal_nogo.py"


class TestG302CommonOrder7NormalNogoArguments(unittest.TestCase):
    def assert_refused(self, *args: str) -> None:
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True,
            text=True,
            timeout=60,
            cwd=PROBE.parent,
        )
        self.assertNotEqual(result.returncode, 0, result)
        self.assertEqual(result.stdout, "")
        self.assertNotIn("Traceback", result.stderr)
        self.assertIn("usage:", result.stderr)

    def test_unknown_arguments_are_refused(self) -> None:
        self.assert_refused("--bogus")
        self.assert_refused("extra")
        self.assert_refused("--bogus", "extra")


if __name__ == "__main__":
    unittest.main()
