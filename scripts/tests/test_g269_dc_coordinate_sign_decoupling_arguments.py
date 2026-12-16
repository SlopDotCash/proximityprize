"""Refuse unknown arguments to the g269_dc_coordinate_sign_decoupling probe."""

from __future__ import annotations

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/g269_dc_coordinate_sign_decoupling.py"


class TestG269DcCoordinateSignDecouplingArguments(unittest.TestCase):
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


class G269DcCoordinateSignDecouplingAssertionsArgumentsTests(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        import os
        import subprocess
        import sys
        import tempfile
        from pathlib import Path

        script = Path(__file__).resolve().parents[2] / "scripts/probes/g269_dc_coordinate_sign_decoupling.py"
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
