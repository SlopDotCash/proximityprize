"""A non-regular .lean path must fail the census instead of blocking it."""

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]


class ResidualCensusNonregularTests(unittest.TestCase):
    def test_fifo_lean_path_is_named_not_read(self):
        with tempfile.TemporaryDirectory() as tmp_name:
            root = Path(tmp_name)
            (root / "ArkLib").mkdir()
            (root / "ArkLib" / "A.lean").write_text(
                "def FooResidual : Prop := True\n", encoding="utf-8")
            os.mkfifo(root / "ArkLib" / "Pipe.lean")
            code = (
                "import sys\n"
                f"sys.path.insert(0, {str(SCRIPTS_DIR)!r})\n"
                "from pathlib import Path\n"
                "import residual_census\n"
                f"residual_census.collect(Path({tmp_name!r}))\n"
            )
            result = subprocess.run(
                [sys.executable, "-c", code],
                capture_output=True, text=True, timeout=10)
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn("Pipe.lean", result.stderr)
            self.assertIn("not a regular file", result.stderr)


if __name__ == "__main__":
    unittest.main()
