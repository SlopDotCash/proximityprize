"""Emit-path validation for the drdos Farkas closure probe.

An emit path naming the probe itself passed validation and would
overwrite the source with JSON/Lean output after generation.
"""

import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/drdos_farkas_closure.py"


class DrdosEmitSource(unittest.TestCase):
    def test_emit_onto_source_refused_before_generation(self):
        with tempfile.TemporaryDirectory() as folder:
            probe = Path(folder) / "drdos_farkas_closure.py"
            shutil.copy(PROBE, probe)
            original = probe.read_text()
            link = probe.with_name("linked")
            link.hardlink_to(probe)
            result = subprocess.run(
                [sys.executable, str(probe), "--emit-json", str(link)],
                capture_output=True, text=True, timeout=30)
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertEqual(probe.read_text(), original)
            link.unlink()
            for flag in ("--emit-json", "--emit-lean"):
                with self.subTest(flag=flag):
                    result = subprocess.run(
                        [sys.executable, str(probe), flag, str(probe)],
                        capture_output=True, text=True, timeout=30)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertNotIn("Traceback", result.stderr)
                    self.assertEqual(probe.read_text(), original)


if __name__ == "__main__":
    unittest.main()
