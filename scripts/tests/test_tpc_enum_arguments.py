"""Argument/output validation for the split-pencil enumerator.

An unwritable or source-naming output was discovered only after
the enumeration (or clobbered the source), d < 3 or 3d > N
enumerated no pencil and wrote an empty file, and bogus arguments
tracebacked.
"""

import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE_DIR = ROOT / "scripts/probes/transfer_point_counting"


class TpcEnumArguments(unittest.TestCase):
    def assert_refused(self, probe, *args):
        result = subprocess.run([sys.executable, "-S", str(probe), *args],
                                capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_arguments_refused_before_enumerating(self):
        with tempfile.TemporaryDirectory() as folder:
            folder = Path(folder)
            probe = folder / "tpc_enum.py"
            shutil.copy(PROBE_DIR / "tpc_enum.py", probe)
            shutil.copy(PROBE_DIR / "tpc_cyclo.py", folder / "tpc_cyclo.py")
            out = str(folder / "out.jsonl")
            linked = folder / "hardlink"
            linked.hardlink_to(folder / "tpc_cyclo.py")
            for args in [("16", "4", "97", str(probe)),
                         ("16", "4", "97", str(folder / "tpc_cyclo.py")),
                         ("16", "4", "97", str(folder / "missing" / "o.jsonl")),
                         ("16", "2", "97", out),
                         ("16", "6", "97", out),
                         ("15", "4", "97", out),
                         ("16", "4", "96", out),
                         ("16", "4", "49", out),
                         ("12", "4", "97", out),
                         ("16", "4", "97", str(linked)),
                         ("x", "4", "97", out),
                         ("16", "4", "97", out, "extra")]:
                with self.subTest(args=args):
                    self.assert_refused(probe, *args)
            self.assertFalse(Path(out).exists())


if __name__ == "__main__":
    unittest.main()
