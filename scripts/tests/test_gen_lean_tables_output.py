"""Output validation for the sponsor-ceilings Lean table generator.

The same path for both outputs let the decode table overwrite the
data tables, an output naming the generator (or its data module)
clobbered the source, an unwritable second output was discovered
only after the first was written, and extra arguments were ignored.
"""

import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE_DIR = ROOT / "scripts/probes/sponsor_ceilings"


class GenLeanTablesOutput(unittest.TestCase):
    def assert_refused(self, probe, *args):
        result = subprocess.run([sys.executable, "-S", str(probe), *args],
                                capture_output=True, text=True, timeout=60)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")
        return result

    def test_bad_outputs_refused_before_writing(self):
        with tempfile.TemporaryDirectory() as folder:
            folder = Path(folder)
            probe = folder / "gen_lean_tables.py"
            shutil.copy(PROBE_DIR / "gen_lean_tables.py", probe)
            shutil.copy(PROBE_DIR / "gen_flat_data.py",
                        folder / "gen_flat_data.py")
            same = folder / "same.lean"
            self.assert_refused(probe, str(same), str(same))
            self.assertFalse(same.exists())
            self.assert_refused(probe, str(probe))
            self.assert_refused(probe, str(folder / "gen_flat_data.py"))
            first = folder / "first.lean"
            self.assert_refused(probe, str(first),
                                str(folder / "missing" / "second.lean"))
            self.assertFalse(first.exists())
            linked = folder / "linked.lean"
            linked.hardlink_to(folder / "gen_flat_data.py")
            self.assert_refused(probe, str(first), str(linked))
            self.assertFalse(first.exists())
            self.assertEqual(linked.read_bytes(), (PROBE_DIR / "gen_flat_data.py").read_bytes())
            self.assert_refused(probe, str(folder / "a.lean"),
                                str(folder / "b.lean"), "extra")


if __name__ == "__main__":
    unittest.main()
