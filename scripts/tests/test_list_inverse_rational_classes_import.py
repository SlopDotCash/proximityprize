"""The rational_classes probe must import from a fresh checkout.

Before the fix importing it died immediately: ModuleNotFoundError: No module named 'smallq' (smallq.py lives in the sibling structured_list_profile directory, which was never put on sys.path).
The regression test imports it by file location from an unrelated
temporary directory (its computation stays behind the __main__ guard).
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/list_inverse_theorem/rational_classes.py"


class ListInverseRationalClassesImport(unittest.TestCase):
    def test_imports_from_unrelated_working_directory(self):
        probe = (
            "import importlib.util\n"
            f"spec = importlib.util.spec_from_file_location('probe_under_test', {str(PROBE)!r})\n"
            "module = importlib.util.module_from_spec(spec)\n"
            "spec.loader.exec_module(module)\n"
            "print('import-ok')\n"
        )
        with tempfile.TemporaryDirectory() as directory:
            result = subprocess.run(
                [sys.executable, "-c", probe],
                capture_output=True, text=True, timeout=60, cwd=directory,
            )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("import-ok", result.stdout)


if __name__ == "__main__":
    unittest.main()
