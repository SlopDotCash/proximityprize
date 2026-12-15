"""The audit-probe inventory must refuse abbreviated option spellings."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/kb/audit_probe_retention.py"


class AuditProbeAbbrevArgumentsTests(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def test_abbreviated_options_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory) / "inventory.json"
            result = self.run_script("--outp", str(out))
            self.assertEqual(result.returncode, 2,
                             result.stdout + result.stderr)
            self.assertFalse(out.exists())
            result = self.run_script("--hel")
            self.assertEqual(result.returncode, 2,
                             result.stdout + result.stderr)

    def test_exact_help_still_runs(self):
        result = self.run_script("--help")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("--output", result.stdout)


if __name__ == "__main__":
    unittest.main()
