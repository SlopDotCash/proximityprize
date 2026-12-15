"""The clean-room audit must refuse abbreviated option spellings."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/proximity_prize_cleanroom_audit.py"


class CleanroomAuditAbbrevArgumentsTests(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def fixture(self, directory):
        manifest = Path(directory) / "targets.txt"
        manifest.write_text(
            "pending ArkLib.Foo foo conclusion\n", encoding="utf-8")
        return manifest

    def test_abbreviated_options_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            manifest = self.fixture(directory)
            for abbreviated in (
                ["--manif", str(manifest), "--dry-run"],
                ["--manifest", str(manifest), "--dry"],
                ["--manifest", str(manifest), "--timeo", "5", "--dry-run"],
            ):
                with self.subTest(abbreviated=abbreviated):
                    result = self.run_script(*abbreviated)
                    self.assertEqual(result.returncode, 2,
                                     result.stdout + result.stderr)
                    self.assertNotIn("clean-room audit manifest", result.stdout)

    def test_exact_options_still_run(self):
        with tempfile.TemporaryDirectory() as directory:
            manifest = self.fixture(directory)
            result = self.run_script(
                "--manifest", str(manifest), "--timeout", "5", "--dry-run")
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertIn("0 active, 1 pending", result.stdout)


if __name__ == "__main__":
    unittest.main()
