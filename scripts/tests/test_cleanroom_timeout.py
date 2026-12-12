"""The clean-room audit must refuse a non-positive timeout cleanly.

``--timeout 0`` (or negative) reached ``subprocess.run`` and crashed
with a TimeoutExpired traceback after the manifest was parsed, as did
a missing ``lake`` executable; neither named the actual problem.
"""
import subprocess
import sys
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
import proximity_prize_cleanroom_audit as audit


class TimeoutTests(unittest.TestCase):
    def test_non_positive_timeout_is_a_usage_error(self):
        for timeout in ("0", "-5"):
            with self.subTest(timeout=timeout):
                result = subprocess.run(
                    [sys.executable,
                     str(SCRIPTS / "proximity_prize_cleanroom_audit.py"),
                     "--timeout", timeout, "--dry-run"],
                    capture_output=True, text=True)
                self.assertEqual(result.returncode, 2,
                                 result.stdout + result.stderr)

    def test_missing_lake_is_a_clean_failure(self):
        self.check_run_error(FileNotFoundError("lake"))

    def test_lean_timeout_is_a_clean_failure(self):
        self.check_run_error(subprocess.TimeoutExpired("lake", 60))

    def check_run_error(self, error):
        entry = mock.Mock(status="active")
        with mock.patch.object(sys, "argv", ["audit"]), \
                mock.patch.object(audit, "parse_manifest",
                                  return_value=[entry]), \
                mock.patch.object(audit, "missing_local_modules",
                                  return_value=[]), \
                mock.patch.object(audit, "build_probe", return_value=""), \
                mock.patch.object(audit.subprocess, "run",
                                  side_effect=error):
            self.assertEqual(audit.main(), 1)


if __name__ == "__main__":
    unittest.main()
