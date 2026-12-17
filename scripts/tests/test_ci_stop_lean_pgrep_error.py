"""A pgrep/pkill failure is not proof that the Lean workers stopped.

``ci-stop-lean.sh`` treated every nonzero ``pgrep`` status as "no Lean
workers", so a fatal pgrep error (exit 3, or 127 when the tool is
missing) printed "Lean workers stopped" and let the cache step archive
a build tree that could still be changing. Only exit 1 (no process
matched) may count as stopped.
"""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "ci-stop-lean.sh"


class CiStopLeanPgrepErrorTests(unittest.TestCase):
    def run_script(self, pkill_status, pgrep_status):
        with tempfile.TemporaryDirectory() as directory:
            stub = Path(directory)
            for name, status in (("pkill", pkill_status),
                                 ("pgrep", pgrep_status)):
                tool = stub / name
                tool.write_text(f"#!/bin/sh\nexit {status}\n",
                                encoding="utf-8")
                tool.chmod(0o755)
            environment = {
                "GITHUB_ACTIONS": "true",
                "RUNNER_ENVIRONMENT": "github-hosted",
                "RUNNER_OS": "Linux",
                "PATH": f"{stub}{os.pathsep}{os.defpath}",
            }
            return subprocess.run(
                ["bash", str(SCRIPT)], capture_output=True, text=True,
                timeout=60, env=environment)

    def test_pgrep_error_is_not_stopped(self):
        result = self.run_script(pkill_status=0, pgrep_status=3)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Lean workers stopped", result.stdout)
        self.assertIn("pgrep exited 3", result.stderr)

    def test_pkill_error_is_not_stopped(self):
        result = self.run_script(pkill_status=2, pgrep_status=1)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Lean workers stopped", result.stdout)
        self.assertIn("pkill exited 2", result.stderr)

    def test_no_match_still_counts_as_stopped(self):
        result = self.run_script(pkill_status=1, pgrep_status=1)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("Lean workers stopped", result.stdout)


if __name__ == "__main__":
    unittest.main()
