#!/usr/bin/env python3
"""The timing producer must only record labels the report can render."""

import json
import os
import shutil
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts" / "build_timing_report.sh"


class UnknownTimingLabelTests(unittest.TestCase):
    def test_unknown_label_is_rejected_before_the_command_runs(self):
        with tempfile.TemporaryDirectory() as directory:
            results = Path(directory) / "results.jsonl"
            marker = Path(directory) / "command-ran"
            env = {key: value for key, value in os.environ.items()
                   if not key.startswith("BUILD_TIMING_")}
            result = subprocess.run(
                ["bash", str(SCRIPT), "run", "libary_build", str(results), "--",
                 "touch", str(marker)],
                cwd=ROOT, env=env, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertIn("Unknown timing label: libary_build", result.stderr)
            self.assertFalse(marker.exists())
            self.assertFalse(results.exists())


@unittest.skipUnless(
    os.path.exists("/usr/bin/time") and shutil.which("uv"),
    "timing run requires /usr/bin/time and uv",
)
class TeeFailureTests(unittest.TestCase):
    def test_tee_failure_is_not_masked_by_a_successful_command(self):
        # Only PIPESTATUS[0] (the command) was consulted, so a tee that
        # could not write the log still exited 0 and recorded success;
        # render() then parsed the missing log as "no module rebuilt".
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            logs = root / "logs"
            (logs / "library_build.log").mkdir(parents=True)
            results = root / "results.jsonl"
            env = {key: value for key, value in os.environ.items()
                   if not key.startswith("BUILD_TIMING_")}
            env["BUILD_TIMING_LOG_DIR"] = str(logs)
            result = subprocess.run(
                ["bash", str(SCRIPT), "run", "library_build", str(results),
                 "--", "true"],
                cwd=ROOT, env=env, capture_output=True, text=True, timeout=60,
            )
            self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn("failed to write timing log", result.stderr)
            record = json.loads(results.read_text(encoding="utf-8").strip())
            self.assertNotEqual(record["exit_code"], 0)


@unittest.skipUnless(shutil.which("uv"), "timing render requires uv")
class EmptyTableTests(unittest.TestCase):
    def test_unknown_labels_only_render_no_timing_data_not_an_empty_table(self):
        with tempfile.TemporaryDirectory() as directory:
            results = Path(directory) / "results.jsonl"
            results.write_text(json.dumps({
                "label": "bogus", "real": 1, "user": 1, "sys": 0,
                "exit_code": 0,
            }) + "\n", encoding="utf-8")
            env = {key: value for key, value in os.environ.items()
                   if not key.startswith("BUILD_TIMING_")}
            result = subprocess.run(
                ["bash", str(SCRIPT), "render", str(results)],
                cwd=ROOT, env=env, capture_output=True, text=True, timeout=60,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("No timing data was captured.", result.stdout)
            self.assertNotIn("| Measurement |", result.stdout)
            self.assertNotIn("No module was rebuilt", result.stdout)


if __name__ == "__main__":
    unittest.main()
