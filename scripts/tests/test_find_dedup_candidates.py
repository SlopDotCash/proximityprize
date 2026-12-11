"""Tests for the knowledge-base dedup-candidate report CLI."""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPT = REPO_ROOT / "scripts" / "kb" / "find_dedup_candidates.py"


class FindDedupCandidatesTests(unittest.TestCase):
    def test_outside_repo_output_path_is_accepted(self):
        # The module docstring documents `--out /tmp/dedup.md`; writing the
        # report there must succeed instead of crashing after the write when
        # the confirmation message relativizes the path against the repo.
        with tempfile.TemporaryDirectory(prefix="arklib-dedup-") as directory:
            catalog = Path(directory) / "decls.json"
            catalog.write_text(json.dumps({"files": {}, "stats": {}}), encoding="utf-8")
            report = Path(directory) / "dedup.md"
            result = subprocess.run(
                [sys.executable, str(SCRIPT), "--in", str(catalog), "--out", str(report)],
                capture_output=True,
                text=True,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn(str(report), result.stdout)
            self.assertIn("# ArkLib dedup-candidate report", report.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
