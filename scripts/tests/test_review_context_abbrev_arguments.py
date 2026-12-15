#!/usr/bin/env python3
"""The review-context resolver must refuse abbreviated option spellings.

argparse accepts any unambiguous prefix by default, so a truncated
``--k``, ``--fi``, ``--c``, ``--r`` or ``--fo`` silently ran this
resolver -- emitting shell/review context for those keys and files --
instead of refusing the mistyped command line.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/kb/review_context.py"


class ReviewContextAbbrevArguments(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def fixture(self, directory):
        root = Path(directory)
        citations = root / "lean-citations.json"
        citations.write_text(
            json.dumps({"files": {"ArkLib/Probe.lean": ["Smith2020"]}}),
            encoding="utf-8")
        references = root / "references.json"
        references.write_text(
            json.dumps({"entries": {"Smith2020": {}}}), encoding="utf-8")
        return {
            "--keys": "Smith2020",
            "--files": "ArkLib/Probe.lean",
            "--citations-json": str(citations),
            "--references-json": str(references),
            "--format": "shell",
        }

    def test_abbreviated_options_refused_before_emitting(self):
        abbreviated = {
            "--keys": "--k",
            "--files": "--fi",
            "--citations-json": "--c",
            "--references-json": "--r",
            "--format": "--fo",
        }
        with tempfile.TemporaryDirectory() as directory:
            options = self.fixture(directory)
            for exact, short in abbreviated.items():
                args = []
                for flag, value in options.items():
                    args.extend([short if flag == exact else flag, value])
                with self.subTest(abbreviated=short):
                    result = self.run_script(*args)
                    self.assertEqual(result.returncode, 2,
                                     result.stdout + result.stderr)
                    self.assertNotIn("keys=", result.stdout)

    def test_exact_options_still_resolve_context(self):
        with tempfile.TemporaryDirectory() as directory:
            options = self.fixture(directory)
            args = [part for flag, value in options.items()
                    for part in (flag, value)]
            result = self.run_script(*args)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertIn("keys=Smith2020", result.stdout)


if __name__ == "__main__":
    unittest.main()
