#!/usr/bin/env python3
"""The citation extractor must refuse abbreviated option spellings.

argparse accepts any unambiguous prefix by default, so a truncated
``--lean``, ``--ref``, ``--b`` or ``--out`` silently ran this generator
-- scanning those roots and writing the citation map to that output --
instead of refusing the mistyped command line.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/kb/extract_lean_citations.py"


class ExtractLeanCitationsAbbrevArguments(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def fixture(self, directory):
        root = Path(directory)
        lean_root = root / "ArkLib"
        lean_root.mkdir()
        (lean_root / "Probe.lean").write_text(
            "/-! See [Smith2020]. -/\n", encoding="utf-8")
        references = root / "references.json"
        references.write_text(
            json.dumps({"entries": {"Smith2020": {}}}), encoding="utf-8")
        return {
            "--lean-root": str(lean_root),
            "--references-json": str(references),
            "--bib": str(root / "references.bib"),
            "--output": str(root / "lean-citations.json"),
        }

    def test_abbreviated_options_refused_before_writing(self):
        abbreviated = {
            "--lean-root": "--lean",
            "--references-json": "--ref",
            "--bib": "--b",
            "--output": "--out",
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
                    self.assertFalse(Path(options["--output"]).exists())

    def test_exact_options_still_write_the_map(self):
        with tempfile.TemporaryDirectory() as directory:
            options = self.fixture(directory)
            args = [part for flag, value in options.items()
                    for part in (flag, value)]
            result = self.run_script(*args)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertIn("Wrote citation map with 1 files and 1 cited keys",
                          result.stdout)
            payload = json.loads(
                Path(options["--output"]).read_text(encoding="utf-8"))
            self.assertEqual(payload["files"],
                             {"ArkLib/Probe.lean": ["Smith2020"]})


if __name__ == "__main__":
    unittest.main()
