"""sync_from_bib must refuse a repeated --bib/--output option.

Plain argparse keeps the last value silently, so a command line naming
two bibliographies or two export paths exports from whichever came last
with no sign the first was dropped.
"""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

KB = Path(__file__).resolve().parents[1] / "kb"
BIB = "@misc{doe2020, author={Doe, Jane}, title={A Title}, year={2020}}\n"


def run_cli(*argv):
    return subprocess.run(
        [sys.executable, str(KB / "sync_from_bib.py"), *argv],
        capture_output=True, text=True)


class DuplicateOptionTests(unittest.TestCase):
    def test_duplicate_bib_is_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            first = root / "first.bib"
            second = root / "second.bib"
            first.write_text(BIB, encoding="utf-8")
            second.write_text(BIB, encoding="utf-8")
            output = root / "references.json"
            result = run_cli(
                "--bib", str(first), "--bib", str(second),
                "--output", str(output))
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertFalse(output.exists())

    def test_duplicate_output_is_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            bib = root / "refs.bib"
            bib.write_text(BIB, encoding="utf-8")
            first = root / "first.json"
            second = root / "second.json"
            result = run_cli(
                "--bib", str(bib),
                "--output", str(first), f"--output={second}")
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertFalse(first.exists())
            self.assertFalse(second.exists())

    def test_single_options_still_export(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            bib = root / "refs.bib"
            bib.write_text(BIB, encoding="utf-8")
            output = root / "references.json"
            result = run_cli("--bib", str(bib), "--output", str(output))
            self.assertEqual(result.returncode, 0, result.stderr)
            payload = json.loads(output.read_text(encoding="utf-8"))
            self.assertEqual(payload["count"], 1)


if __name__ == "__main__":
    unittest.main()
