"""The residual census must refuse abbreviated option spellings.

argparse accepts any unambiguous prefix by default, so a truncated
``--r <root> --o <path>`` silently scanned that checkout and wrote the
census JSON there, and ``--w <path>`` wrote the wiki ledger -- exactly
as if ``--root`` / ``--out`` / ``--wiki-out`` had been given -- instead
of refusing the mistyped command line.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]


class ResidualCensusAbbrevArguments(unittest.TestCase):
    def run_census(self, *arguments: str) -> subprocess.CompletedProcess:
        return subprocess.run(
            [sys.executable, str(SCRIPTS / "residual_census.py"), *arguments],
            capture_output=True, text=True)

    def test_abbreviated_options_refused_before_writing(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            out = root / "census.json"
            wiki = root / "census.md"
            out.write_text("previous census\n", encoding="utf-8")
            wiki.write_text("previous ledger\n", encoding="utf-8")
            abbreviated = (
                ("--r", str(root), "--o", str(out)),
                ("--root", str(root), "--out", str(out), "--w", str(wiki)),
                ("--h",),
            )
            for arguments in abbreviated:
                with self.subTest(arguments=arguments):
                    result = self.run_census(*arguments)
                    self.assertEqual(result.returncode, 2, result.stderr)
                    self.assertEqual(
                        out.read_text(encoding="utf-8"), "previous census\n")
                    self.assertEqual(
                        wiki.read_text(encoding="utf-8"), "previous ledger\n")

    def test_exact_options_still_write_the_census(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            out = root / "census.json"
            result = self.run_census(
                "--root", str(root), "--out", str(out))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn('"summary"', out.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
