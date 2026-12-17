"""A BOM-prefixed iteration log must not hide a sorry or an axiom report.

The audit decoded stdin as plain UTF-8, so a UTF-8 BOM at the start of
the log (a log saved or redirected by a Windows tool) became a leading
U+FEFF. Both the sorry-warning and axiom-report patterns are anchored
to the start of a line, so when the report was the first line the BOM
defeated both and the audit passed -- a BOM-prefixed log naming
sorryAx went unaudited. Dropping the encoding mark before matching
keeps the audit reading the log it was given.
"""
import subprocess
import sys
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-iteration-output.py"
BOM = b"\xef\xbb\xbf"


def run(output):
    return subprocess.run([sys.executable, str(SCRIPT)], input=output,
                          capture_output=True)


class BomPrefixedOutputTests(unittest.TestCase):
    def test_bom_does_not_hide_unapproved_axiom(self):
        result = run(BOM + b"'Foo' depends on axioms: [sorryAx]\n")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn(b"sorryAx", result.stdout)

    def test_bom_does_not_hide_sorry_warning(self):
        result = run(BOM + b"warning: declaration uses 'sorry'\n")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)

    def test_bom_clean_output_still_passes(self):
        result = run(BOM + b"'Foo' depends on axioms: [propext]\n")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_bom_before_info_line_still_audits(self):
        result = run(BOM + b"info: build ok\n'Foo' depends on axioms: [sorryAx]\n")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
