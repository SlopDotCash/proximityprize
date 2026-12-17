"""Non-UTF-8 iteration output must not crash the axiom audit.

The audit read stdin as strict text, so one stray non-UTF-8 byte in the
build output raised UnicodeDecodeError and the audit died with a
traceback before classifying anything -- a sorry warning or unapproved
axiom in the same output went unreported. Decoding leniently (as
check-warning-log.py already does for build logs) keeps the audit
running; the replacement character cannot hide a report.
"""
import subprocess
import sys
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-iteration-output.py"


def run(output):
    return subprocess.run([sys.executable, str(SCRIPT)], input=output,
                          capture_output=True)


class NonUtf8OutputTests(unittest.TestCase):
    def test_stray_byte_does_not_hide_unapproved_axiom(self):
        result = run(b"info: odd byte \xff\n'Foo' depends on axioms: [sorryAx]\n")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn(b"sorryAx", result.stdout)

    def test_stray_byte_does_not_hide_sorry_warning(self):
        result = run(b"\xfe\nwarning: declaration uses 'sorry'\n")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)

    def test_stray_byte_in_clean_output_still_passes(self):
        result = run(b"info: build ok \xfe\xff\n'Foo' depends on axioms: [propext]\n")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
