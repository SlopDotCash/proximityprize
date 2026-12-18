"""audit_public_declarations must refuse duplicate/abbreviated options.

Plain argparse ``store`` is last-wins, so ``--output a --output b``
silently wrote the report to ``b`` and ``--limit 1 --limit 2``
silently audited with limit 2; ``--out`` also abbreviated ``--output``.
"""
import contextlib
import io
import sys
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import audit_public_declarations as audit


class DuplicateOptionsTests(unittest.TestCase):
    def run_main(self, argv):
        stderr = io.StringIO()
        with mock.patch.object(sys, "argv", ["audit_public_declarations.py"] + argv):
            with contextlib.redirect_stderr(stderr):
                with contextlib.redirect_stdout(io.StringIO()):
                    try:
                        code = audit.main()
                    except SystemExit as error:
                        code = error.code
        return code, stderr.getvalue()

    def test_duplicate_options_are_refused(self):
        for argv in (
            ["--output", "a.json", "--output", "b.json"],
            ["--limit", "1", "--limit", "2"],
        ):
            code, err = self.run_main(argv)
            self.assertEqual(code, 2, argv)
            self.assertIn("may only be given once", err)

    def test_abbreviated_option_is_refused(self):
        code, err = self.run_main(["--out", "a.json"])
        self.assertEqual(code, 2)
        self.assertIn("unrecognized arguments", err)


if __name__ == "__main__":
    unittest.main()
