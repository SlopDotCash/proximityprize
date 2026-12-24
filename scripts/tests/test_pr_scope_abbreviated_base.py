"""pr-scope refuses an abbreviated --base.

argparse accepts any unambiguous option prefix by default, so a
truncated ``--bas origin/main`` silently ran the scope report (or
``restore-generated``) instead of refusing the mistyped command line.
"""
import contextlib
import importlib.util
import io
from pathlib import Path
import unittest

SPEC = importlib.util.spec_from_file_location(
    "pr_scope_abbreviated_base",
    Path(__file__).resolve().parents[1] / "pr-scope.py")
PR_SCOPE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(PR_SCOPE)


class AbbreviatedBaseTests(unittest.TestCase):
    def test_abbreviated_base_is_refused(self):
        for argv in (["pr-scope.py", "files", "--bas", "origin/main"],
                     ["pr-scope.py", "--b", "origin/main"],
                     ["pr-scope.py", "restore-generated", "--ba",
                      "origin/main"]):
            with self.subTest(argv=argv):
                with contextlib.redirect_stdout(io.StringIO()), \
                        contextlib.redirect_stderr(io.StringIO()):
                    with self.assertRaises(SystemExit) as caught:
                        PR_SCOPE.main(argv)
                self.assertEqual(caught.exception.code, 2)


if __name__ == "__main__":
    unittest.main()
