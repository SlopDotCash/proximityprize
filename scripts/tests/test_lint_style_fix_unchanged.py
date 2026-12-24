"""lint-style --fix must not rewrite a file it did not change.

The write-back guard compared the `enumerate` object over the original
lines to the newlines list, which is always unequal, so `--fix` rewrote
every file with an error through `.bak` + move -- including a file whose
only error is unfixable (an over-long line). For a symlinked file the move
replaced the symlink itself with a regular file. A fix that does change
a line must still be written.
"""
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]

with patch.object(sys, "argv", ["lint-style.py"]):
    spec = importlib.util.spec_from_file_location("lint_style", SCRIPTS / "lint-style.py")
    lint_style = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lint_style)


class FixUnchangedTests(unittest.TestCase):
    def setUp(self):
        lint_style.new_exceptions = False

    def test_unfixable_error_leaves_symlink_and_target_untouched(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            target = root / "Target.lean"
            content = "#" + "x" * 120 + "\n"
            target.write_text(content, encoding="utf-8")
            link = root / "Link.lean"
            try:
                link.symlink_to(target)
            except OSError:
                self.skipTest("symlinks unavailable")
            lint_style.lint(link, fix=True)
            self.assertTrue(link.is_symlink())
            self.assertEqual(target.read_text(encoding="utf-8"), content)
            self.assertFalse((root / "Link.lean.bak").exists())

    def test_a_real_fix_is_still_written(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "Fix.lean"
            path.write_text("theorem t : True := trivial \n", encoding="utf-8")
            lint_style.lint(path, fix=True)
            self.assertEqual(
                path.read_text(encoding="utf-8"),
                "theorem t : True := trivial\n")


if __name__ == "__main__":
    unittest.main()
