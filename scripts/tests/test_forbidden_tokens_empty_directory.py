"""An explicit directory with no Lean sources must not scan clean.

The no-argument scan already refuses an empty ArkLib tree, but naming
an existing directory that holds no `.lean` file at all (a renamed or
mistyped subtree) scanned zero files and reported clean, so the gate
passed precisely because it looked at nothing. A directory beside a
valid one must be reported too, while a lone `lakefile.toml` argument
stays valid: it is scanned for debug options, not for Lean sources.
"""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import forbidden_tokens


class ForbiddenTokensEmptyDirectory(unittest.TestCase):
    def test_empty_directory_is_an_error(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            empty = Path(directory) / "empty"
            empty.mkdir()
            files, _full, errors = forbidden_tokens.scan_plan(
                [str(empty)], Path(directory))
        self.assertEqual(files, [])
        self.assertTrue(errors, "empty explicit scan must not pass clean")

    def test_empty_directory_beside_a_valid_one_is_an_error(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            empty = root / "empty"
            empty.mkdir()
            (root / "A.lean").write_text(
                "theorem ok : True := trivial\n", encoding="utf-8")
            files, _full, errors = forbidden_tokens.scan_plan(
                [str(empty), str(root / "A.lean")], root)
        self.assertEqual([path.name for path in files], ["A.lean"])
        self.assertTrue(errors, "empty explicit scan must not pass clean")

    def test_lone_lakefile_argument_stays_valid(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lakefile.toml").write_text("", encoding="utf-8")
            files, _full, errors = forbidden_tokens.scan_plan(
                [str(root / "lakefile.toml")], root)
        self.assertEqual(files, [])
        self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
