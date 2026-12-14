import importlib.util
from pathlib import Path
import sys
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
spec = importlib.util.spec_from_file_location(
    "lint_style_long_line_eof", SCRIPTS / "lint-style.py")
lint_style = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lint_style)


class LongLineEofTests(unittest.TestCase):
    def check(self, lines):
        errors, _ = lint_style.long_lines_check(
            list(enumerate(lines, 1)), Path("Foo.lean"))
        return [line for _, line, _ in errors]

    def test_overlong_final_line_without_newline_is_flagged(self):
        self.assertEqual(self.check(["x" * 101]), [1])
        self.assertEqual(self.check(["x" * 101 + "\n"]), [1])

    def test_hundred_character_lines_pass_with_any_terminator(self):
        self.assertEqual(
            self.check(["x" * 100, "x" * 100 + "\n",
                        "x" * 100 + "\r\n"]), [])


if __name__ == "__main__":
    unittest.main()
