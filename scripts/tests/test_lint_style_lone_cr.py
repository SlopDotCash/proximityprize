"""A lone carriage return is a line ending the style gate rejects."""
import importlib.util
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "lint-style.py"
spec = importlib.util.spec_from_file_location("lint_style", SCRIPT)
lint_style = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lint_style)


def check(*lines):
    rows = [(index + 1, line) for index, line in enumerate(lines)]
    return lint_style.line_endings_check(rows, "x.lean")


class LoneCrTests(unittest.TestCase):
    def test_lone_cr_is_flagged_and_normalised(self):
        errors, newlines = check("theorem foo : True := trivial\r")
        self.assertEqual(len(errors), 1)
        self.assertEqual(newlines, [(1, "theorem foo : True := trivial\n")])

    def test_embedded_cr_is_flagged(self):
        errors, _ = check("theorem foo : True\rtheorem bar : True\n")
        self.assertEqual(len(errors), 1)

    def test_crlf_and_lf_behaviour_unchanged(self):
        errors, newlines = check("theorem foo : True\r\n", "theorem bar : True\n")
        self.assertEqual(len(errors), 1)
        self.assertEqual(newlines[0], (1, "theorem foo : True\n"))


if __name__ == "__main__":
    unittest.main()
