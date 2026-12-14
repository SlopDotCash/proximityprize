"""Only a real URL exempts a long line, not the letters http."""
import importlib.util
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "lint-style.py"
spec = importlib.util.spec_from_file_location("lint_style", SCRIPT)
lint_style = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lint_style)


def errors_for(line):
    return lint_style.long_lines_check([(1, line)], "x.lean")[0]


class LongLineHttpTests(unittest.TestCase):
    def test_http_identifier_does_not_exempt(self):
        line = "def httpServerHandler := " + "x" * 90 + "\n"
        self.assertEqual(len(errors_for(line)), 1)

    def test_real_url_still_exempts(self):
        line = "-- see https://example.com/" + "x" * 90 + "\n"
        self.assertEqual(errors_for(line), [])

    def test_short_http_line_stays_quiet(self):
        self.assertEqual(errors_for("def httpServer := 1\n"), [])


if __name__ == "__main__":
    unittest.main()
