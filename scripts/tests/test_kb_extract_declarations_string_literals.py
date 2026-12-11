"""Declaration-shaped lines inside string literals are not catalogued."""

import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations  # noqa: E402


class StringLiteralDeclarationTests(unittest.TestCase):
    def catalog(self, source: str) -> list[str]:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Demo.lean"
            path.write_text(source, encoding="utf-8")
            return [d["name"] for d in extract_declarations.parse_file(path)]

    def test_multiline_string_lines_are_skipped(self):
        source = (
            'def sample : String := "\n'
            "theorem fakeInString : True := trivial\n"
            "namespace Fake\n"
            '"\n'
            "theorem real : True := trivial\n"
        )
        self.assertEqual(self.catalog(source), ["sample", "real"])

    def test_raw_string_lines_are_skipped(self):
        source = (
            'def sample : String := r#"\n'
            "theorem fakeInRawString : True := trivial\n"
            '"#\n'
            "theorem real : True := trivial\n"
        )
        self.assertEqual(self.catalog(source), ["sample", "real"])

    def test_escaped_quote_does_not_end_the_string(self):
        source = (
            'def sample : String := "a \\"\n'
            "theorem fakeAfterEscapedQuote : True := trivial\n"
            '"\n'
            "theorem real : True := trivial\n"
        )
        self.assertEqual(self.catalog(source), ["sample", "real"])


if __name__ == "__main__":
    unittest.main()
