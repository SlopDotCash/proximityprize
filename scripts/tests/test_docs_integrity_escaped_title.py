import importlib.util
from pathlib import Path
import sys
import unittest

spec = importlib.util.spec_from_file_location(
    "check_docs_integrity_escaped_title",
    Path(__file__).resolve().parents[1] / "check-docs-integrity.py")
checker = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = checker
spec.loader.exec_module(checker)


class EscapedTitleTests(unittest.TestCase):
    def test_escaped_quote_in_title_keeps_destination(self):
        for raw in (r'a.md "the \"draft\" title"',
                    r"a.md 'the \'draft\' title'",
                    r"a.md (the \) draft)"):
            with self.subTest(raw=raw):
                self.assertEqual(checker.link_destination(raw), "a.md")

    def test_escaped_greater_than_in_angle_destination(self):
        self.assertEqual(
            checker.link_destination(r"<a\>b.md>"), "a>b.md")
        self.assertEqual(
            checker.link_destination('a.md "plain title"'), "a.md")


if __name__ == "__main__":
    unittest.main()
