import importlib.util
from pathlib import Path
import sys
import unittest

DOCS = Path(__file__).resolve().parents[1] / "check-docs-integrity.py"
spec = importlib.util.spec_from_file_location("check_docs_integrity_titles", DOCS)
docs = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = docs
spec.loader.exec_module(docs)


class LinkTitleTests(unittest.TestCase):
    def test_unbalanced_open_paren_in_quoted_title(self):
        self.assertEqual(
            docs.link_targets('[x](missing.md "(draft")'),
            ['missing.md "(draft"'])

    def test_unbalanced_close_paren_in_quoted_title(self):
        self.assertEqual(
            docs.link_targets('[x](a.md "title ) more")'),
            ['a.md "title ) more"'])

    def test_close_paren_in_angle_destination(self):
        self.assertEqual(
            docs.link_targets("[x](<a ) b.md>)"),
            ["<a ) b.md>"])

    def test_balanced_destination_parens_still_work(self):
        self.assertEqual(
            docs.link_targets("[x](file_(1).md)"),
            ["file_(1).md"])


if __name__ == "__main__":
    unittest.main()
