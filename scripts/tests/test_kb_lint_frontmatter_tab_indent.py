import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint


class FrontmatterTabIndentTests(unittest.TestCase):
    def test_tab_indented_nested_key_not_top_level(self):
        fields = lint.parse_frontmatter(
            "---\nparent:\n\tbibkey: Wrong\n---\nbody\n")
        self.assertNotIn("bibkey", fields)

    def test_comment_and_list_lines_not_fields(self):
        fields = lint.parse_frontmatter(
            "---\n# bibkey: Wrong\n- bibkey: AlsoWrong\nbibkey: Right\n---\n")
        self.assertEqual(fields.get("bibkey"), "Right")
        self.assertEqual(set(fields), {"bibkey"})

    def test_top_level_fields_unchanged(self):
        fields = lint.parse_frontmatter("---\nbibkey: K\ntitle: T\n---\n")
        self.assertEqual(fields, {"bibkey": "K", "title": "T"})


if __name__ == "__main__":
    unittest.main()
