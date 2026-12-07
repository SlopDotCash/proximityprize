import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))

import lint  # noqa: E402


class ParseFrontmatterTest(unittest.TestCase):
    def test_duplicate_key_is_reported(self) -> None:
        errors: list[str] = []
        fields = lint.parse_frontmatter(
            "---\nbibkey: wrong\nbibkey: right\n---\n",
            errors,
            "papers/right.md",
        )
        self.assertEqual(fields["bibkey"], "right")
        self.assertEqual(
            errors, ["Duplicate frontmatter key 'bibkey' in papers/right.md"]
        )

    def test_unique_keys_report_nothing(self) -> None:
        errors: list[str] = []
        fields = lint.parse_frontmatter(
            "---\nbibkey: right\ntitle: Right\n---\n",
            errors,
            "papers/right.md",
        )
        self.assertEqual(fields, {"bibkey": "right", "title": "Right"})
        self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
