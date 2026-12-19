"""Every bullet spelling of the CONTRIBUTING type list counts.

`allowed_types` matched only ``* `name`:`` at column zero with a
letters-only name. A type added to the list with a `-` or `+` bullet,
an indented bullet, a space before the colon, or a hyphen or digit in
its name (``ci-cd``) was silently dropped from the allowed list, so a
title using that documented type was reported invalid -- and the
error message listed fewer types than CONTRIBUTING.md pins. The
title patterns likewise could not spell a hyphenated type at all.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    "check_pr_title_types",
    Path(__file__).resolve().parents[1] / "check-pr-title.py")
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


class AllowedTypesTests(unittest.TestCase):
    def test_all_bullet_spellings_are_read(self):
        text = (
            "**Types:**\n"
            "* `feat`: New feature\n"
            "- `fix`: Bug fix\n"
            "+ `ci-cd`: CI changes\n"
            "  * `doc2` : Documentation\n"
            "\n"
            "**Subject:**\n"
            "* Use imperative, present tense.\n"
        )
        with tempfile.TemporaryDirectory() as directory:
            contributing = Path(directory) / "CONTRIBUTING.md"
            contributing.write_text(text, encoding="utf-8")
            types = checker.allowed_types(contributing)
        self.assertEqual(types, ["feat", "fix", "ci-cd", "doc2"])
        self.assertEqual(checker.problems("ci-cd: add a bound", types), [])
        self.assertEqual(checker.problems("doc2(scripts): refresh it", types), [])
        self.assertNotEqual(checker.problems("bogus: add a bound", types), [])


if __name__ == "__main__":
    unittest.main()
