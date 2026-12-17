import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from audit_probe_retention import reference_targets

BY_NAME = {"foo.py": ["scripts/probes/a/foo.py", "scripts/probes/b/foo.py"]}


class DotDotQueryMentionTests(unittest.TestCase):
    def test_dotdot_relative_mention_is_specific(self):
        self.assertEqual(
            reference_targets("see ../probes/a/foo.py for details", BY_NAME),
            {"scripts/probes/a/foo.py"})

    def test_query_string_mention_counted(self):
        self.assertEqual(
            reference_targets("scripts/probes/a/foo.py?plain=1#L7", BY_NAME),
            {"scripts/probes/a/foo.py"})
        self.assertEqual(
            reference_targets("foo.py?plain=1", BY_NAME),
            {"scripts/probes/a/foo.py", "scripts/probes/b/foo.py"})

    def test_plain_mentions_unchanged(self):
        self.assertEqual(
            reference_targets("a/foo.py", BY_NAME), {"scripts/probes/a/foo.py"})
        self.assertEqual(reference_targets("unrelated.md", BY_NAME), set())


if __name__ == "__main__":
    unittest.main()
