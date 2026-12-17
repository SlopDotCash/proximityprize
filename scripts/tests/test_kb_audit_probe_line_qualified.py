"""Regression tests: line-qualified evidence mentions count as references."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import audit_probe_retention


class LineQualifiedMentionTests(unittest.TestCase):
    BY_NAME = {
        "foo.py": ["scripts/probes/a/foo.py", "scripts/probes/b/foo.py"],
        "bar.py": ["scripts/probes/bar.py"],
    }

    def targets(self, text):
        return audit_probe_retention.reference_targets(text, self.BY_NAME)

    def test_colon_line_mention(self):
        self.assertEqual(self.targets("see bar.py:42 for details"),
                         {"scripts/probes/bar.py"})

    def test_github_anchor_mention(self):
        self.assertEqual(self.targets("see bar.py#L7 for details"),
                         {"scripts/probes/bar.py"})

    def test_path_qualified_line_mention_stays_specific(self):
        self.assertEqual(
            self.targets("see scripts/probes/a/foo.py:3:5"),
            {"scripts/probes/a/foo.py"},
        )

    def test_plain_mention_still_counts(self):
        self.assertEqual(self.targets("see bar.py"), {"scripts/probes/bar.py"})


if __name__ == "__main__":
    unittest.main()
