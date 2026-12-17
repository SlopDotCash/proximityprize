import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import audit_probe_retention as apr

BY_NAME = {
    "foo.py": ["scripts/probes/a/foo.py", "scripts/probes/b/foo.py"],
}


class BackslashMentionTests(unittest.TestCase):
    def test_windows_path_mention_points_at_one_file(self):
        self.assertEqual(
            apr.reference_targets(
                r"see scripts\probes\a\foo.py please", BY_NAME),
            {"scripts/probes/a/foo.py"})

    def test_mixed_separator_mention_points_at_one_file(self):
        self.assertEqual(
            apr.reference_targets(
                r"see scripts/probes\b\foo.py please", BY_NAME),
            {"scripts/probes/b/foo.py"})

    def test_bare_and_slash_mentions_still_work(self):
        self.assertEqual(
            apr.reference_targets("see foo.py", BY_NAME),
            {"scripts/probes/a/foo.py", "scripts/probes/b/foo.py"})
        self.assertEqual(
            apr.reference_targets("see scripts/probes/a/foo.py", BY_NAME),
            {"scripts/probes/a/foo.py"})


if __name__ == "__main__":
    unittest.main()
