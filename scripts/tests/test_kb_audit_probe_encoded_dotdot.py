"""Percent-encoded leading ``../`` evidence mentions still count.

A Markdown link may spell the climb out of a sibling directory with
the dots percent-encoded (``%2e%2e/a/foo.py``); URL normalization
treats a ``%2e%2e`` segment as ``..``, so it points at the same
evidence file as the plain ``../a/foo.py`` spelling, which already
counts. The variant generation stripped leading ``../`` only before
percent-decoding, so the encoded spelling matched nothing and the
file was reported unreferenced. The mention must stay
path-qualified: it points at that file only, not its same-basename
sibling.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import audit_probe_retention as apr

BY_NAME = {"foo.py": ["scripts/probes/a/foo.py",
                      "scripts/probes/b/foo.py"]}


class EncodedDotDotMentionTests(unittest.TestCase):
    def test_encoded_dotdot_mention_references_that_file_only(self):
        for mention in ("%2e%2e/a/foo.py",
                        "%2E%2E/probes/a/foo.py",
                        "..%2fa%2ffoo.py",
                        ".%2e/a/foo.py",
                        "%2e%2e/%2e%2e/a/foo.py",
                        "%2e%2e/a/foo.py?plain=1#L7"):
            with self.subTest(mention=mention):
                self.assertEqual(
                    apr.reference_targets(f"see {mention}", BY_NAME),
                    {"scripts/probes/a/foo.py"})

    def test_plain_and_bare_mentions_unchanged(self):
        self.assertEqual(
            apr.reference_targets("../a/foo.py", BY_NAME),
            {"scripts/probes/a/foo.py"})
        self.assertEqual(
            apr.reference_targets("foo.py", BY_NAME),
            {"scripts/probes/a/foo.py", "scripts/probes/b/foo.py"})
        self.assertEqual(
            apr.reference_targets("unrelated.md", BY_NAME), set())


if __name__ == "__main__":
    unittest.main()
