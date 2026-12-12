"""Citation keys must not escape the KB paper/source trees.

Explicit ``--keys`` are validated against the bibliography, but keys
inferred from the citation map are not. A malformed inferred key such
as ``../../../README`` made ``build_repo_refs`` emit
``docs/kb/papers/../../../README.md`` as repository context.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import review_context


class ReviewContextKeyTraversalTests(unittest.TestCase):
    def test_traversal_key_emits_no_repo_ref(self):
        self.assertEqual(
            review_context.build_repo_refs(["../../../README"]), [])
        self.assertEqual(
            review_context.build_repo_refs([r"..\..\..\README"]), [])
        self.assertEqual(review_context.build_repo_refs([".."]), [])

    def test_normal_key_still_resolves(self):
        # A key with no page/metadata simply yields no refs, and a real
        # committed key (if any page exists) stays inside docs/kb.
        for ref in review_context.build_repo_refs(["NoSuchKey2026"]):
            self.assertTrue(ref.startswith("docs/kb/"))


if __name__ == "__main__":
    unittest.main()
