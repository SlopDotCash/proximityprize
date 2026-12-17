"""A LaTeX url wrapper must span the whole field to unwrap.

``\\url{https://...} {mirror}`` is not a pure wrapper: the greedy
``\\url`` match folded the trailing braced group into the reference,
emitting ``https://...} {mirror`` as the canonical URL, and the
``\\href`` check likewise accepted any value merely ending in ``}``.
The same fields with unbraced trailing text were already left literal.
A wrapper that does span the field -- including a braced segment inside
the URL itself -- must still unwrap.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from common import canonical_url


class UrlWrapperTrailingGroupTests(unittest.TestCase):
    def test_url_wrapper_with_trailing_group_left_literal(self):
        wrapped = r"\url{https://example.com/paper} {mirror}"
        self.assertEqual(canonical_url({"url": wrapped}), wrapped)

    def test_href_wrapper_with_trailing_group_left_literal(self):
        wrapped = r"\href{https://example.com/paper}{paper} {mirror}"
        self.assertEqual(canonical_url({"url": wrapped}), wrapped)

    def test_url_wrapper_with_braced_segment_still_unwraps(self):
        self.assertEqual(
            canonical_url({"url": r"\url{https://example.com/a{b}}"}),
            "https://example.com/a{b}")

    def test_href_wrapper_with_braced_segment_still_unwraps(self):
        self.assertEqual(
            canonical_url(
                {"url": r"\href{https://example.com/a{b}}{paper}"}),
            "https://example.com/a{b}")

    def test_plain_wrappers_still_unwrap(self):
        self.assertEqual(
            canonical_url({"url": r"\url{https://example.com/paper}"}),
            "https://example.com/paper")
        self.assertEqual(
            canonical_url(
                {"url": r"\href{https://example.com/paper}{paper}"}),
            "https://example.com/paper")


if __name__ == "__main__":
    unittest.main()
