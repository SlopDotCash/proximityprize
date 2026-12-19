"""Only the injected <div> counts as an already-present nav.

inject_nav treated any element with id="arklib-global-nav" as the nav,
so a page carrying that id on a placeholder <span> (and the stylesheet
link) was skipped as already injected, with no nav links on it.
revert_nav only ever removes the <div> block inject_nav writes.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import inject_nav


def points(body):
    page = ("<html><head>"
            '<link rel="stylesheet" href="../global_nav.css">'
            f"</head><body>{body}</body></html>")
    return inject_nav._InsertionPoints(page, "../global_nav.css")


class NonDivNavIdTests(unittest.TestCase):
    def test_span_with_nav_id_is_not_the_nav(self):
        found = points('<span id="arklib-global-nav"></span><p>hi</p>')
        self.assertTrue(found.has_css)
        self.assertFalse(found.has_nav)

    def test_injected_div_is_the_nav(self):
        found = points('<div id="arklib-global-nav"><div>links</div></div>')
        self.assertTrue(found.has_nav)


if __name__ == "__main__":
    unittest.main()
