#!/usr/bin/env python3
"""Nav inject/revert must read duplicate attributes the way browsers do.

HTML keeps the first occurrence of a duplicated attribute and ignores the
rest. Building ``dict(attrs)`` kept the last, so a nav written
``<div id="arklib-global-nav" id="other">`` was invisible to revert (left
in place on a success exit) and unrecognised by inject (a second nav was
injected), while ``id="other" id="arklib-global-nav"`` counted as a nav
the browser never shows.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]


def load(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / f"scripts/{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


INJECT = load("inject_nav")
REVERT = load("revert_nav")


class NavDuplicateAttributesTests(unittest.TestCase):
    def test_first_id_wins_for_revert_and_inject(self):
        nav = '<div id="arklib-global-nav" id="other"><div>nav</div></div>'
        with tempfile.TemporaryDirectory() as directory:
            page = Path(directory) / "index.html"
            page.write_text(nav + "<p>keep</p>", encoding="utf-8")
            REVERT.revert_nav(directory)
            self.assertEqual(page.read_text(encoding="utf-8"), "<p>keep</p>")
        points = INJECT._InsertionPoints(
            f"<html><head></head><body>{nav}</body></html>", "global_nav.css")
        self.assertTrue(points.has_nav)

    def test_shadowed_id_is_not_a_nav(self):
        shadowed = '<div id="other" id="arklib-global-nav"><div>nav</div></div>'
        points = INJECT._InsertionPoints(
            f"<html><head></head><body>{shadowed}</body></html>",
            "global_nav.css")
        self.assertFalse(points.has_nav)


if __name__ == "__main__":
    unittest.main()
