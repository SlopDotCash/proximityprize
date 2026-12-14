"""Nav tools recognise a backslash or percent-encoded css href.

A page linking ``..\\global_nav.css`` or ``../global%5fnav.css`` loads
the injected stylesheet in the browser, but inject_nav compared the
href exactly and injected a second link, and revert_nav matched the
basename exactly and left the link behind on a success exit.
"""

import importlib.util
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]


def load(name):
    spec = importlib.util.spec_from_file_location(
        name, ROOT / "scripts" / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


INJECT = load("inject_nav")
REVERT = load("revert_nav")


class NavCssHrefSpellingTests(unittest.TestCase):
    def test_revert_removes_backslash_and_encoded_links(self):
        for href in (r"..\global_nav.css", "../global%5fnav.css",
                     "../global_nav%2ecss", r"..\global%5fnav.css"):
            page = f'<link rel="stylesheet" href="{href}"><p>x</p>'
            self.assertEqual(REVERT._without_nav(page), "<p>x</p>", href)

    def test_revert_keeps_lookalike(self):
        page = '<link rel="stylesheet" href="../foo-global%5fnav.css"><p>x</p>'
        self.assertEqual(REVERT._without_nav(page), page)

    def test_inject_recognises_existing_link(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "sub").mkdir()
            page = root / "sub" / "index.html"
            page.write_text(
                "<html><head>"
                '<link rel="stylesheet" href="..\\global_nav.css">'
                "</head><body><p>x</p></body></html>",
                encoding="utf-8")
            INJECT.inject_nav(str(root), str(root))
            self.assertEqual(page.read_text(encoding="utf-8").count(
                "global_nav.css"), 1)


if __name__ == "__main__":
    unittest.main()
