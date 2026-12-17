"""A global_nav.css href padded with URL whitespace is already injected.

Browsers strip tab/CR/LF anywhere in a URL and trim leading/trailing
C0 controls and spaces, so ``href=" ../global_nav.css "`` loads the
injected stylesheet. Comparing the raw attribute missed it:
inject_nav added a duplicate link and revert_nav left the link
behind while reporting success.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]


def _load(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / "scripts" / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


NAV = _load("inject_nav")
REVERT = _load("revert_nav")

PADDED = (
    " ../global_nav.css ",
    "\t../global_nav.css\n",
    "../global_nav.css\t",
    "  ../global_nav.css?v=1 ",
)


class NavCssHrefWhitespaceTests(unittest.TestCase):
    def test_padded_stylesheet_counts_as_injected(self):
        for href in PADDED:
            with self.subTest(href=href):
                with tempfile.TemporaryDirectory() as directory:
                    site = Path(directory) / "site"
                    docs = site / "docs"
                    docs.mkdir(parents=True)
                    page = docs / "index.html"
                    page.write_text(
                        f'<html><head><link rel="stylesheet" href="{href}"></head>'
                        '<body><div id="arklib-global-nav"></div>API</body></html>',
                        encoding="utf-8")
                    NAV.inject_nav(str(docs), str(site))
                    self.assertEqual(page.read_text(encoding="utf-8").count("global_nav.css"), 1)

    def test_padded_stylesheet_is_reverted(self):
        for href in PADDED:
            with self.subTest(href=href):
                with tempfile.TemporaryDirectory() as directory:
                    page = Path(directory) / "index.html"
                    page.write_text(
                        f'<link rel="stylesheet" href="{href}"><p>keep</p>',
                        encoding="utf-8")
                    REVERT.revert_nav(directory)
                    self.assertEqual(page.read_text(encoding="utf-8"), "<p>keep</p>")


if __name__ == "__main__":
    unittest.main()
