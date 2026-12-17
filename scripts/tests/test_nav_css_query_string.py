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


class NavCssQueryStringTests(unittest.TestCase):
    def test_revert_removes_cache_busted_css_link(self):
        own = '<link rel="stylesheet" href="../foo-global_nav.css?v=3">'
        injected = '<link rel="stylesheet" href="../global_nav.css?v=3">'
        with tempfile.TemporaryDirectory() as directory:
            page = Path(directory) / "index.html"
            page.write_text(own + injected + "<p>keep</p>", encoding="utf-8")
            REVERT.revert_nav(directory)
            self.assertEqual(page.read_text(encoding="utf-8"), own + "<p>keep</p>")

    def test_inject_recognises_cache_busted_css_link(self):
        with tempfile.TemporaryDirectory() as directory:
            site = Path(directory) / "site"
            docs = site / "docs"
            docs.mkdir(parents=True)
            page = docs / "index.html"
            page.write_text(
                "<html><head>"
                '<link rel="stylesheet" href="../global_nav.css?v=3">'
                "</head><body>"
                '<div id="arklib-global-nav">x</div>'
                "</body></html>",
                encoding="utf-8")
            INJECT.inject_nav(str(docs), str(site))
            self.assertEqual(
                page.read_text(encoding="utf-8").count("global_nav.css"), 1)

    def test_inject_recognises_dot_prefixed_css_link(self):
        with tempfile.TemporaryDirectory() as directory:
            site = Path(directory) / "site"
            docs = site / "docs"
            docs.mkdir(parents=True)
            (site / "global_nav.css").write_text("", encoding="utf-8")
            page = site / "index.html"
            page.write_text(
                "<html><head>"
                '<link rel="stylesheet" href="./global_nav.css">'
                "</head><body>"
                '<div id="arklib-global-nav">x</div>'
                "</body></html>",
                encoding="utf-8")
            INJECT.inject_nav(str(site), str(site))
            self.assertEqual(
                page.read_text(encoding="utf-8").count("global_nav.css"), 1)


if __name__ == "__main__":
    unittest.main()
