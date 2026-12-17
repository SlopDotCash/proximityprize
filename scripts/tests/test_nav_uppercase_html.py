"""Nav injection/revert must not skip pages named with an uppercase suffix.

Static hosts serve ``PAGE.HTML`` like any other page, but both scripts
matched only a lowercase ``.html`` suffix: injection exited 0 with no nav
on such a page, and revert exited 0 leaving an injected nav in place.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest


def load(name):
    path = Path(__file__).resolve().parents[1] / f"{name}.py"
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


INJECT = load("inject_nav")
REVERT = load("revert_nav")


class UppercaseHtmlNavTests(unittest.TestCase):
    def test_uppercase_page_cannot_overwrite_a_hard_link(self):
        with tempfile.TemporaryDirectory() as directory:
            site = Path(directory) / "site"
            site.mkdir()
            target = Path(directory) / "outside"
            text = "<html><head></head><body>outside</body></html>"
            target.write_text(text)
            (site / "linked.HTML").hardlink_to(target)
            with self.assertRaisesRegex(RuntimeError, "hard-linked"):
                INJECT.inject_nav(str(site), str(site))
            with self.assertRaisesRegex(RuntimeError, "hard-linked"):
                REVERT.revert_nav(str(site))
            self.assertEqual(target.read_text(), text)

    def test_inject_and_revert_uppercase_html_page(self):
        with tempfile.TemporaryDirectory() as directory:
            site = Path(directory) / "site"
            docs = site / "docs"
            docs.mkdir(parents=True)
            page = docs / "PAGE.HTML"
            page.write_text(
                "<html><head></head><body>page</body></html>",
                encoding="utf-8")
            INJECT.inject_nav(str(docs), str(site))
            injected = page.read_text(encoding="utf-8")
            self.assertIn('id="arklib-global-nav"', injected)
            self.assertIn("global_nav.css", injected)
            REVERT.revert_nav(str(docs))
            reverted = page.read_text(encoding="utf-8")
            self.assertNotIn("arklib-global-nav", reverted)
            self.assertNotIn("global_nav.css", reverted)


if __name__ == "__main__":
    unittest.main()
