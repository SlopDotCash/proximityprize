"""Nav tools recognise a whitespace-spelled css href.

Browsers strip leading/trailing C0 controls and spaces from a URL and
remove tab/LF/CR anywhere in it, so a page linking
``" ../global_nav.css "`` (or ``"../global_\\tnav.css"``) loads the
injected stylesheet, but inject_nav compared the raw href and injected
a second link, and revert_nav matched the raw basename and left the
link behind on a success exit.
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

SPELLINGS = (
    " ../global_nav.css ",
    "\t../global_nav.css\n",
    "../global_\tnav.css",
    "../glo\nbal_nav.css",
    "../global_nav.css\r\n",
    "\x1f../global_nav.css\x0c",
    "../global_\rnav.css?version=2#link",
)


class NavCssWhitespaceHrefTests(unittest.TestCase):
    def test_revert_removes_whitespace_spelled_links(self):
        for href in SPELLINGS:
            page = f'<link rel="stylesheet" href="{href}"><p>x</p>'
            self.assertEqual(REVERT._without_nav(page), "<p>x</p>", href)

    def test_revert_keeps_lookalike(self):
        # A non-breaking space is not stripped by URL parsing; the
        # browser requests a different file, so the link stays.
        page = '<link rel="stylesheet" href="../\u00a0global_nav.css"><p>x</p>'
        self.assertEqual(REVERT._without_nav(page), page)

    def test_inject_recognises_existing_link(self):
        for href in SPELLINGS:
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                (root / "sub").mkdir()
                page = root / "sub" / "index.html"
                page.write_text(
                    "<html><head>"
                    f'<link rel="stylesheet" href="{href}">'
                    "</head><body><p>x</p></body></html>",
                    encoding="utf-8")
                INJECT.inject_nav(str(root), str(root))
                result = page.read_bytes().decode("utf-8")
                self.assertIn('id="arklib-global-nav"', result)
                self.assertIn(f'<link rel="stylesheet" href="{href}">', result)
                self.assertEqual(result.count("<link "), 1, href)
                INJECT.inject_nav(str(root), str(root))
                self.assertEqual(page.read_bytes(), result.encode("utf-8"))


if __name__ == "__main__":
    unittest.main()
