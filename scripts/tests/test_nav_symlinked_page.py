"""A symlinked page must not pass nav injection/reversion.

Injection skipped a symlinked ``.html`` page silently and reversion
only printed a warning; both still exited 0, so the page was left
without nav (or still carrying it) despite the reported success.
Reversion also followed a symlinked target root and rewrote every
page in the external tree through the link, while injection already
refuses a symlinked docs/blueprint root. All three must now fail
loudly without writing through the link.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
PAGE = "<html><head></head><body>External</body></html>"
NAV = '<div id="arklib-global-nav"><div>nav</div></div>'


class NavSymlinkedPageTest(unittest.TestCase):
    def run_script(self, name, target):
        return subprocess.run(
            [sys.executable, str(SCRIPTS / name), str(target)],
            capture_output=True, text=True)

    def test_inject_refuses_symlinked_page(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            external = base / "external.html"
            external.write_text(PAGE, encoding="utf-8")
            docs = base / "docs"
            docs.mkdir()
            (docs / "index.html").write_text(PAGE, encoding="utf-8")
            (docs / "linked.html").symlink_to(external)
            result = self.run_script("inject_nav.py", base)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertIn("Refusing symlinked page",
                          result.stdout + result.stderr)
            self.assertEqual(external.read_text(encoding="utf-8"), PAGE)

    def test_revert_refuses_symlinked_page(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            external = base / "external.html"
            external.write_text(NAV + "body", encoding="utf-8")
            target = base / "site"
            target.mkdir()
            (target / "index.html").write_text(NAV + "body",
                                               encoding="utf-8")
            (target / "linked.html").symlink_to(external)
            result = self.run_script("revert_nav.py", target)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertIn("Refusing symlinked page",
                          result.stdout + result.stderr)
            self.assertEqual(external.read_text(encoding="utf-8"),
                             NAV + "body")

    def test_revert_refuses_symlinked_root(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            external = base / "external"
            external.mkdir()
            page = external / "index.html"
            page.write_text(NAV + "body", encoding="utf-8")
            link = base / "site"
            link.symlink_to(external, target_is_directory=True)
            result = self.run_script("revert_nav.py", link)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertEqual(page.read_text(encoding="utf-8"),
                             NAV + "body")

    def test_cli_roots_with_a_trailing_separator(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            site = base / "site"
            docs = site / "docs"
            docs.mkdir(parents=True)
            page = docs / "index.html"
            link = base / "link"
            link.symlink_to(site, target_is_directory=True)
            for script, original in (("inject_nav.py", PAGE),
                                     ("revert_nav.py", NAV + "body")):
                with self.subTest(script=script):
                    page.write_text(original, encoding="utf-8")
                    result = self.run_script(script, str(link) + "/")
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("symlink", result.stderr)
                    self.assertEqual(page.read_text(encoding="utf-8"), original)

    def test_plain_page_still_processed(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            docs = base / "docs"
            docs.mkdir()
            page = docs / "index.html"
            page.write_text(PAGE, encoding="utf-8")
            result = self.run_script("inject_nav.py", base)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertIn("arklib-global-nav",
                          page.read_text(encoding="utf-8"))

            page.write_text(NAV + "body", encoding="utf-8")
            result = self.run_script("revert_nav.py", docs)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertEqual(page.read_text(encoding="utf-8"), "body")


if __name__ == "__main__":
    unittest.main()
