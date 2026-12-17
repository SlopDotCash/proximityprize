"""A symlinked subdirectory must not pass nav injection/reversion.

``os.walk`` lists a symlinked subdirectory in ``dirs`` but never
descends into it, so every page under the link was silently skipped
while both scripts still exited 0 -- the nav was missing (or left
behind) on those pages despite the reported success. A symlinked
docs/blueprint root is already refused; a nested one must be too,
without writing through the link.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
PAGE = "<html><head></head><body>External</body></html>"
NAV = '<div id="arklib-global-nav"><div>nav</div></div>'


class NavSymlinkedSubdirectoryTest(unittest.TestCase):
    def run_script(self, name, target):
        return subprocess.run(
            [sys.executable, str(SCRIPTS / name), str(target)],
            capture_output=True, text=True)

    def test_inject_refuses_symlinked_subdirectory(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            external = base / "external"
            external.mkdir()
            page = external / "page.html"
            page.write_text(PAGE, encoding="utf-8")
            docs = base / "docs"
            docs.mkdir()
            (docs / "index.html").write_text(PAGE, encoding="utf-8")
            (docs / "link").symlink_to(external, target_is_directory=True)
            result = self.run_script("inject_nav.py", base)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertEqual(page.read_text(encoding="utf-8"), PAGE)

    def test_revert_refuses_symlinked_subdirectory(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            external = base / "external"
            external.mkdir()
            page = external / "page.html"
            page.write_text(NAV + "body", encoding="utf-8")
            target = base / "site"
            target.mkdir()
            (target / "index.html").write_text(NAV + "body",
                                               encoding="utf-8")
            (target / "link").symlink_to(external,
                                         target_is_directory=True)
            result = self.run_script("revert_nav.py", target)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertEqual(page.read_text(encoding="utf-8"),
                             NAV + "body")

    def test_plain_subdirectory_still_processed(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            docs = base / "docs"
            sub = docs / "sub"
            sub.mkdir(parents=True)
            page = sub / "index.html"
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
