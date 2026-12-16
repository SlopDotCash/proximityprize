"""A ``..`` after a symlinked component must not bypass the nav guards.

Both nav scripts refuse a symlinked root directory, but only checked the
final component: ``link/sub/..`` denotes the link target itself while its
final component is ``..``, so ``Path(...).is_symlink()`` was False and the
walk rewrote pages through the link. A plain ``real/sub/..`` spelling,
with no symlink involved, must keep working.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
PAGE = "<html><head></head><body>External</body></html>"
NAV = '<div id="arklib-global-nav"><div>nav</div></div>'


class NavSymlinkDotDotTest(unittest.TestCase):
    def run_script(self, name, target):
        return subprocess.run(
            [sys.executable, str(SCRIPTS / name), str(target)],
            capture_output=True, text=True)

    def make_link(self, base):
        external = base / "external"
        (external / "sub").mkdir(parents=True)
        (external / "docs").mkdir()
        link = base / "link"
        link.symlink_to(external, target_is_directory=True)
        return external, link

    def test_revert_refuses_dotdot_through_symlink(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            external, link = self.make_link(base)
            page = external / "page.html"
            page.write_text(NAV + "body", encoding="utf-8")
            result = self.run_script(
                "revert_nav.py", link / "sub" / "..")
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertEqual(page.read_text(encoding="utf-8"),
                             NAV + "body")

    def test_inject_refuses_dotdot_through_symlink(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            external, link = self.make_link(base)
            page = external / "docs" / "page.html"
            page.write_text(PAGE, encoding="utf-8")
            result = self.run_script(
                "inject_nav.py", link / "sub" / "..")
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertEqual(page.read_text(encoding="utf-8"), PAGE)

    def test_plain_dotdot_still_processed(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            site = base / "site"
            (site / "sub").mkdir(parents=True)
            page = site / "page.html"
            page.write_text(NAV + "body", encoding="utf-8")
            result = self.run_script(
                "revert_nav.py", site / "sub" / "..")
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertEqual(page.read_text(encoding="utf-8"), "body")


if __name__ == "__main__":
    unittest.main()
