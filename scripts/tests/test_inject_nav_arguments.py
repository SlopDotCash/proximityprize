"""inject_nav takes exactly one argument and must refuse extras.

``inject_nav.py build/site --dry-run`` used to ignore the flag and write
the nav into every page anyway, because the entry point only checked
that at least one argument was present. It is the writer-script twin of
the stray-argv guards already applied to the other scripts.
"""
import shutil
import subprocess
import tempfile
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "inject_nav.py"
PAGE = "<html><head></head><body><p>hi</p></body></html>"


class InjectNavArgumentTests(unittest.TestCase):
    def make_site(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        base = Path(temp.name)
        docs = base / "docs"
        docs.mkdir()
        page = docs / "index.html"
        page.write_text(PAGE, encoding="utf-8")
        return base, page

    def run_script(self, *args):
        return subprocess.run([sys.executable, str(SCRIPT), *args],
                              capture_output=True, text=True)

    def test_extra_flag_refused_and_nothing_written(self):
        base, page = self.make_site()
        result = self.run_script(str(base), "--dry-run")
        self.assertEqual(result.returncode, 2)
        self.assertEqual(page.read_text(encoding="utf-8"), PAGE)

    def test_missing_argument_refused(self):
        result = self.run_script()
        self.assertEqual(result.returncode, 2)

    def test_single_argument_still_injects(self):
        base, page = self.make_site()
        result = self.run_script(str(base))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("arklib-global-nav", page.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()


class InjectNavEmptyTargetTests(unittest.TestCase):
    def test_empty_target_refused_and_cwd_untouched(self):
        with tempfile.TemporaryDirectory() as tmp:
            docs = Path(tmp, "docs")
            docs.mkdir()
            page = docs / "index.html"
            page.write_text(PAGE, encoding="utf-8")
            result = subprocess.run(
                [sys.executable, str(SCRIPT), ""],
                capture_output=True, text=True, cwd=tmp, timeout=60,
            )
            self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
            self.assertEqual(page.read_text(encoding="utf-8"), PAGE)
