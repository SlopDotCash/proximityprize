#!/usr/bin/env python3
"""build-web must refuse symlinked website assets before copying them.

`cp -a website/library/. build/site/` preserves symlinks, so a linked
asset landed in the assembled site as a link out of the repository: a
linked `docs/` directory was written through when the generated docs
were copied into it, and a linked page at the site root was deployed
as-is. The build now refuses linked assets before clearing build/site.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]


class BuildWebSymlinkedAssetsTests(unittest.TestCase):
    def run_build_web(self, link_name, link_target_is_dir):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts").mkdir()
            shutil.copy(ROOT / "scripts/build-web.sh",
                        root / "scripts/build-web.sh")
            library = root / "website/library"
            library.mkdir(parents=True)
            (library / "index.html").write_text("<body>home</body>\n",
                                                encoding="utf-8")
            outside = root / "outside"
            if link_target_is_dir:
                outside.mkdir()
            else:
                outside.write_text("outside\n", encoding="utf-8")
            os.symlink(outside, library / link_name)
            result = subprocess.run(
                ["bash", "scripts/build-web.sh"], cwd=root,
                capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn("symlink", result.stderr)
            # Refused before the previous site is cleared or copied into,
            # and nothing was written through the link.
            self.assertFalse((root / "build/site").exists())
            if link_target_is_dir:
                self.assertEqual(list(outside.iterdir()), [])
            else:
                self.assertEqual(outside.read_text(encoding="utf-8"),
                                 "outside\n")

    def test_symlinked_page_is_refused(self):
        self.run_build_web("evil.html", link_target_is_dir=False)

    def test_symlinked_docs_directory_is_refused(self):
        self.run_build_web("docs", link_target_is_dir=True)


if __name__ == "__main__":
    unittest.main()
