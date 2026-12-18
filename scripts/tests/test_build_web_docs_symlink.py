"""build-web.sh must not write generated docs through a library symlink.

The script refuses a symlinked ``build/site`` output, but a symlinked
``docs`` entry in the authored library was copied into the site as a link,
``mkdir -p build/site/docs`` succeeded through it, and the generated
documentation was copied to the link target outside the repository.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]


class BuildWebDocsSymlink(unittest.TestCase):
    def test_symlinked_library_docs_is_refused_before_copying(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            outside = root / "outside"
            outside.mkdir()
            (outside / "sentinel.txt").write_text("keep\n", encoding="utf-8")
            scripts = root / "scripts"
            scripts.mkdir()
            shutil.copy2(SCRIPTS / "build-web.sh", scripts / "build-web.sh")
            library = root / "website" / "library"
            library.mkdir(parents=True)
            (library / "index.html").write_text("<html>fresh</html>\n",
                                                encoding="utf-8")
            (library / "docs").symlink_to(outside, target_is_directory=True)
            result = subprocess.run(["bash", "scripts/build-web.sh"], cwd=root,
                                    capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertIn("build/site/docs must not be a symlink",
                          result.stderr)
            self.assertEqual(
                (outside / "sentinel.txt").read_text(encoding="utf-8"),
                "keep\n")
            self.assertFalse((outside / "index.html").exists())


if __name__ == "__main__":
    unittest.main()
