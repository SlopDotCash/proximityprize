"""prepare-docbuild must not copy the bibliography through a link.

`scripts/prepare-docbuild.sh` copies the blueprint bibliography to
`docbuild/docs/references.bib` and then updates the docbuild Lake
package. With `docbuild`, `docbuild/docs` or the destination file
itself a symlink (or the destination hard-linked to another file),
the copy overwrote the link target -- a file outside the generated
docbuild tree -- before Lake ever ran.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]


class PrepareDocbuildLinkTests(unittest.TestCase):
    def run_prepare(self, root: Path) -> subprocess.CompletedProcess:
        scripts = root / "scripts"
        scripts.mkdir(parents=True, exist_ok=True)
        shutil.copy2(SCRIPTS / "prepare-docbuild.sh",
                     scripts / "prepare-docbuild.sh")
        lake = scripts / "lake-locked.sh"
        lake.write_text("#!/usr/bin/env bash\ntouch lake-ran\n")
        lake.chmod(0o755)
        subprocess.run(["git", "init", "-q"], cwd=root, check=True)
        bibliography = root / "website/blueprint/src/references.bib"
        bibliography.parent.mkdir(parents=True, exist_ok=True)
        bibliography.write_text("fixture bibliography\n", encoding="utf-8")
        return subprocess.run(
            ["bash", "scripts/prepare-docbuild.sh"], cwd=root,
            capture_output=True, text=True)

    def test_symlinked_destination_is_refused_before_copying(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            sentinel = root / "sentinel.md"
            sentinel.write_text("keep\n", encoding="utf-8")
            dest_dir = root / "docbuild/docs"
            dest_dir.mkdir(parents=True)
            (dest_dir / "references.bib").symlink_to(sentinel)
            result = self.run_prepare(root)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertEqual(sentinel.read_text(encoding="utf-8"), "keep\n")
            self.assertFalse((root / "lake-ran").exists())

    def test_symlinked_docs_directory_is_refused_before_copying(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            outside = root / "outside"
            outside.mkdir()
            (root / "docbuild").mkdir()
            (root / "docbuild/docs").symlink_to(
                outside, target_is_directory=True)
            result = self.run_prepare(root)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertFalse((outside / "references.bib").exists())
            self.assertFalse((root / "lake-ran").exists())

    def test_hard_linked_destination_is_refused_before_copying(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            sentinel = root / "sentinel.md"
            sentinel.write_text("keep\n", encoding="utf-8")
            dest_dir = root / "docbuild/docs"
            dest_dir.mkdir(parents=True)
            os.link(sentinel, dest_dir / "references.bib")
            result = self.run_prepare(root)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertEqual(sentinel.read_text(encoding="utf-8"), "keep\n")
            self.assertFalse((root / "lake-ran").exists())

    def test_plain_destination_still_copies(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            result = self.run_prepare(root)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            copied = root / "docbuild/docs/references.bib"
            self.assertEqual(copied.read_text(encoding="utf-8"),
                             "fixture bibliography\n")
            self.assertTrue((root / "lake-ran").exists())


if __name__ == "__main__":
    unittest.main()
