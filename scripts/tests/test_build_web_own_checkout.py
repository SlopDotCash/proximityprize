"""build-web.sh must build its own checkout, not the symlink's tree.

The script resolved its repository with ``dirname "${BASH_SOURCE[0]}"``,
which names the link's directory: invoking it through a symlink placed in
another checkout cleared that checkout's ``build/site``, copied its
``website/library``, and ran its lake wrapper, reporting success for a
tree it never looked at. It now resolves its own directory, following
symlinks, and builds the checkout it lives in.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "build-web.sh"


class BuildWebOwnCheckout(unittest.TestCase):
    def make_tree(self, root: Path, label: str) -> None:
        scripts = root / "scripts"
        scripts.mkdir(parents=True)
        library = root / "website" / "library"
        library.mkdir(parents=True)
        (library / "index.html").write_text(label + " site\n",
                                            encoding="utf-8")
        docs = root / "docbuild" / ".lake" / "build" / "doc"
        docs.mkdir(parents=True)
        (docs / "index.html").write_text(label + " docs\n",
                                         encoding="utf-8")
        # Stubs record which tree they ran in; the marker lands in the
        # root of the tree the wrapper cd'ed to.
        for name in ("lake-locked.sh", "prepare-docbuild.sh"):
            stub = scripts / name
            stub.write_text("#!/usr/bin/env bash\npwd -P >> lake-ran.txt\n",
                            encoding="utf-8")
            stub.chmod(0o755)
        (scripts / "inject_nav.py").write_text("", encoding="utf-8")

    def test_invoked_through_symlink_from_another_checkout(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            own = base / "own"
            caller = base / "caller"
            self.make_tree(own, "own")
            self.make_tree(caller, "caller")
            shutil.copy2(SCRIPT, own / "scripts" / "build-web.sh")
            (caller / "scripts" / "build-web.sh").symlink_to(
                own / "scripts" / "build-web.sh")
            sentinel = caller / "build" / "site" / "sentinel.txt"
            sentinel.parent.mkdir(parents=True)
            sentinel.write_text("keep\n", encoding="utf-8")
            stub_bin = base / "bin"
            stub_bin.mkdir()
            uv = stub_bin / "uv"
            uv.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            uv.chmod(0o755)
            env = dict(os.environ)
            env["PATH"] = str(stub_bin) + os.pathsep + env["PATH"]
            result = subprocess.run(
                ["bash", str(caller / "scripts" / "build-web.sh")],
                cwd=caller, env=env, capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            built = own / "build" / "site" / "index.html"
            self.assertEqual(built.read_text(encoding="utf-8"), "own site\n")
            marker = (own / "lake-ran.txt").read_text(
                encoding="utf-8").splitlines()
            self.assertTrue(marker)
            self.assertEqual({Path(line) for line in marker},
                             {own.resolve()})
            # The caller's tree is untouched: its previous site survives
            # and none of its stubs ran.
            self.assertEqual(sentinel.read_text(encoding="utf-8"), "keep\n")
            self.assertFalse((caller / "build" / "site" / "index.html").exists())
            self.assertFalse((caller / "lake-ran.txt").exists())


if __name__ == "__main__":
    unittest.main()
