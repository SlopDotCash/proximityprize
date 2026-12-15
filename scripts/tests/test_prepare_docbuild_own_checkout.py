"""prepare-docbuild.sh must prepare its own checkout, not the caller's.

The script used to ``cd`` to ``git rev-parse --show-toplevel``, which
resolves the caller's tree: invoking it by path (or through a symlink)
from inside another checkout copied that checkout's bibliography into
its ``docbuild/docs`` and updated its docbuild package, reporting
success for a tree it never looked at. It now resolves its own
directory, following symlinks, and prepares the checkout it lives in.
"""

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "prepare-docbuild.sh"


class PrepareDocbuildOwnCheckout(unittest.TestCase):
    def make_tree(self, root: Path, bibliography: str) -> None:
        scripts = root / "scripts"
        scripts.mkdir(parents=True)
        source = root / "website" / "blueprint" / "src"
        source.mkdir(parents=True)
        (source / "references.bib").write_text(bibliography, encoding="utf-8")
        # Record which tree was prepared: the stub runs in the tree the
        # wrapper cd'ed to, so its marker lands in that tree's root.
        lake = scripts / "lake-locked.sh"
        lake.write_text("#!/usr/bin/env bash\npwd -P > lake-ran.txt\n",
                        encoding="utf-8")
        lake.chmod(0o755)
        subprocess.run(["git", "init", "-q", str(root)], check=True)

    def run_from_caller(self, invocation: Path) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            own = base / "own"
            caller = base / "caller"
            self.make_tree(own, "own bibliography\n")
            self.make_tree(caller, "caller bibliography\n")
            shutil.copy2(SCRIPT, own / "scripts" / "prepare-docbuild.sh")
            if invocation.name == "prepare-docbuild-link.sh":
                invocation = caller / invocation.name
                invocation.symlink_to(own / "scripts" / "prepare-docbuild.sh")
            else:
                invocation = own / "scripts" / "prepare-docbuild.sh"
            result = subprocess.run(
                ["bash", str(invocation)], cwd=caller,
                capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            copied = own / "docbuild" / "docs" / "references.bib"
            self.assertEqual(copied.read_text(encoding="utf-8"),
                             "own bibliography\n")
            marker = (own / "lake-ran.txt").read_text(encoding="utf-8").strip()
            self.assertEqual(Path(marker), own.resolve())
            self.assertFalse((caller / "docbuild").exists())
            self.assertFalse((caller / "lake-ran.txt").exists())

    def test_invoked_by_path_from_another_checkout(self) -> None:
        self.run_from_caller(Path("prepare-docbuild.sh"))

    def test_invoked_through_symlink_from_another_checkout(self) -> None:
        self.run_from_caller(Path("prepare-docbuild-link.sh"))


if __name__ == "__main__":
    unittest.main()
