"""A site rebuild must not keep pages from the previous build.

`scripts/build-web.sh` copies the authored library and the generated docs
over `build/site` without clearing it first, so a deleted or renamed page
survives every rebuild, gets the global nav injected, and is deployed with
the fresh site.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]


class BuildWeb(unittest.TestCase):
    def run_build(self, root: Path, with_injector: bool = True) -> subprocess.CompletedProcess:
        scripts = root / "scripts"
        scripts.mkdir(parents=True, exist_ok=True)
        shutil.copy2(SCRIPTS / "build-web.sh", scripts / "build-web.sh")
        shutil.copy2(SCRIPTS / "prepare-docbuild.sh", scripts / "prepare-docbuild.sh")
        subprocess.run(["git", "init", "-q"], cwd=root, check=True)
        bibliography = root / "website/blueprint/src/references.bib"
        bibliography.parent.mkdir(parents=True, exist_ok=True)
        bibliography.write_text("fixture", encoding="utf-8")
        if with_injector:
            (scripts / "inject_nav.py").write_text("# stub injector\n")
        lake = scripts / "lake-locked.sh"
        lake.write_text(
            "#!/usr/bin/env bash\n"
            'if [[ "$1" == -d ]]; then cd "$2" || exit 1; shift 2; fi\n'
            'if [[ "$1" == update ]]; then grep -q fixture docs/references.bib || exit 1; fi\n'
            'if [[ "$2" == checkdecls ]]; then test -f "$3" || exit 1; fi\n'
            "for arg in \"$@\"; do\n"
            "  case \"$arg\" in *:docs)\n"
            "    mkdir -p .lake/build/doc\n"
            "    printf '<html>docs</html>\\n' > .lake/build/doc/index.html ;;\n"
            "  esac\n"
            "done\n")
        lake.chmod(0o755)
        binary = root / "bin"
        binary.mkdir(exist_ok=True)
        uv = binary / "uv"
        uv.write_text('#!/usr/bin/env bash\ntouch website/blueprint/lean_decls\n')
        uv.chmod(0o755)
        library = root / "website" / "library"
        library.mkdir(parents=True, exist_ok=True)
        (library / "index.html").write_text("<html>fresh</html>\n", encoding="utf-8")
        env = dict(os.environ, PATH=str(binary) + os.pathsep + os.environ["PATH"])
        return subprocess.run(["bash", "scripts/build-web.sh"], cwd=root, env=env,
                              capture_output=True, text=True)

    def test_stale_pages_do_not_survive_a_rebuild(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            stale = [root / "build/site/stale.html",
                     root / "build/site/docs/stale-doc.html",
                     root / "build/site/blueprint/stale-blueprint.html"]
            for path in stale:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("<html>stale</html>\n", encoding="utf-8")
            result = self.run_build(root)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            for path in stale:
                self.assertFalse(path.exists(), f"stale page survived: {path}")
            self.assertTrue((root / "build/site/index.html").is_file())
            self.assertTrue((root / "build/site/docs/index.html").is_file())

    def test_missing_nav_injector_fails_the_build(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            result = self.run_build(root, with_injector=False)
            self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn("inject_nav.py not found", result.stderr)

    def test_symlinked_site_output_is_refused_before_copying(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            outside = root / "outside"
            outside.mkdir()
            (outside / "sentinel.txt").write_text("keep\n", encoding="utf-8")
            (root / "build").mkdir()
            (root / "build/site").symlink_to(outside, target_is_directory=True)
            result = self.run_build(root)
            self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual((outside / "sentinel.txt").read_text(encoding="utf-8"),
                             "keep\n")
            self.assertFalse((outside / "index.html").exists())


if __name__ == "__main__":
    unittest.main()
