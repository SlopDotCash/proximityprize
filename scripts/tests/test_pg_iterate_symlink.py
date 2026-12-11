"""pg-iterate.sh invoked via a symlink must find its own gate scripts.

The wrapper locates forbidden_tokens.py and check-iteration-output.py
relative to its own directory. Resolving that directory from the symlink
path instead of the real script makes the gates "missing", which the
wrapper then misreports as CI gate 1 rejecting the checked file.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


class PgIterateSymlink(unittest.TestCase):
    def run_via_symlink(self, relative):
        with tempfile.TemporaryDirectory(prefix="pg-iterate-test-") as directory:
            root = Path(directory).resolve()
            scripts = root / "repo" / "scripts"
            scripts.mkdir(parents=True)
            shutil.copy2(Path(__file__).resolve().parents[1] / "pg-iterate.sh",
                         scripts / "pg-iterate.sh")
            # Gate stubs beside the real script: accept everything.
            (scripts / "forbidden_tokens.py").write_text("import sys\nsys.exit(0)\n")
            (scripts / "check-iteration-output.py").write_text(
                "import sys\nsys.stdin.read()\n")
            bindir = root / "bin"
            bindir.mkdir()
            fake_lake = bindir / "lake"
            fake_lake.write_text("#!/bin/sh\necho checked\n")
            fake_lake.chmod(0o755)
            link = bindir / "pg-iterate.sh"
            if relative:
                link.symlink_to(Path("..") / "repo" / "scripts" / "pg-iterate.sh")
            else:
                link.symlink_to(scripts / "pg-iterate.sh")
            source = root / "Frontier.lean"
            source.write_text("theorem t : 1 = 1 := rfl\n", encoding="utf-8")
            elsewhere = root / "elsewhere"
            elsewhere.mkdir()
            env = dict(os.environ,
                       PATH=str(bindir) + os.pathsep + os.environ["PATH"])
            return subprocess.run(
                ["bash", str(link), str(source)], cwd=elsewhere, env=env,
                text=True, capture_output=True, check=False,
            )

    def test_absolute_symlink_finds_gate_scripts(self):
        result = self.run_via_symlink(relative=False)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("✅ OK", result.stdout)

    def test_relative_symlink_finds_gate_scripts(self):
        result = self.run_via_symlink(relative=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("✅ OK", result.stdout)


if __name__ == "__main__":
    unittest.main()
