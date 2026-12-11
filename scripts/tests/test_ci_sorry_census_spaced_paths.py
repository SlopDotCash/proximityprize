"""ci-sorry-census.sh must scan tracked paths containing spaces.

The census loop used to iterate over ``$(find ArkLib -name '*.lean')``, so a
path such as ``ArkLib/Has Space.lean`` reached the scanner as two fragments
that do not exist.  The scanner's failure was swallowed by the process
substitution, the file was never scanned, and the gate reported 0 holes.
A scanner failure for any other reason (for example a directory named
``*.lean``) was swallowed the same way; the gate must fail closed instead.
"""
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
BASH = shutil.which("bash")
GIT = shutil.which("git")


@unittest.skipIf(BASH is None or GIT is None, "bash and git are required")
class CiSorryCensusSpacedPaths(unittest.TestCase):
    def run_census(self, files, directories=()):
        with tempfile.TemporaryDirectory(prefix="ci-sorry-census-test-") as tmp:
            root = Path(tmp)
            (root / "scripts").mkdir()
            (root / "ArkLib").mkdir()
            shutil.copyfile(
                SCRIPTS / "ci-sorry-census.sh", root / "scripts" / "ci-sorry-census.sh"
            )
            for name, source in files.items():
                (root / "ArkLib" / name).write_text(source, encoding="utf-8")
            for name in directories:
                (root / "ArkLib" / name).mkdir()
            subprocess.run([GIT, "init", "-q", "."], cwd=root, check=True)
            return subprocess.run(
                [BASH, "scripts/ci-sorry-census.sh"],
                cwd=root,
                capture_output=True,
                encoding="utf-8",
                errors="replace",
                env={**os.environ, "TMPDIR": tmp},
            )

    def test_spaced_path_with_sorry_is_reported(self):
        result = self.run_census({
            "Has Space.lean": "theorem hidden : False := by sorry\n",
            "Clean.lean": "theorem ok : True := trivial\n",
        })
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("ArkLib/Has Space.lean:1:sorry", result.stdout)

    def test_spaced_path_without_holes_passes(self):
        result = self.run_census({
            "Has Space.lean": "theorem ok : True := trivial\n",
        })
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("0 live holes", result.stdout)

    def test_unscannable_entry_fails_closed(self):
        result = self.run_census(
            {"Clean.lean": "theorem ok : True := trivial\n"},
            directories=("Not A File.lean",),
        )
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("failed to scan", result.stderr)


if __name__ == "__main__":
    unittest.main()
