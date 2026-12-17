"""A symlinked directory under ArkLib must not hide sources from the censuses.

`Path.rglob` does not descend into a symlinked directory, so
`ArkLib/Linked -> Tests` made `ArkLib/Linked/Bad.lean` a library module
whose `sorry` the CI gate never saw and whose residual the production
census never counted, while the same file under its real `Tests/` path
stays excluded. A link cycle back to `ArkLib` itself must terminate.
"""
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import residual_census
import sorry_census

SCRIPTS = Path(__file__).resolve().parents[1]
BASH = shutil.which("bash")
GIT = shutil.which("git")


class CensusSymlinkedDirectories(unittest.TestCase):
    def make_root(self, directory: str) -> Path:
        root = Path(directory)
        tests = root / "ArkLib" / "Tests"
        tests.mkdir(parents=True)
        (root / "ArkLib" / "Clean.lean").write_text(
            "theorem clean : True := trivial\n", encoding="utf-8")
        (tests / "Bad.lean").write_text(
            "theorem bad : False := by sorry\n"
            "def BadResidual : Prop := True\n",
            encoding="utf-8")
        (root / "ArkLib" / "Linked").symlink_to(tests, target_is_directory=True)
        (root / "ArkLib" / "Loop").symlink_to(
            root / "ArkLib", target_is_directory=True)
        return root

    def test_sorry_census_scans_behind_a_symlinked_directory(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            rows = sorry_census.census(self.make_root(directory))
        self.assertEqual(
            [(row["file"], row["token"], row["kind"]) for row in rows],
            [("ArkLib/Linked/Bad.lean", "sorry", "hole")])

    def test_residual_census_scans_behind_a_symlinked_directory(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            decls, residuals, _ = residual_census.collect(
                self.make_root(directory))
        self.assertIn("BadResidual", [decl["name"] for decl in decls])
        self.assertEqual([row["name"] for row in residuals], ["BadResidual"])

    @unittest.skipIf(BASH is None or GIT is None, "bash and git are required")
    def test_ci_sorry_census_scans_behind_a_symlinked_directory(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts").mkdir()
            (root / "ArkLib").mkdir()
            (root / "outside").mkdir()
            for name in ("ci-sorry-census.sh", "lean_lexer.py"):
                shutil.copyfile(SCRIPTS / name, root / "scripts" / name)
            (root / "ArkLib" / "Clean.lean").write_text(
                "theorem clean : True := trivial\n", encoding="utf-8")
            (root / "outside" / "Bad.lean").write_text(
                "theorem bad : False := by sorry\n", encoding="utf-8")
            (root / "ArkLib" / "Linked").symlink_to(
                root / "outside", target_is_directory=True)
            subprocess.run([GIT, "init", "-q", "."], cwd=root, check=True)
            result = subprocess.run(
                [BASH, "scripts/ci-sorry-census.sh"],
                cwd=root, capture_output=True, text=True,
                env={**os.environ, "TMPDIR": directory})
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("ArkLib/Linked/Bad.lean:1:sorry", result.stdout)


if __name__ == "__main__":
    unittest.main()
