"""ci-sorry-census.sh --json must refuse a linked or source output.

The JSON report was written with a plain ``open(out, "w")``, so
``--json ArkLib/Clean.lean`` overwrote the scanned source with the
census JSON and still exited 0 on a clean tree, a symlink or hard
link wrote through to its target, and a FIFO blocked the write
forever. ``scripts/sorry_census.py`` already guards its ``--out``
exactly this way; the shell census now refuses the same outputs
before scanning.
"""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
BASH = shutil.which("bash")
GIT = shutil.which("git")
CLEAN = "theorem ok : True := trivial\n"


@unittest.skipIf(BASH is None or GIT is None, "bash and git are required")
class CiSorryCensusJsonOutputGuard(unittest.TestCase):
    def fixture(self, root: Path) -> None:
        (root / "scripts").mkdir(parents=True)
        (root / "ArkLib").mkdir()
        for name in ("ci-sorry-census.sh", "lean_lexer.py"):
            shutil.copyfile(SCRIPTS / name, root / "scripts" / name)
        (root / "ArkLib" / "Clean.lean").write_text(CLEAN, encoding="utf-8")
        subprocess.run([GIT, "init", "-q", "."], cwd=root, check=True)

    def run_census(self, root: Path, *args: str):
        return subprocess.run(
            [BASH, "scripts/ci-sorry-census.sh", *args], cwd=root,
            capture_output=True, encoding="utf-8", errors="replace",
            env={**os.environ, "TMPDIR": str(root)},
        )

    def test_lean_output_is_refused_and_source_kept(self):
        with tempfile.TemporaryDirectory(prefix="ci-sorry-guard-test-") as tmp:
            root = Path(tmp)
            self.fixture(root)
            result = self.run_census(root, "--json", "ArkLib/Clean.lean")
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn("unlinked report file", result.stderr)
            self.assertEqual(
                (root / "ArkLib" / "Clean.lean").read_text(encoding="utf-8"),
                CLEAN)

    def test_symlinked_output_is_refused_and_target_kept(self):
        with tempfile.TemporaryDirectory(prefix="ci-sorry-guard-test-") as tmp:
            root = Path(tmp)
            self.fixture(root)
            (root / "census.json").symlink_to(root / "ArkLib" / "Clean.lean")
            result = self.run_census(root, "--json", "census.json")
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn("unlinked report file", result.stderr)
            self.assertEqual(
                (root / "ArkLib" / "Clean.lean").read_text(encoding="utf-8"),
                CLEAN)

    def test_hard_linked_output_is_refused(self):
        with tempfile.TemporaryDirectory(prefix="ci-sorry-guard-test-") as tmp:
            root = Path(tmp)
            self.fixture(root)
            os.link(root / "ArkLib" / "Clean.lean", root / "census.json")
            result = self.run_census(root, "--json", "census.json")
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn("unlinked report file", result.stderr)
            self.assertEqual(
                (root / "ArkLib" / "Clean.lean").read_text(encoding="utf-8"),
                CLEAN)

    def test_directory_output_is_refused(self):
        with tempfile.TemporaryDirectory(prefix="ci-sorry-guard-test-") as tmp:
            root = Path(tmp)
            self.fixture(root)
            (root / "census.json").mkdir()
            result = self.run_census(root, "--json", "census.json")
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn("unlinked report file", result.stderr)

    def test_plain_json_output_still_written(self):
        with tempfile.TemporaryDirectory(prefix="ci-sorry-guard-test-") as tmp:
            root = Path(tmp)
            self.fixture(root)
            result = self.run_census(root, "--json", "census.json")
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(
                json.loads((root / "census.json").read_text(encoding="utf-8")),
                [])


if __name__ == "__main__":
    unittest.main()
