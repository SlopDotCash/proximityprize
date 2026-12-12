"""ci-sorry-census.sh --json must survive real-world paths.

Three defects in the JSON path, all reproduced against the old script:

- the output path was interpolated into the Python source
  (``open('$JSON_OUT', 'w')``), so ``--json "it's.json"`` was a
  SyntaxError and no census was written;
- each ``file:line:token`` hole was split from the left, so a tracked
  file whose name contains a colon (``ArkLib/Has:Colon.lean``) made
  ``int()`` parse ``Colon.lean`` as the line number and crashed;
- a trailing ``--json`` with no value silently wrote nothing and still
  exited 0 on a clean tree.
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


@unittest.skipIf(BASH is None or GIT is None, "bash and git are required")
class CiSorryCensusJson(unittest.TestCase):
    def run_census(self, files, args):
        with tempfile.TemporaryDirectory(prefix="ci-sorry-json-test-") as tmp:
            root = Path(tmp)
            (root / "scripts").mkdir()
            (root / "ArkLib").mkdir()
            for name in ("ci-sorry-census.sh", "lean_lexer.py"):
                shutil.copyfile(SCRIPTS / name, root / "scripts" / name)
            for name, source in files.items():
                (root / "ArkLib" / name).write_text(source, encoding="utf-8")
            subprocess.run([GIT, "init", "-q", "."], cwd=root, check=True)
            result = subprocess.run(
                [BASH, "scripts/ci-sorry-census.sh", *args],
                cwd=root, capture_output=True, encoding="utf-8",
                errors="replace", env={**os.environ, "TMPDIR": tmp},
            )
            outputs = {
                path.name: path.read_text(encoding="utf-8")
                for path in root.iterdir() if path.suffix == ".json"
            }
            return result, outputs

    def test_colon_in_filename_is_recorded_in_json(self):
        result, outputs = self.run_census(
            {"Has:Colon.lean": "theorem hidden : False := by sorry\n"},
            ["--json", "out.json"],
        )
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertEqual(json.loads(outputs["out.json"]), [{
            "file": "ArkLib/Has:Colon.lean", "line": 1, "token": "sorry",
        }])

    def test_quote_in_output_path_is_written(self):
        result, outputs = self.run_census(
            {"Clean.lean": "theorem ok : True := trivial\n"},
            ["--json", "it's.json"],
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(json.loads(outputs["it's.json"]), [])

    def test_json_without_a_value_fails_instead_of_writing_nothing(self):
        result, outputs = self.run_census(
            {"Clean.lean": "theorem ok : True := trivial\n"},
            ["--json"],
        )
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("--json requires an output path", result.stderr)
        self.assertEqual(outputs, {})


@unittest.skipUnless(shutil.which("bash") and shutil.which("git"),
                     "bash and git are required")
class CiSorryCensusJsonTests(unittest.TestCase):
    def run_census(self, root: Path, *args: str):
        return subprocess.run(
            ["bash", "scripts/ci-sorry-census.sh", *args], cwd=root,
            capture_output=True, text=True,
            env={**os.environ, "TMPDIR": str(root)})

    def fixture(self, root: Path, files: dict) -> None:
        (root / "scripts").mkdir(parents=True)
        (root / "ArkLib").mkdir()
        for name in ("ci-sorry-census.sh", "lean_lexer.py"):
            shutil.copyfile(SCRIPTS / name, root / "scripts" / name)
        for name, source in files.items():
            (root / "ArkLib" / name).write_text(source, encoding="utf-8")
        subprocess.run(["git", "init", "-q", "."], cwd=root, check=True)

    def test_missing_json_value_is_an_error(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.fixture(root, {"Clean.lean": "theorem ok : True := trivial\n"})
            result = self.run_census(root, "--json")
            self.assertNotEqual(result.returncode, 0, result.stdout)

    def test_quote_in_json_path_is_not_executed(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.fixture(root, {"Clean.lean": "theorem ok : True := trivial\n"})
            payload = "x'; open('pwned','w').write('x'); y='"
            result = self.run_census(root, "--json", payload)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertFalse((root / "pwned").exists())
            self.assertEqual(json.loads((root / payload).read_text()), [])

    def test_colon_in_filename_survives_json(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.fixture(root, {"a:b.lean": "theorem bad : False := by sorry\n"})
            result = self.run_census(root, "--json", "census.json")
            self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
            entries = json.loads((root / "census.json").read_text())
            self.assertEqual(entries, [{"file": "ArkLib/a:b.lean",
                                        "line": 1, "token": "sorry"}])


if __name__ == "__main__":
    unittest.main()
