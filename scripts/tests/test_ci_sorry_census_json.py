#!/usr/bin/env python3
"""ci-sorry-census --json must treat its value as a path, never as code.

The output path was interpolated into the `python3 -c` source
(``open('$JSON_OUT', 'w')``), so a quote in the path broke out into
arbitrary Python. A missing value silently wrote no census and still
passed, and a colon in a filename crashed the entry parser
(`split(':', 2)` on `ArkLib/a:b.lean:3:sorry`).
"""
import json
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]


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
