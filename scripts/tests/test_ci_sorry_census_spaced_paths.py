"""ci-sorry-census.sh must scan tracked paths containing spaces.

The census loop used to iterate over ``$(find ArkLib -name '*.lean')``, so a
path such as ``ArkLib/Has Space.lean`` reached the scanner as two fragments
that do not exist.  The scanner's failure was swallowed by the process
substitution, the file was never scanned, and the gate reported 0 holes.
A scanner failure for any other reason (for example a directory named
``*.lean``) was swallowed the same way; the gate must fail closed instead.
Enumeration itself must fail closed too: feeding the loop from a process
substitution never checks ``find``'s exit status, so a ``find`` that fails
partway (for example an unreadable ``ArkLib`` subdirectory) would scan a
partial list and could still report 0 holes.
"""
import json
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
    def run_census(
        self, files, directories=(), unreadable_directories=(), stub_find=False,
        extra_args=(),
    ):
        with tempfile.TemporaryDirectory(prefix="ci-sorry-census-test-") as tmp:
            root = Path(tmp)
            (root / "scripts").mkdir()
            (root / "ArkLib").mkdir()
            # The scanner imports the shared Lean lexer from scripts/.
            for name in ("ci-sorry-census.sh", "lean_lexer.py"):
                shutil.copyfile(SCRIPTS / name, root / "scripts" / name)
            for name, source in files.items():
                path = root / "ArkLib" / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(source, encoding="utf-8")
            for name in directories:
                (root / "ArkLib" / name).mkdir()
            env = {**os.environ, "TMPDIR": tmp}
            if stub_find:
                # A find that emits a partial (clean) list, then fails the
                # way GNU find does on an unreadable subdirectory: an error
                # on stderr and a non-zero exit.  Unlike chmod 000 this
                # also fails when the tests run as root.
                stub_bin = root / "stub-bin"
                stub_bin.mkdir()
                stub = stub_bin / "find"
                stub.write_text(
                    "#!/bin/sh\n"
                    "printf 'ArkLib/Clean.lean\\000'\n"
                    "echo \"find: 'ArkLib/Blocked': Permission denied\" >&2\n"
                    "exit 1\n",
                    encoding="utf-8",
                )
                stub.chmod(0o755)
                env["PATH"] = str(stub_bin) + os.pathsep + env.get("PATH", "")
            subprocess.run([GIT, "init", "-q", "."], cwd=root, check=True)
            for name in unreadable_directories:
                (root / "ArkLib" / name).chmod(0o000)
            try:
                result = subprocess.run(
                    [BASH, "scripts/ci-sorry-census.sh", *extra_args],
                    cwd=root,
                    capture_output=True,
                    encoding="utf-8",
                    errors="replace",
                    env=env,
                )
                census = root / "census.json"
                result.census = (
                    json.loads(census.read_text(encoding="utf-8"))
                    if census.exists() else None
                )
                return result
            finally:
                # Restore permissions so TemporaryDirectory can clean up.
                for name in unreadable_directories:
                    (root / "ArkLib" / name).chmod(0o755)

    def test_spaced_path_with_sorry_is_reported(self):
        result = self.run_census({
            "Has Space.lean": "theorem hidden : False := by sorry\n",
            "Clean.lean": "theorem ok : True := trivial\n",
        })
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("ArkLib/Has Space.lean:1:sorry", result.stdout)

    def test_newline_path_is_one_hole_with_intact_json(self):
        # The scan protocol was line-based, so a filename containing a
        # newline split one hole into two fragments: the count doubled
        # and the --json entry named a truncated, nonexistent file.
        result = self.run_census(
            {"Has\nNewline.lean": "theorem hidden : False := by sorry\n"},
            extra_args=("--json", "census.json"),
        )
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("1 live sorry/admit hole(s) found", result.stdout)
        self.assertIn("ArkLib/Has\nNewline.lean:1:sorry", result.stdout)
        self.assertEqual(result.census, [{
            "file": "ArkLib/Has\nNewline.lean", "line": 1, "token": "sorry",
        }])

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

    def test_failed_enumeration_fails_closed(self):
        # find emits only the clean file, then fails: the partial list must
        # not be certified as a clean census.
        result = self.run_census(
            {"Clean.lean": "theorem ok : True := trivial\n"},
            stub_find=True,
        )
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("failed to enumerate", result.stderr)
        self.assertNotIn("0 live holes", result.stdout)

    @unittest.skipIf(
        not hasattr(os, "geteuid") or os.geteuid() == 0,
        "root can read chmod 000 directories; the stub-find test covers root",
    )
    def test_unreadable_subdirectory_fails_closed(self):
        result = self.run_census(
            {
                "Clean.lean": "theorem ok : True := trivial\n",
                "Blocked/Hidden.lean": "theorem hidden : False := by sorry\n",
            },
            unreadable_directories=("Blocked",),
        )
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("failed to enumerate", result.stderr)
        self.assertNotIn("0 live holes", result.stdout)


if __name__ == "__main__":
    unittest.main()
