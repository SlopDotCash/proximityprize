"""ci-sorry-census.sh must lex Lean like the other source gates.

The shell census used to mask comments before string literals and toggled
string state on every unescaped quote, so a comment marker inside a string
(`"/-"`) or a quote inside a character literal (`'"'`) masked every live
`sorry`/`admit` after it and the census reported fewer holes than exist.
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
class CiSorryCensusLexer(unittest.TestCase):
    def run_census(self, files):
        with tempfile.TemporaryDirectory(prefix="ci-sorry-census-test-") as tmp:
            root = Path(tmp)
            (root / "scripts").mkdir()
            (root / "ArkLib").mkdir()
            for name in ("ci-sorry-census.sh", "lean_lexer.py"):
                shutil.copyfile(SCRIPTS / name, root / "scripts" / name)
            for name, source in files.items():
                (root / "ArkLib" / name).write_text(source, encoding="utf-8")
            subprocess.run([GIT, "init", "-q", "."], cwd=root, check=True)
            return subprocess.run(
                [BASH, "scripts/ci-sorry-census.sh"],
                cwd=root, capture_output=True, encoding="utf-8", errors="replace",
                env={**os.environ, "TMPDIR": tmp},
            )

    def test_comment_marker_in_string_does_not_hide_later_sorry(self):
        result = self.run_census({
            "Marker.lean": 'def marker : String := "/-"\n'
                           "theorem hidden : False := by sorry\n",
        })
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("ArkLib/Marker.lean:2:sorry", result.stdout)

    def test_quote_char_literal_does_not_hide_later_admit(self):
        result = self.run_census({
            "Quote.lean": "def quote : Char := '\"'\n"
                          "theorem hidden : False := by admit\n",
        })
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("ArkLib/Quote.lean:2:admit", result.stdout)

    def test_mentions_in_comments_strings_and_names_are_not_holes(self):
        result = self.run_census({
            "Clean.lean": "-- sorry in a line comment\n"
                          "/- admit in a block comment -/\n"
                          'def s : String := "sorry in a string"\n'
                          "def x := «sorry»\n"
                          "def y := sorry'\n"
                          "theorem ok : True := trivial\n",
        })
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("0 live holes", result.stdout)


if __name__ == "__main__":
    unittest.main()
