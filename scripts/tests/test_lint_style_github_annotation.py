"""GitHub annotations from lint-style must escape path/message values.

Workflow commands are line-based: a tracked path containing a comma, colon,
percent, or newline (all legal in git, and repositoryHygiene scans every
tracked path) broke the `file=` property, and a newline let the remainder of
the path/message start a forged second workflow command. Property values
must escape %, CR, LF, ':' and ','; the data value %, CR and LF.
"""

import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "scripts" / "LintStyle.lean"
LEAN = os.environ.get("LEAN_TEST_EXECUTABLE") or shutil.which("lean")


def extracted_snippet() -> str:
    text = SOURCE.read_text()
    start = text.index("/-- Escape a workflow-command data value")
    end = text.index("private def modulePath")
    return text[start:end]


@unittest.skipUnless(LEAN, "lean executable is required")
class GithubAnnotationEscapeTest(unittest.TestCase):
    def test_annotation_is_one_escaped_line(self) -> None:
        snippet = (
            "structure Violation where\n"
            "  code : String\n"
            "  line : Nat\n"
            "  message : String\n"
            "open System\n"
            + extracted_snippet()
            + "def main : IO Unit := do\n"
            + '  IO.println (formatViolation true '
            + '"ArkLib/Tests/a,b%c:d\\n::warning::forged.lean" '
            + '{ code := "ERR_CASE", line := 1, '
            + 'message := "differs from `x%0Ay` only by case" })\n'
            + '  IO.println (formatViolation false "ArkLib/Foo.lean" '
            + '{ code := "ERR_LIN", line := 2, message := "too long" })\n'
        )
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "Snippet.lean"
            source.write_text(snippet)
            result = subprocess.run(
                [LEAN, "--run", str(source)],
                capture_output=True,
                text=True,
                check=False,
            )
        self.assertEqual(result.returncode, 0, result.stderr)
        lines = result.stdout.splitlines()
        self.assertEqual(
            lines,
            [
                "::error file=ArkLib/Tests/a%2Cb%25c%3Ad%0A%3A%3Awarning%3A%3Aforged.lean,"
                "line=1,title=ERR_CASE::ArkLib/Tests/a,b%25c:d%0A::warning::forged.lean"
                ":1 ERR_CASE: differs from `x%250Ay` only by case",
                "error: ArkLib/Foo.lean:2: ERR_LIN: too long",
            ],
        )


if __name__ == "__main__":
    unittest.main()
