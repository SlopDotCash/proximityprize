"""The interaction workflow must quote every Lean keyword module component.

Its inline path-to-module transform carried only the command keywords, so
a file such as ``ArkLib/Interactive/where.lean`` (or ``match.lean``,
``syntax.lean``, ``unsafe.lean``) became the unquoted module name
``ArkLib.Interactive.where``, which ``lake build`` cannot parse as a
module name even though the file exists. The import generators
(``scripts/update-library-surfaces.py``) already quote the full keyword
set; the workflow must quote the same components.
"""

from pathlib import Path
import subprocess
import textwrap
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
WORKFLOW = ROOT / ".github" / "workflows" / "interaction.yml"


def extract_transform() -> str:
    """The inline ``python3 -c`` path-to-module program from the workflow."""
    text = WORKFLOW.read_text(encoding="utf-8")
    start = text.index("python3 -c '") + len("python3 -c '")
    end = text.index("' > \"$modules_file\"", start)
    # Undo the shell single-quote escape used for the prime in the
    # plain-identifier regex ('"'"' is a quoted single quote).
    return textwrap.dedent(text[start:end]).replace("'\"'\"'", "'")


def transform(paths: list[str]) -> list[str]:
    result = subprocess.run(
        [sys.executable, "-c", extract_transform()],
        input=b"\0".join(path.encode() for path in paths) + b"\0",
        capture_output=True,
    )
    assert result.returncode == 0, result.stderr.decode()
    return result.stdout.decode().splitlines()


class InteractionWorkflowKeywordTest(unittest.TestCase):
    def test_keyword_components_are_quoted(self):
        names = [
            "where", "match", "fun", "by", "let", "do", "if", "then",
            "else", "syntax", "unsafe", "deriving", "attribute", "macro",
            "scoped", "local", "alias", "partial", "sorry", "have",
            "show", "with", "for", "return", "extends", "variables",
            "universes",
        ]
        paths = [f"ArkLib/Interactive/{name}.lean" for name in names]
        # The transform sorts the paths it is given.
        self.assertEqual(
            transform(paths),
            [f"ArkLib.Interactive.«{name}»" for name in sorted(names)],
        )

    def test_plain_and_command_keyword_components_unchanged(self):
        self.assertEqual(
            transform([
                "ArkLib/Interactive/Foo.lean",
                "ArkLib/Interactive/def.lean",
                "ArkLib/ProofSystem/Sumcheck/where.lean",
            ]),
            [
                "ArkLib.Interactive.Foo",
                "ArkLib.Interactive.«def»",
                "ArkLib.ProofSystem.Sumcheck.«where»",
            ],
        )


if __name__ == "__main__":
    unittest.main()
