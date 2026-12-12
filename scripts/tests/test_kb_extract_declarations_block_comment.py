"""Declarations inside plain block comments are not catalogued."""

import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations


class BlockCommentDeclarationTests(unittest.TestCase):
    def test_block_comment_declarations_are_skipped(self):
        source = (
            "/-\n"
            "theorem fake : True := trivial\n"
            "/- nested -/\n"
            "theorem alsoFake : True := trivial\n"
            "-/\n"
            "theorem real : True := trivial\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Demo.lean"
            path.write_text(source, encoding="utf-8")
            decls = extract_declarations.parse_file(path)
        self.assertEqual([d["name"] for d in decls], ["real"])


if __name__ == "__main__":
    unittest.main()
