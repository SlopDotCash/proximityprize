"""`section`/`end`/`namespace` lines with a trailing `--` comment must track.

Lean permits a line comment after `section Foo`, `end Foo` and `namespace
Foo`. The catalog regexes used to require end-of-line right after the name,
so such a line was silently ignored: the section was never pushed, and its
labelled `end` then popped through the enclosing namespace, misattributing
every later declaration in the file (14 of 23 declarations in
`ArkLib/Extensions/ProofSystem/Binius/BinaryBasefold/CoreInteractionPhase.lean`
lost their `Binius.BinaryBasefold.CoreInteraction` namespace).
"""

from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from extract_declarations import parse_file


class TrailingCommentScopeTests(unittest.TestCase):
    def parse(self, source):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Sample.lean"
            path.write_text(source, encoding="utf-8")
            return parse_file(path)

    def test_section_and_end_with_trailing_comment_keep_namespace(self):
        decls = self.parse(
            "namespace Foo.Bar\n"
            "\n"
            "section S1 -- first block\n"
            "theorem t1 : True := trivial\n"
            "end S1 -- closes S1\n"
            "\n"
            "section S2 -- second block\n"
            "theorem t2 : True := trivial\n"
            "end S2\n"
            "\n"
            "theorem t3 : True := trivial\n"
            "end Foo.Bar\n"
        )
        self.assertEqual(
            [(d["short_name"], d["namespace"]) for d in decls],
            [("t1", "Foo.Bar"), ("t2", "Foo.Bar"), ("t3", "Foo.Bar")],
        )

    def test_bare_end_with_trailing_comment_closes_section_not_namespace(self):
        decls = self.parse(
            "namespace A\n"
            "section S\n"
            "theorem u : True := trivial\n"
            "end -- closes S\n"
            "theorem v : True := trivial\n"
            "end A\n"
        )
        self.assertEqual(
            [(d["short_name"], d["namespace"]) for d in decls],
            [("u", "A"), ("v", "A")],
        )

    def test_namespace_with_trailing_comment_is_tracked(self):
        decls = self.parse(
            "namespace N -- the namespace\n"
            "theorem w : True := trivial\n"
            "end N\n"
        )
        self.assertEqual(
            [(d["short_name"], d["namespace"]) for d in decls],
            [("w", "N")],
        )


if __name__ == "__main__":
    unittest.main()
