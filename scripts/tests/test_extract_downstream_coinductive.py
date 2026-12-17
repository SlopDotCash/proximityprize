"""`coinductive` and `add_decl_doc` are commands the extractor must know.

`coinductive Foo where ...` declares a name like `inductive` does (the
KB catalog already treats it that way), and `add_decl_doc Foo "..."` is
a standalone command. Neither head was in `START_RE`, `DECL_KINDS` or
`SEMANTIC_KINDS`, so strict parsing raised "unrecognized column-zero
command" on valid Lean, while the non-strict public-declaration audit
swallowed both lines into the previous command's span and never
recorded the coinductive declaration's name.
"""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import extract_downstream_extensions as ex

SOURCE = (
    "namespace Foo\n"
    "coinductive Stream where\n"
    "  head : Nat\n"
    'add_decl_doc Stream "docs"\n'
    "theorem t : True := trivial\n"
    "end Foo\n"
)


class CoinductiveTests(unittest.TestCase):
    def test_coinductive_and_add_decl_doc_are_commands(self):
        commands = ex.parse_commands(SOURCE)
        self.assertEqual(
            [c.kind for c in commands],
            ["namespace", "coinductive", "add_decl_doc", "theorem", "end"],
        )
        self.assertEqual(commands[1].full_name, "Foo.Stream")
        self.assertIn("Foo.Stream", ex.declaration_names(SOURCE))
        self.assertIn("add_decl_doc", ex.SEMANTIC_KINDS)

    def test_coinductive_span_keeps_its_fields(self):
        commands = ex.parse_commands(SOURCE)
        span = SOURCE[commands[1].start:commands[1].end]
        self.assertIn("head : Nat", span)
        self.assertNotIn("add_decl_doc", span)


if __name__ == "__main__":
    unittest.main()
