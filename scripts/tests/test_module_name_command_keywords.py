"""Command-keyword module components must be quoted by the import generators.

`update-library-surfaces.py`, `update-research-lib.py` and
`axiom_audit.py` share one keyword list for rendering a module name
from a path. It knew `where`/`theorem`/`def` but none of the command
heads the repository itself enumerates in `_NEXT_COMMAND`
(`deriving`, `attribute`, `export`, `coinductive`, ...), so a module
in `ArkLib/deriving.lean` generated `import ArkLib.deriving`, which
does not parse, instead of `import ArkLib.«deriving»`.
"""
import importlib.util
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import axiom_audit


def load(name, filename):
    spec = importlib.util.spec_from_file_location(
        name, Path(__file__).resolve().parents[1] / filename)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


surfaces = load("update_library_surfaces", "update-library-surfaces.py")
research = load("update_research_lib", "update-research-lib.py")

COMMAND_KEYWORDS = (
    "attribute", "export", "deriving", "syntax", "macro_rules", "scoped",
    "local", "notation", "notation3", "macro", "elab", "elab_rules",
    "infixl", "infixr", "infix", "prefix", "postfix", "initialize",
    "builtin_initialize", "unsafe", "partial", "nonrec", "alias",
    "declare_syntax_cat", "simproc", "seal", "unseal", "include", "omit",
    "add_decl_doc", "coinductive", "variables", "universes",
)


class CommandKeywordModuleNameTests(unittest.TestCase):
    def test_command_keyword_components_are_quoted_everywhere(self):
        for keyword in COMMAND_KEYWORDS:
            with self.subTest(keyword=keyword):
                path = f"ArkLib/{keyword}.lean"
                expected = f"ArkLib.«{keyword}»"
                self.assertEqual(surfaces.module_name(path), expected)
                self.assertEqual(research.module_name(path), expected)
                self.assertEqual(axiom_audit.module_of(path), expected)

    def test_plain_components_stay_unquoted(self):
        for module_name in (surfaces.module_name, research.module_name,
                            axiom_audit.module_of):
            self.assertEqual(module_name("ArkLib/Data/Foo.lean"),
                             "ArkLib.Data.Foo")


if __name__ == "__main__":
    unittest.main()
