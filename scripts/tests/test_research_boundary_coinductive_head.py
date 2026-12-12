"""Regression: coinductive / add_decl_doc heads after an import are not imports.

The import-continuation walk in check-research-boundary.py only accepts
lines whose every token is a Lean name, so a following command whose
argument list is itself bare names is swallowed as more import modules
unless its head is listed in _NEXT_COMMAND. `coinductive` (a declaration
keyword, as scripts/forbidden_tokens.py already lists) and `add_decl_doc`
were missing: `coinductive ArkLib.Research.Client where` and
`add_decl_doc ArkLib.Research.Client "..."` (the doc string is blanked
by the lexer) were reported as forbidden research imports even though
nothing is imported.
"""
import importlib.util
from pathlib import Path
import sys
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
spec = importlib.util.spec_from_file_location(
    'boundary', SCRIPTS / 'check-research-boundary.py')
boundary = importlib.util.module_from_spec(spec)
spec.loader.exec_module(boundary)


class CoinductiveHeadAfterImport(unittest.TestCase):
    def test_coinductive_head_is_not_a_research_import(self):
        source = ('import ArkLib.Base\n'
                  'coinductive ArkLib.Research.Client where\n')
        self.assertEqual(boundary.research_imports(source), [])

    def test_add_decl_doc_head_is_not_a_research_import(self):
        source = ('import ArkLib.Base\n'
                  'add_decl_doc ArkLib.Research.Client "docs"\n')
        self.assertEqual(boundary.research_imports(source), [])

    def test_real_research_import_continuation_still_caught(self):
        source = 'import ArkLib.Base\n  ArkLib.Research.Client\n'
        self.assertEqual(boundary.research_imports(source),
                         [(2, 'ArkLib.Research.Client')])


if __name__ == '__main__':
    unittest.main()
