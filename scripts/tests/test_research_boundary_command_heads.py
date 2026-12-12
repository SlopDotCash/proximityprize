"""Regression tests: command heads after an import are not import tokens.

The import-continuation walk in check-research-boundary.py only accepts
lines whose every token is a Lean name, so a following declaration such as
``unsafe def foo : ArkLib.Research.Client := 1`` already ends the walk.
But commands whose argument list is itself bare names -- ``seal`` /
``unseal`` (declaration names) and ``include`` / ``omit`` (variable
names) -- produce all-name lines, and a research-qualified name there was
reported as a forbidden research import even though nothing is imported.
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


class CommandHeadsAfterImport(unittest.TestCase):
    def test_bare_name_commands_are_not_research_imports(self):
        for head in ('seal', 'unseal', 'include', 'omit'):
            with self.subTest(head=head):
                source = f'import ArkLib.Base\n{head} ArkLib.Research.Client\n'
                self.assertEqual(boundary.research_imports(source), [])

    def test_declaration_heads_still_end_the_walk(self):
        for line in ('unsafe def foo : ArkLib.Research.Client := 1',
                     'partial def foo := ArkLib.Research.Client',
                     'alias foo := ArkLib.Research.Client'):
            with self.subTest(line=line):
                source = f'import ArkLib.Base\n{line}\n'
                self.assertEqual(boundary.research_imports(source), [])

    def test_real_research_import_continuation_still_caught(self):
        source = 'import ArkLib.Base\n  ArkLib.Research.Client\n'
        self.assertEqual(boundary.research_imports(source),
                         [(2, 'ArkLib.Research.Client')])


if __name__ == '__main__':
    unittest.main()
