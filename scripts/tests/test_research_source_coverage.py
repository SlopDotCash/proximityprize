"""Regression tests for proof-audit coverage across the research split."""
import importlib.util
import os
from pathlib import Path
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
import forbidden_tokens
import sorry_census
sys.path.insert(0, str(SCRIPTS / "kb"))
from extract_lean_citations import extract_citations

spec = importlib.util.spec_from_file_location('boundary', SCRIPTS / 'check-research-boundary.py')
boundary = importlib.util.module_from_spec(spec)
spec.loader.exec_module(boundary)


class ResearchCoverage(unittest.TestCase):
    def test_default_and_checkout_scans_include_production_and_research_only(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            sources = {
                'ArkLib/Data/Probe.lean',
                'ArkLib/Extensions/Data/Probe.lean',
                'ArkLib/Compatibility/Probe.lean',
                'ArkLib/Research/ProximityGap/Probe.lean',
            }
            test_source = root / 'ArkLib/Tests/Probe.lean'
            for name in sources | {'ArkLib/Tests/Probe.lean'}:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text('theorem unfinished : True := by sorry\n')
            previous = Path.cwd()
            try:
                os.chdir(root)
                for arguments in ([], ['.'], ['ArkLib']):
                    # The no-argument scan is anchored at --root (default: the
                    # real repo root), never the cwd, so the fixture root
                    # must be passed explicitly.
                    files, full, errors = forbidden_tokens.scan_plan(
                        arguments, root=root)
                    self.assertEqual({p.resolve() for p in files},
                                     {root / name for name in sources})
                    self.assertEqual(len(files), len(sources))
                    self.assertTrue(full)
                    self.assertEqual(errors, [])
                files, full, errors = forbidden_tokens.scan_plan([str(test_source)])
                self.assertEqual([p.resolve() for p in files], [test_source])
                self.assertFalse(full)
                self.assertEqual(errors, [])
                holes = [row for row in sorry_census.census(root) if row['kind'] == 'hole']
                self.assertEqual({row['file'] for row in holes}, sources)
                self.assertEqual(len(holes), len(sources))
            finally:
                os.chdir(previous)

    def test_citation_catalog_keeps_both_roots(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            roots = [root / name for name in ('ArkLib', 'Research', 'ProximityPrize')]
            for source in roots:
                source.mkdir()
                (source / 'Citation.lean').write_text('/- [Example] -/\n')
            payload = extract_citations(roots, ['Example'])
            self.assertEqual(payload['keys']['Example'],
                             ['ArkLib/Citation.lean', 'ProximityPrize/Citation.lean', 'Research/Citation.lean'])
            self.assertEqual(payload['lean_roots'], ['ArkLib', 'Research', 'ProximityPrize'])

    def test_citation_catalog_deterministic_posix_sort_order(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / 'ArkLib'
            source.mkdir()
            (source / 'Curves.lean').write_text('/- [Example] -/\n', encoding='utf-8')
            (source / 'Curves').mkdir()
            (source / 'Curves' / 'AgreementCount.lean').write_text('/- [Example] -/\n', encoding='utf-8')
            (source / '_B2.lean').write_text('/- [Example] -/\n', encoding='utf-8')
            (source / 'Basic.lean').write_text('/- [Example] -/\n', encoding='utf-8')
            payload = extract_citations([source], ['Example'])
            self.assertEqual(payload['keys']['Example'],
                             ['ArkLib/Basic.lean',
                              'ArkLib/Curves/AgreementCount.lean',
                              'ArkLib/Curves.lean',
                              'ArkLib/_B2.lean'])

    def test_boundary_rejects_each_live_research_import(self):
        self.assertEqual(boundary.research_imports(
            'import ArkLib.Basic ArkLib.Research.ProximityGap.All\n'
            'public import ArkLib.Research\npublic import Research.Other\n'),
            [(1, 'ArkLib.Research.ProximityGap.All'), (2, 'ArkLib.Research'),
             (3, 'Research.Other')])

    def test_boundary_rejects_a_module_name_on_the_next_line(self):
        # Lean's `"import "` symbol consumes the newline, so these are real imports.
        cases = {
            'bare import': ('import\n  ArkLib.Research.Secret\n',
                            [(2, 'ArkLib.Research.Secret')]),
            'import all': ('module\nimport all\n  ArkLib.Research.Secret\n',
                           [(3, 'ArkLib.Research.Secret')]),
            'all on its own line': ('module\nimport\nall\nArkLib.Research.Secret\n',
                                    [(4, 'ArkLib.Research.Secret')]),
            'modifiers then name': ('module\npublic meta import\n  ArkLib.Research.Secret\n',
                                    [(3, 'ArkLib.Research.Secret')]),
            'legacy root': ('import\n  «Research».Secret\n',
                            [(2, '«Research».Secret')]),
            # From PR #1162.
            'pr1162 blank line': ('import\n\n  ArkLib.Research.Secret\n',
                                  [(3, 'ArkLib.Research.Secret')]),
            'pr1162 comment line': ('import\n-- note\n  ArkLib.Research.Secret\n',
                                    [(3, 'ArkLib.Research.Secret')]),
            'pr1162 all then blank line': ('module\nimport all\n\nArkLib.Research.Secret\n',
                                           [(4, 'ArkLib.Research.Secret')]),
            'blank line between': ('import\n\n  ArkLib.Research.Secret\n',
                                   [(3, 'ArkLib.Research.Secret')]),
            'line comment between': ('import\n-- why the gap\n  ArkLib.Research.Secret\n',
                                     [(3, 'ArkLib.Research.Secret')]),
            'block comment between': ('import\n/- a note -/\n  ArkLib.Research.Secret\n',
                                      [(3, 'ArkLib.Research.Secret')]),
            'multi-line block comment between': (
                'import\n/- a note\nspanning lines -/\n  ArkLib.Research.Secret\n',
                [(4, 'ArkLib.Research.Secret')]),
            'blank lines then all': ('import\n\nall\nArkLib.Research.Secret\n',
                                     [(4, 'ArkLib.Research.Secret')]),
            # Blank lines and comment lines are trivia to Lean's parser, so
            # they cannot end the import either.
            'blank line before name': ('import\n\n  ArkLib.Research.Secret\n',
                                       [(3, 'ArkLib.Research.Secret')]),
            'line comment before name': ('import\n-- separating note\n'
                                         '  ArkLib.Research.Secret\n',
                                         [(3, 'ArkLib.Research.Secret')]),
            'block comment before name': ('import\n/- note -/\n'
                                          '  ArkLib.Research.Secret\n',
                                          [(3, 'ArkLib.Research.Secret')]),
            'blank lines around all': ('module\nimport\n\nall\n\n'
                                       'ArkLib.Research.Secret\n',
                                       [(6, 'ArkLib.Research.Secret')]),
        }
        for name, (source, expected) in cases.items():
            with self.subTest(name=name):
                self.assertEqual(boundary.research_imports(source), expected)

    def test_boundary_rejects_modules_after_a_named_module(self):
        # One import command takes a list of modules, and the symbol
        # consumes newlines, so a research module may sit on a later line
        # even when the `import` line already named a module.
        cases = {
            'second module on next line': (
                'import ArkLib.Basic\nArkLib.Research.Secret\n',
                [(2, 'ArkLib.Research.Secret')]),
            'public import then next line': (
                'public import ArkLib.Basic\n  ArkLib.Research.Secret\n',
                [(2, 'ArkLib.Research.Secret')]),
            'third module on third line': (
                'import ArkLib.Basic\nArkLib.Data.Foo\n'
                'ArkLib.Research.Secret\n',
                [(3, 'ArkLib.Research.Secret')]),
            'import all then next line': (
                'import all ArkLib.Basic\nArkLib.Research.Secret\n',
                [(2, 'ArkLib.Research.Secret')]),
            'blank line between list lines': (
                'import ArkLib.Basic\n\nArkLib.Research.Secret\n',
                [(3, 'ArkLib.Research.Secret')]),
            'bare import, two list lines': (
                'import\nArkLib.Basic\nArkLib.Research.Secret\n',
                [(3, 'ArkLib.Research.Secret')]),
            'meta import then next line': (
                'meta import ArkLib.Basic\nArkLib.Research.Secret\n',
                [(2, 'ArkLib.Research.Secret')]),
            'next command still ends the list': (
                'import ArkLib.Basic\ntheorem t : True := trivial\n', []),
            'def ends the list': (
                'import ArkLib.Basic\ndef x := 1\n', []),
            'non-research continuation is not a finding': (
                'import ArkLib.Basic\nArkLib.Data.Foo\n', []),
        }
        for name, (source, expected) in cases.items():
            with self.subTest(name=name):
                self.assertEqual(boundary.research_imports(source), expected)

    def test_boundary_follows_an_import_list_across_lines(self):
        # Lean's import list is whitespace-separated, so modules may sit on
        # lines after the `import` line itself, not just the first one.
        cases = {
            'same-line module then research on the next line': (
                'import ArkLib.Basic\n  ArkLib.Research.Secret\n',
                [(2, 'ArkLib.Research.Secret')]),
            'research on the second continuation line': (
                'import\n  ArkLib.Basic\n  ArkLib.Research.Secret\n',
                [(3, 'ArkLib.Research.Secret')]),
            'two research modules on two continuation lines': (
                'import\n  ArkLib.Research.A\n  ArkLib.Research.B\n',
                [(2, 'ArkLib.Research.A'), (3, 'ArkLib.Research.B')]),
            'stops at the next command': (
                'import ArkLib.Basic\n  ArkLib.Other\ntheorem t : True := trivial\n',
                []),
            'stops at a line that is not a module list': (
                'import ArkLib.Basic\n  ArkLib.Other\n  x := 1\n  ArkLib.Research.Secret\n',
                []),
        }
        for name, (source, expected) in cases.items():
            with self.subTest(name=name):
                self.assertEqual(boundary.research_imports(source), expected)

    def test_boundary_skips_blank_and_comment_only_lines_in_an_import_list(self):
        # Lean reads import idents whitespace-separated, so a blank line or
        # a `--` comment-only line (blanked by the lexer) between entries
        # does not end the list; the walk must still stop at the next
        # command after such a line.
        cases = {
            'comment-only line between entries': (
                'import\n  ArkLib.Research.A\n  -- note\n  ArkLib.Research.B\n',
                [(2, 'ArkLib.Research.A'), (4, 'ArkLib.Research.B')]),
            'blank line between entries': (
                'import ArkLib.Basic\n  ArkLib.Other\n\n  ArkLib.Research.Secret\n',
                [(4, 'ArkLib.Research.Secret')]),
            'blank line then the next command still stops the walk': (
                'import ArkLib.Basic\n\ntheorem t : True := trivial\n',
                []),
            'comment-only line then the next command still stops the walk': (
                'import ArkLib.Basic\n  -- note\ntheorem t : True := trivial\n',
                []),
        }
        for name, (source, expected) in cases.items():
            with self.subTest(name=name):
                self.assertEqual(boundary.research_imports(source), expected)

    def test_boundary_does_not_read_the_next_command_as_a_module(self):
        self.assertEqual(boundary.research_imports(
            'import ArkLib.Basic\ntheorem t : True := trivial\n'), [])
        self.assertEqual(boundary.research_imports(
            'import\ntheorem usesResearch : True := trivial\n'), [])
        self.assertEqual(boundary.research_imports(
            'import\n\ntheorem usesResearch : True := trivial\n'), [])
        self.assertEqual(boundary.research_imports(
            'import\n-- a note\ntheorem usesResearch : True := trivial\n'), [])
        self.assertEqual(boundary.research_imports(
            'import\n-- note\ntheorem usesResearch : True := trivial\n'), [])
        self.assertEqual(boundary.research_imports(
            'def s := "import\n  ArkLib.Research.Secret"\nimport ArkLib.Basic\n'), [])
        # Same stop list as the consolidation check: command starts whose
        # arguments may name a Research module must end the walk, not be
        # read as imported modules.
        for command in (
                'attribute [simp] ArkLib.Research.Foo',
                'export ArkLib.Research.Foo (bar)',
                'deriving instance Repr for ArkLib.Research.Foo',
                'syntax "foo" : term',
                'macro_rules | `(term|foo) => `(1)',
                '@[simp] ArkLib.Research.Foo',
                '@[simp]',
                'scoped notation "x" => ArkLib.Research.Foo',
                'local notation "x" => ArkLib.Research.Foo',
                'notation "x" => ArkLib.Research.Foo',
                'scoped instance : Inhabited Nat := ⟨0⟩',
                'macro "x" : term => `(ArkLib.Research.Foo)',
                'elab "x" : term => pure default',
                'infixl:65 " + " => ArkLib.Research.Foo',
                'initialize ArkLib.Research.Foo'):
            with self.subTest(command=command):
                self.assertEqual(boundary.research_imports(
                    'import\n' + command + '\n'), [])

    def test_boundary_rejects_meta_and_public_meta_imports(self):
        # Lean 4.30 module files accept `meta import` and `public meta import`;
        # both bring Research declarations into the importing module.
        self.assertEqual(boundary.research_imports(
            'module\nmeta import ArkLib.Research.A\npublic meta import ArkLib.Research.B\n'
            'import all ArkLib.Research.C\nmeta import ArkLib.Basic\n'
            'meta import Research.Legacy\n'),
            [(2, 'ArkLib.Research.A'), (3, 'ArkLib.Research.B'),
             (4, 'ArkLib.Research.C'), (6, 'Research.Legacy')])

    def test_boundary_rejects_escaped_nested_research_components(self):
        rejected = (
            'ArkLib.«Research».A',
            '«ArkLib».Research.A',
            '«ArkLib».«Research».«ProximityGap».A',
            '«ArkLib».«Research»',
        )
        text = ''.join(f'public meta import all {module}\n' for module in rejected)
        text += (
            'import «ArkLib.Research».A\n'
            'import ArkLib.«Research.A»\n'
            'import ArkLib.ResearchOther.A\n'
            'import Other.ArkLib.Research.A\n'
        )
        self.assertEqual(boundary.research_imports(text), list(enumerate(rejected, 1)))

    def test_production_boundary_excludes_research_and_test_sources(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            production = {
                'ArkLib.lean',
                'ArkLib/Data/Probe.lean',
                'ArkLib/Extensions/Probe.lean',
                'ArkLib/Compatibility/Probe.lean',
                'ArkLib/Downstream/Probe.lean',
            }
            excluded = {'ArkLib/Research/ProximityGap/Probe.lean',
                        'ArkLib/Tests/Probe.lean'}
            for name in production | excluded:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text('import ArkLib.Research.ProximityGap.All\n')
            paths = list(boundary.production_sources(root))
            self.assertEqual({path.relative_to(root).as_posix() for path in paths}, production)
            findings = [(path.relative_to(root).as_posix(), line, module)
                        for path in paths
                        for line, module in boundary.research_imports(path.read_text())]
            self.assertEqual(set(findings),
                             {(name, 1, 'ArkLib.Research.ProximityGap.All') for name in production})

    def test_boundary_rejects_production_symlinks_into_research(self):
        # A production module that is a symlink to a research file (or a
        # production directory symlinked into Research) brings research code
        # into production without any `import ...Research...` line for the
        # import scan to see; the directory form is not even enumerated by
        # production_sources, since rglob does not descend into it.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            secret = root / 'ArkLib/Research/Secret.lean'
            secret.parent.mkdir(parents=True)
            secret.write_text('theorem secret : True := trivial\n')
            data = root / 'ArkLib/Data'
            data.mkdir(parents=True)
            (data / 'Real.lean').write_text('theorem real : True := trivial\n')
            try:
                (data / 'Alias.lean').symlink_to(secret)
                (root / 'ArkLib/AliasDir').symlink_to(
                    secret.parent, target_is_directory=True)
                (data / 'Copy.lean').symlink_to(data / 'Real.lean')
            except (OSError, NotImplementedError):
                self.skipTest('symlinks are not available')
            aliases = boundary.research_aliases(root)
            self.assertEqual(
                {alias.split(':', 1)[0] for alias in aliases},
                {'ArkLib/Data/Alias.lean', 'ArkLib/AliasDir'})

    def test_boundary_alias_report_survives_research_root_outside_repo(self):
        # ArkLib/Research may itself be a symlink to a tree outside the repo.
        # The research root is not a production alias, and reporting a real
        # production alias into it must not crash formatting a repo-relative
        # path for a target that has none.
        with tempfile.TemporaryDirectory() as directory, \
                tempfile.TemporaryDirectory() as outside:
                    root = Path(directory)
                    secret = Path(outside) / 'Secret.lean'
                    secret.write_text('theorem secret : True := trivial\n')
                    data = root / 'ArkLib/Data'
                    data.mkdir(parents=True)
                    try:
                        (root / 'ArkLib/Research').symlink_to(
                            outside, target_is_directory=True)
                        (data / 'Alias.lean').symlink_to(secret)
                    except (OSError, NotImplementedError):
                        self.skipTest('symlinks are not available')
                    aliases = boundary.research_aliases(root)
                    self.assertEqual(
                        {alias.split(':', 1)[0] for alias in aliases},
                        {'ArkLib/Data/Alias.lean'})
        
    def test_boundary_rejects_escaped_research_root(self):
        # Lean 4.30 resolves `«Research».A` to the module `Research.A`; a single
        # escaped component `«Research.A»` names a different module.
        self.assertEqual(boundary.research_imports(
            'import «Research».A\nimport «Research».«B»\n'
            'import ArkLib.Basic «Research»\nimport «Research.C»\n'
            'import «ResearchD».E\nimport all «Research».C\n'
            'meta import «Research».D\nimport Foo.«Research».Bar\n'),
            [(1, '«Research».A'), (2, '«Research».«B»'), (3, '«Research»'),
             (6, '«Research».C'), (7, '«Research».D')])

    def test_boundary_ignores_nested_comments(self):
        self.assertEqual(boundary.research_imports(
            '/- outer\n/- nested -/\nimport ArkLib.Research.Hidden\n-/\n'
            '-- import Research.Hidden\nimport ArkLib.Basic\n'), [])

    def test_boundary_handles_unicode_content(self):
        content = (
            '/- Mathematical notation: ∀ ε > 0, ∃ δ > 0, λ x, x ∈ ℝ ∧ x ∉ ℤ -/\n'
            '-- Note: α → β ↔ γ\n'
            'import ArkLib.Basic\n'
            'public import ArkLib.Research.UnicodeModule\n'
        )
        self.assertEqual(
            boundary.research_imports(content),
            [(4, 'ArkLib.Research.UnicodeModule')]
        )


if __name__ == '__main__':
    unittest.main()
