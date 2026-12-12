"""The research umbrella must not silently skip untracked Lean modules."""
import contextlib
import importlib.util
import io
import subprocess
from pathlib import Path
import tempfile
import unittest


spec = importlib.util.spec_from_file_location(
    'update_research_lib',
    Path(__file__).resolve().parents[1] / 'update-research-lib.py')
updater = importlib.util.module_from_spec(spec)
spec.loader.exec_module(updater)


def git(root: Path, *args: str) -> None:
    subprocess.run(['git', '-C', str(root), *args], check=True, capture_output=True)


class ResearchUmbrellaUntracked(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='research-umbrella-')
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        git(self.root, 'init', '-q')
        git(self.root, 'config', 'user.email', 'test@example.invalid')
        git(self.root, 'config', 'user.name', 'Test')
        frontier = self.root / 'ArkLib/Research/ProximityGap/Frontier'
        frontier.mkdir(parents=True)
        (frontier / 'Tracked.lean').write_text('theorem tracked : True := trivial\n')
        excluded = frontier / '_FSMA_SecondMomentPairPartition.lean'
        excluded.write_text('theorem excluded : True := trivial\n')
        git(self.root, 'add', '--', 'ArkLib/Research/ProximityGap/Frontier/Tracked.lean',
            'ArkLib/Research/ProximityGap/Frontier/_FSMA_SecondMomentPairPartition.lean')
        git(self.root, 'commit', '-qm', 'tracked')

    def test_tracked_modules_are_imported_and_exclusions_stay_out(self):
        self.assertEqual(updater.update(self.root), 0)
        text = (self.root / updater.TARGET).read_text()
        self.assertEqual(
            text,
            'import ArkLib.Research.ProximityGap.Frontier.Tracked\n')

    def test_module_name_quotes_non_identifier_components(self):
        prefix = 'ArkLib/Research/ProximityGap/'
        self.assertEqual(updater.module_name(prefix + 'Tracked.lean'),
                         'ArkLib.Research.ProximityGap.Tracked')
        self.assertEqual(updater.module_name(prefix + 'Foo-Bar.lean'),
                         'ArkLib.Research.ProximityGap.«Foo-Bar»')
        self.assertEqual(updater.module_name(prefix + 'import.lean'),
                         'ArkLib.Research.ProximityGap.«import»')
        self.assertEqual(updater.module_name(prefix + '2Foo.lean'),
                         'ArkLib.Research.ProximityGap.«2Foo»')
        self.assertEqual(updater.module_name(prefix + 'Foo.Bar.lean'),
                         'ArkLib.Research.ProximityGap.«Foo.Bar»')
        self.assertEqual(updater.module_name(prefix + 'Foo/Bar.lean'),
                         'ArkLib.Research.ProximityGap.Foo.Bar')
        self.assertEqual(updater.module_name(prefix + 'where.lean'),
                         'ArkLib.Research.ProximityGap.«where»')

    def test_untracked_nested_module_is_rejected_without_rewriting_the_umbrella(self):
        self.assertEqual(updater.update(self.root), 0)
        git(self.root, 'add', '--', updater.TARGET)
        before = (self.root / updater.TARGET).read_text()
        hidden = self.root / 'ArkLib/Research/ProximityGap/Frontier/Untracked.lean'
        hidden.write_text('theorem untracked : True := trivial\n')
        stderr = io.StringIO()
        with contextlib.redirect_stderr(stderr):
            status = updater.update(self.root)
        self.assertEqual(status, 1)
        self.assertEqual((self.root / updater.TARGET).read_text(), before)
        self.assertNotIn('Untracked', before)
        message = stderr.getvalue()
        self.assertIn('git add ArkLib/Research/ProximityGap/Frontier/Untracked.lean\n', message)
        self.assertNotIn('git add ArkLib/Research/ProximityGap/All.lean', message)

    def test_untracked_excluded_files_do_not_block_regeneration(self):
        scratch = self.root / 'ArkLib/Research/ProximityGap/Scratch/TmpCheck.lean'
        scratch.parent.mkdir(parents=True)
        scratch.write_text('theorem scratch : True := trivial\n')
        self.assertEqual(updater.update(self.root), 0)
        text = (self.root / updater.TARGET).read_text()
        self.assertNotIn('TmpCheck', text)

    def test_staged_module_is_imported(self):
        hidden = self.root / 'ArkLib/Research/ProximityGap/Frontier/Staged.lean'
        hidden.write_text('theorem staged : True := trivial\n')
        git(self.root, 'add', '--', 'ArkLib/Research/ProximityGap/Frontier/Staged.lean')
        self.assertEqual(updater.update(self.root), 0)
        text = (self.root / updater.TARGET).read_text()
        self.assertIn('import ArkLib.Research.ProximityGap.Frontier.Staged\n', text)
        self.assertIn('import ArkLib.Research.ProximityGap.Frontier.Tracked\n', text)

    def test_untracked_target_and_scratch_do_not_block_regeneration(self):
        # The generated umbrella and the excluded scratch file are never
        # imported, so untracked copies must not demand staging first.
        (self.root / updater.TARGET).write_text('stale\n')
        scratch = self.root / 'ArkLib/Research/ProximityGap/Scratch/TmpCheck.lean'
        scratch.parent.mkdir(parents=True, exist_ok=True)
        scratch.write_text('theorem scratch : True := trivial\n')
        self.assertEqual(updater.update(self.root), 0)
        text = (self.root / updater.TARGET).read_text()
        self.assertIn('import ArkLib.Research.ProximityGap.Frontier.Tracked\n', text)
        self.assertNotIn('TmpCheck', text)

    def test_gitignored_lean_file_is_not_a_missing_import(self):
        (self.root / '.gitignore').write_text('*.skip.lean\n')
        skipped = self.root / 'ArkLib/Research/ProximityGap/Scratch.skip.lean'
        skipped.parent.mkdir(parents=True, exist_ok=True)
        skipped.write_text('theorem skipped : True := trivial\n')
        self.assertEqual(updater.update(self.root), 0)
        self.assertNotIn('Scratch', (self.root / updater.TARGET).read_text())


    def test_deleted_tracked_module_is_rejected_without_rewriting(self):
        self.assertEqual(updater.update(self.root), 0)
        before = (self.root / updater.TARGET).read_text()
        (self.root / 'ArkLib/Research/ProximityGap/Frontier/Tracked.lean').unlink()
        stderr = io.StringIO()
        with contextlib.redirect_stderr(stderr):
            status = updater.update(self.root)
        self.assertEqual(status, 1)
        self.assertEqual((self.root / updater.TARGET).read_text(), before)
        self.assertIn('git rm ArkLib/Research/ProximityGap/Frontier/Tracked.lean', stderr.getvalue())

    def test_deleted_excluded_file_does_not_block(self):
        (self.root / 'ArkLib/Research/ProximityGap/Frontier/_FSMA_SecondMomentPairPartition.lean').unlink()
        self.assertEqual(updater.update(self.root), 0)
        self.assertIn('import ArkLib.Research.ProximityGap.Frontier.Tracked', (self.root / updater.TARGET).read_text())

    def test_non_utf8_filename_is_reported_not_a_traceback(self):
        # APFS rejects non-UTF-8 names on disk. Add the raw path directly
        # to the temporary Git index so ls-files returns the original bytes.
        frontier = 'ArkLib/Research/ProximityGap/Frontier'
        bad = frontier.encode() + b'/Bad\xffName.lean'
        blob = subprocess.check_output(
            ['git', 'rev-parse', f'HEAD:{frontier}/Tracked.lean'], cwd=self.root).strip()
        subprocess.run(
            ['git', 'update-index', '-z', '--index-info'], cwd=self.root, check=True,
            input=b'100644 ' + blob + b'\t' + bad + b'\0')
        with contextlib.redirect_stderr(io.StringIO()) as err:
            self.assertEqual(updater.update(self.root), 1)
        self.assertIn('not valid UTF-8', err.getvalue())
        self.assertIn(repr(bad), err.getvalue())
        self.assertFalse((self.root / updater.TARGET).exists())


if __name__ == '__main__':
    unittest.main()
