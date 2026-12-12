"""The research umbrella generator must not write through a linked target.

With ``All.lean`` left as a symlink or hard link, generation overwrote
the link target (which may be a canonical module) with the umbrella
imports; left as a directory it crashed with an IsADirectoryError
traceback. The target is refused by name before writing.
"""
import importlib.util
import os
import subprocess
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    'update_research_lib',
    Path(__file__).resolve().parents[1] / 'update-research-lib.py')
updater = importlib.util.module_from_spec(spec)
spec.loader.exec_module(updater)


def git(root, *args):
    subprocess.run(['git', '-C', str(root), *args], check=True,
                   capture_output=True)


class LinkedTargetTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='research-umbrella-')
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        git(self.root, 'init', '-q')
        frontier = self.root / 'ArkLib/Research/ProximityGap/Frontier'
        frontier.mkdir(parents=True)
        (frontier / 'Tracked.lean').write_text('theorem tracked : True := trivial\n')
        git(self.root, 'add', '--',
            'ArkLib/Research/ProximityGap/Frontier/Tracked.lean')
        self.target = self.root / updater.TARGET
        self.victim = self.root / 'victim.lean'
        self.victim.write_text('theorem victim : True := trivial\n')

    def test_symlinked_target_is_not_written_through(self):
        self.target.symlink_to(self.victim)
        self.assertEqual(updater.update(self.root), 1)
        self.assertEqual(self.victim.read_text(),
                         'theorem victim : True := trivial\n')

    def test_hard_linked_target_is_not_written_through(self):
        os.link(self.victim, self.target)
        self.assertEqual(updater.update(self.root), 1)
        self.assertEqual(self.victim.read_text(),
                         'theorem victim : True := trivial\n')

    def test_symlinked_parent_is_not_written_through(self):
        redirected = self.root / 'redirected'
        self.target.parent.rename(redirected)
        self.target.parent.symlink_to(redirected, target_is_directory=True)
        self.assertEqual(updater.update(self.root), 1)
        self.assertFalse((redirected / self.target.name).exists())

    def test_directory_target_is_refused_cleanly(self):
        self.target.mkdir()
        self.assertEqual(updater.update(self.root), 1)


if __name__ == '__main__':
    unittest.main()
