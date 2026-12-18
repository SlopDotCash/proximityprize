"""A research file named exactly ``.lean`` cannot be imported.

Its module component is empty, but ``Path.with_suffix`` treats ``.lean``
as a hidden file with no suffix, so the generator quoted the whole name
and wrote an umbrella importing a ``«.lean»`` component -- a module that
names a different file than the tracked one -- instead of refusing the
file by name, as a guillemet or line-break name already is.
"""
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
    subprocess.run(['git', '-C', str(root), *args], check=True,
                   capture_output=True)


class ResearchUmbrellaDotLean(unittest.TestCase):
    def test_dot_lean_file_is_refused_without_writing(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            git(root, 'init', '-q')
            git(root, 'config', 'user.email', 'test@example.invalid')
            git(root, 'config', 'user.name', 'Test')
            gap = root / 'ArkLib/Research/ProximityGap'
            gap.mkdir(parents=True)
            (gap / 'Foo.lean').write_text('theorem foo : True := trivial\n')
            (gap / '.lean').write_text('theorem bar : True := trivial\n')
            git(root, 'add', '-A')
            git(root, 'commit', '-qm', 'fixture')
            stderr = io.StringIO()
            with contextlib.redirect_stderr(stderr):
                result = updater.update(root)
            self.assertEqual(result, 1)
            self.assertIn('.lean', stderr.getvalue())
            self.assertFalse((root / updater.TARGET).exists())


if __name__ == '__main__':
    unittest.main()
