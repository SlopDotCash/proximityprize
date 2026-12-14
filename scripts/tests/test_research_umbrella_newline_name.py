"""A research file whose name contains a line break cannot be imported.

Quoting such a component produces an import line that ends inside the
quoted name (``import ...«Foo`` then ``Bar»`` on the next line), so the
generated umbrella was broken Lean instead of the generator refusing the
file by name -- the same treatment a ``»`` or a non-UTF-8 name already
gets.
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


class ResearchUmbrellaNewlineName(unittest.TestCase):
    def test_line_break_in_file_name_is_refused_without_writing(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            git(root, 'init', '-q')
            git(root, 'config', 'user.email', 'test@example.invalid')
            git(root, 'config', 'user.name', 'Test')
            gap = root / 'ArkLib/Research/ProximityGap'
            gap.mkdir(parents=True)
            (gap / 'Foo\nBar.lean').write_text('theorem foo : True := trivial\n')
            git(root, 'add', '-A')
            git(root, 'commit', '-qm', 'fixture')
            stderr = io.StringIO()
            with contextlib.redirect_stderr(stderr):
                result = updater.update(root)
            self.assertEqual(result, 1)
            self.assertIn('Foo', stderr.getvalue())
            self.assertFalse((root / updater.TARGET).exists())


if __name__ == '__main__':
    unittest.main()
