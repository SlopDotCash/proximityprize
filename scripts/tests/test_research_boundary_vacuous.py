"""The research-boundary checker must not pass over zero production sources.

If ``ArkLib/`` is renamed or the script runs against a tree without the
library, ``production_sources`` is empty and the checker printed
"Research import boundary passed" having audited nothing.
"""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]


class VacuousBoundaryTests(unittest.TestCase):
    def run_checker(self, root):
        scripts = root / 'scripts'
        scripts.mkdir(parents=True, exist_ok=True)
        for name in ('check-research-boundary.py', 'lean_lexer.py'):
            shutil.copyfile(SCRIPTS / name, scripts / name)
        return subprocess.run(
            [sys.executable, str(scripts / 'check-research-boundary.py')],
            capture_output=True, text=True)

    def test_empty_tree_fails_closed(self):
        with tempfile.TemporaryDirectory() as directory:
            result = self.run_checker(Path(directory))
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertNotIn('passed', result.stdout)

    def test_umbrella_only_tree_is_checked(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'ArkLib.lean').write_text(
                'import ArkLib.Research.Secret\n', encoding='utf-8')
            result = self.run_checker(root)
            self.assertEqual(result.returncode, 1,
                             result.stdout + result.stderr)


if __name__ == '__main__':
    unittest.main()
