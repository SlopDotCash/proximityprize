"""The research-boundary checker takes no arguments and must refuse them.

`check-research-boundary.py --help` (or any mistyped flag) used to run the
full boundary check anyway and exit 0 on a clean tree, because main()
never looked at argv -- the same class fixed for check-layout.py and
kb/check_generated.py in #1269.
"""
import importlib.util
from pathlib import Path
import sys
import unittest
from unittest import mock

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
spec = importlib.util.spec_from_file_location(
    'boundary', SCRIPTS / 'check-research-boundary.py')
boundary = importlib.util.module_from_spec(spec)
spec.loader.exec_module(boundary)


class MainArgumentsTests(unittest.TestCase):
    def test_stray_arguments_are_refused_without_running_the_check(self):
        with mock.patch.object(boundary, 'research_aliases') as aliases, \
                mock.patch.object(boundary, 'production_sources') as sources:
            self.assertEqual(2, boundary.main(['--bogus-flag']))
            self.assertEqual(2, boundary.main(['--help']))
        aliases.assert_not_called()
        sources.assert_not_called()


if __name__ == '__main__':
    unittest.main()
