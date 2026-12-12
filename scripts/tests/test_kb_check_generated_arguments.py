"""The kb generated-files checker takes no arguments and must refuse them.

`check_generated.py --help` used to run the full check anyway, including
refreshing untracked catalogs, because main() never looked at argv.
"""
import sys
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import check_generated


class MainArgumentsTests(unittest.TestCase):
    def test_stray_arguments_are_refused_without_running_the_check(self):
        with mock.patch.object(check_generated, "build_payload") as build_payload:
            self.assertEqual(2, check_generated.main(["--bogus-flag"]))
            self.assertEqual(2, check_generated.main(["--help"]))
        build_payload.assert_not_called()


if __name__ == "__main__":
    unittest.main()
