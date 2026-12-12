"""Writer scripts take no arguments and must refuse stray ones.

`repair-lake-cache.py --dry-run`, `update-library-surfaces.py --help` and
`update-research-lib.py --dry-run` used to run anyway -- quarantining cached
packages / rewriting generated files -- because none of them looked at argv.
"""
import importlib.util
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]


def load(name, filename):
    spec = importlib.util.spec_from_file_location(name, SCRIPTS_DIR / filename)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class WriterScriptArgumentsTests(unittest.TestCase):
    def test_repair_lake_cache_refuses_stray_arguments(self):
        module = load("repair_lake_cache_args", "repair-lake-cache.py")
        with mock.patch.object(module, "repair") as repair:
            self.assertEqual(2, module.main(["--dry-run"]))
            self.assertEqual(2, module.main(["--help"]))
        repair.assert_not_called()

    def test_update_library_surfaces_refuses_stray_arguments(self):
        module = load("update_library_surfaces_args", "update-library-surfaces.py")
        with mock.patch.object(module.subprocess, "check_output") as check_output:
            self.assertEqual(2, module.main(["--dry-run"]))
            self.assertEqual(2, module.main(["--help"]))
        check_output.assert_not_called()

    def test_update_research_lib_refuses_stray_arguments(self):
        module = load("update_research_lib_args", "update-research-lib.py")
        with mock.patch.object(module, "update") as update:
            self.assertEqual(2, module.main(["--dry-run"]))
            self.assertEqual(2, module.main(["--help"]))
        update.assert_not_called()


if __name__ == "__main__":
    unittest.main()
