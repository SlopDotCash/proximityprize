#!/usr/bin/env python3
"""audit-changed-modules must refuse duplicate scalar options.

Plain argparse ``store`` is last-wins, so ``--jobs 1 --jobs 8``
silently ran with 8 and dropped 1, and a repeated ``--lake``,
``--work``, ``--keep`` or ``--timeout`` likewise re-aimed the audit
instead of refusing the ambiguous command line. ``--tree`` is
documented repeatable (``append``) and stays repeatable.
"""
import contextlib
import importlib.util
import io
import sys
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]


def load_module():
    sys.path.insert(0, str(ROOT / "scripts"))
    try:
        spec = importlib.util.spec_from_file_location(
            "audit_changed_modules", ROOT / "scripts/audit-changed-modules.py")
        module = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = module
        spec.loader.exec_module(module)
        return module
    finally:
        sys.path.pop(0)


class AuditChangedDuplicateOptions(unittest.TestCase):
    def run_main(self, module, argv):
        stderr = io.StringIO()
        with mock.patch.object(sys, "argv", argv):
            with contextlib.redirect_stderr(stderr):
                try:
                    code = module.main()
                except SystemExit as error:
                    code = error.code
        return code, stderr.getvalue()

    def test_duplicate_scalar_options_refused(self):
        module = load_module()
        for duplicate in (
            ["--lake", "a", "--lake", "b"],
            ["--work", "a", "--work=b"],
            ["--keep", "a", "--keep", "b"],
            ["--jobs", "1", "--jobs", "8"],
            ["--timeout", "10", "--timeout=20"],
        ):
            with self.subTest(duplicate=duplicate):
                code, stderr = self.run_main(
                    module, ["audit-changed-modules.py", "basecommit",
                             *duplicate])
                self.assertEqual(code, 2, stderr)
                self.assertIn("may only be given once", stderr)

    def test_single_options_and_repeatable_tree_still_parse(self):
        module = load_module()
        # Stop after parsing: the git-root lookup fails in a bare tree
        # and in a checkout the missing compiled modules stop the run;
        # either way parsing itself must not refuse these spellings.
        code, stderr = self.run_main(
            module, ["audit-changed-modules.py", "basecommit",
                     "--jobs", "2", "--tree", "ArkLib/A/",
                     "--tree", "ArkLib/B/"])
        self.assertNotIn("may only be given once", stderr)


if __name__ == "__main__":
    unittest.main()
