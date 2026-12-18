#!/usr/bin/env python3
"""pr-scope must refuse a duplicate --base.

Plain argparse ``store`` is last-wins, so ``--base A --base B``
silently scoped the report to B and dropped A instead of refusing
the ambiguous command line.
"""
import contextlib
import importlib.util
import io
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def load_module():
    spec = importlib.util.spec_from_file_location(
        "pr_scope", ROOT / "scripts/pr-scope.py")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


class PrScopeDuplicateOptions(unittest.TestCase):
    def test_duplicate_base_refused(self):
        module = load_module()
        stderr = io.StringIO()
        with contextlib.redirect_stderr(stderr):
            with self.assertRaises(SystemExit) as caught:
                module.main(["pr-scope.py", "summary",
                             "--base", "origin/a", "--base=origin/b"])
        self.assertEqual(caught.exception.code, 2)
        self.assertIn("may only be given once", stderr.getvalue())

    def test_single_base_still_runs(self):
        module = load_module()
        seen = []
        module.check_base = lambda base: []
        module.summary = seen.append
        self.assertEqual(
            module.main(["pr-scope.py", "summary", "--base", "origin/a"]), 0)
        self.assertEqual(seen, ["origin/a"])


if __name__ == "__main__":
    unittest.main()
