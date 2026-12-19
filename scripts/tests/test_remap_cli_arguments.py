#!/usr/bin/env python3
"""CLI argument validation for the downstream import remap.

argparse abbreviates long options by default, so --c used to mean
--check: a truncated flag turned a migration run into a report-only
one. The kb CLIs already refuse abbreviated arguments.
"""
import contextlib
import io
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import remap_downstream_imports as remap  # noqa: E402


class RemapCliTests(unittest.TestCase):
    def test_abbreviated_check_is_rejected(self):
        for argv in (["remap", "--c"], ["remap", "--ch"], ["remap", "--chec"]):
            with patch.object(sys, "argv", argv), \
                    contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as ctx:
                    remap.main()
            self.assertEqual(ctx.exception.code, 2, argv)


if __name__ == "__main__":
    unittest.main()
