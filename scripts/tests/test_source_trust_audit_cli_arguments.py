#!/usr/bin/env python3
"""CLI argument validation for the source-trust audit.

argparse abbreviates long options by default, so --j used to mean
--json and --b meant --base-ref: a truncated flag silently wrote the
inventory or compared against a base the caller never spelled.
"""
import contextlib
import importlib.util
import io
import sys
import unittest
from pathlib import Path
from unittest import mock

SPEC = importlib.util.spec_from_file_location(
    "source_trust_audit_cli",
    Path(__file__).parents[1] / "source-trust-audit.py")
audit = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = audit
SPEC.loader.exec_module(audit)


def parse(argv):
    with mock.patch.object(sys, "argv", ["source-trust-audit.py", *argv]):
        return audit.parse_args()


class SourceTrustCliTests(unittest.TestCase):
    def test_abbreviated_arguments_are_rejected(self):
        for argv in (["--j", "out.json"], ["--js", "out.json"],
                     ["--b", "main"], ["--base", "main"]):
            with contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as ctx:
                    parse(argv)
            self.assertEqual(ctx.exception.code, 2, argv)

    def test_supported_combinations_still_parse(self):
        args = parse([])
        self.assertIsNone(args.json)
        self.assertIsNone(args.base_ref)
        args = parse(["--json", "out.json", "--base-ref", "main"])
        self.assertEqual(str(args.json), "out.json")
        self.assertEqual(args.base_ref, "main")


if __name__ == "__main__":
    unittest.main()
