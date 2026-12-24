"""The declaration audit's tracked-output check matches paths literally.

The guard passed the output's repo-relative path to
``git ls-files --error-unmatch`` as a pathspec, so glob characters in
the name were pattern syntax: a tracked ``scripts/foo[1].json`` was
checked as the pattern matching ``scripts/foo1.json``, reported
untracked, and the JSON report overwrote the tracked file the guard
exists to protect. ``kb/audit_probe_retention.py`` already passes the
``:(literal)`` pathspec magic for the same check.
"""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS / "integration"))
import audit_public_declarations as audit_module


REPORT = {"public_named_records": 0, "duplicate_names": 0,
          "parse_failure_count": 0}


class AuditPublicLiteralPathspecTests(unittest.TestCase):
    def run_main(self, tracked_returncode):
        target = audit_module.ROOT / "scripts" / "foo[1].json"
        calls = []

        def fake_run(args, **kwargs):
            calls.append(args)
            return type("Result", (), {
                "returncode": tracked_returncode, "stderr": b""})()

        with patch.object(sys, "argv",
                          ["audit_public_declarations.py",
                           "--output", str(target)]), \
                patch.object(audit_module.subprocess, "run", fake_run), \
                patch.object(audit_module, "audit",
                             lambda limit=50: dict(REPORT)), \
                patch.object(Path, "write_text", lambda *a, **k: None):
            try:
                result = audit_module.main()
            except SystemExit as error:
                result = error.code
        return result, calls

    def test_glob_characters_are_matched_literally(self):
        result, calls = self.run_main(tracked_returncode=1)
        self.assertEqual(result, 0)
        self.assertEqual(len(calls), 1)
        self.assertIn(":(literal)scripts/foo[1].json", calls[0])

    def test_tracked_glob_named_output_is_refused(self):
        result, calls = self.run_main(tracked_returncode=0)
        self.assertNotEqual(result, 0)
        self.assertIn(":(literal)scripts/foo[1].json", calls[0])


if __name__ == "__main__":
    unittest.main()
