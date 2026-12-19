"""An unreadable tracked source is an audit failure, not a crash.

``audit`` already reports a tracked source missing from the worktree in
``parse_failures``; a source that exists but cannot be read (permission
denied) raised ``OSError`` out of ``read_bytes`` instead, hiding every
duplicate and failure collected so far behind a traceback.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))

import audit_public_declarations as audit_module


class AuditUnreadableSource(unittest.TestCase):
    def test_unreadable_source_is_reported_not_raised(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            (root / "ArkLib" / "Foo.lean").write_text(
                "theorem foo : True := trivial\n", encoding="utf-8")
            (root / "ArkLib" / "Bar.lean").write_text(
                "theorem bar : True := trivial\n", encoding="utf-8")
            real_read_bytes = Path.read_bytes

            def flaky_read_bytes(path):
                if path.name == "Foo.lean":
                    raise PermissionError(13, "Permission denied", str(path))
                return real_read_bytes(path)

            with mock.patch.object(
                    audit_module.subprocess, "check_output",
                    return_value=b"ArkLib/Bar.lean\0ArkLib/Foo.lean\0"), \
                    mock.patch.object(Path, "read_bytes", flaky_read_bytes):
                report = audit_module.audit(root=root)

            self.assertEqual(report["parse_failure_count"], 1, report)
            self.assertEqual(report["parse_failures"][0]["path"],
                             "ArkLib/Foo.lean")
            self.assertIn("unreadable", report["parse_failures"][0]["error"])
            # The readable source is still audited.
            self.assertEqual(report["source_files"], 1, report)


if __name__ == "__main__":
    unittest.main()
