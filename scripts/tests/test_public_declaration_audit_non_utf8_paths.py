"""A tracked source path need not be valid UTF-8.

Git path names are arbitrary bytes. The public-declaration audit decoded
``git ls-files`` output strictly, so one tracked ``ArkLib/Bad\\xff.lean``
crashed the whole audit with a UnicodeDecodeError instead of auditing
that file (and every other one) like the sibling layout and retention
checks, which already keep non-UTF-8 names reportable.
"""

from contextlib import ExitStack
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

if __package__:
    from ._git_byte_paths import track_bytes
else:
    from _git_byte_paths import track_bytes

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from audit_public_declarations import audit


class NonUtf8PathTests(unittest.TestCase):
    def test_non_utf8_tracked_path_is_audited(self):
        with tempfile.TemporaryDirectory() as tmp, ExitStack() as stack:
            root = Path(tmp)
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            (root / "ArkLib").mkdir()
            (root / "ArkLib" / "Good.lean").write_text(
                "def shared : Nat := 2\n", encoding="utf-8")
            subprocess.run(["git", "add", "ArkLib/Good.lean"], cwd=root, check=True)
            track_bytes(root, b"ArkLib/Bad\xff.lean", b"def shared : Nat := 1\n", stack)

            report = audit(root=root)

            self.assertEqual(report["source_files"], 2)
            self.assertEqual(report["parse_failure_count"], 0)
            self.assertEqual(report["duplicate_names"], 1)
            paths = {row["path"] for row in report["duplicates"]["shared"]}
            self.assertIn("ArkLib/Good.lean", paths)
            self.assertTrue(
                any(os.fsencode(path).endswith(b"Bad\xff.lean")
                    for path in paths),
                paths,
            )
            json.dumps(report, ensure_ascii=True)


if __name__ == "__main__":
    unittest.main()
