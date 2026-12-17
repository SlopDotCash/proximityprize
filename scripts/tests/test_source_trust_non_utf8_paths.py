"""A tracked source path need not be valid UTF-8.

Git path names are arbitrary bytes. The audit decoded ``git ls-files``
output strictly, so one tracked ``ArkLib/Bad\\xff.lean`` failed the whole
inventory as an infrastructure error instead of auditing that file (and
every other one).
"""

from __future__ import annotations

from contextlib import ExitStack
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

if __package__:
    from ._git_byte_paths import track_bytes
else:
    from _git_byte_paths import track_bytes

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts" / "source-trust-audit.py"
SPEC = importlib.util.spec_from_file_location("source_trust_audit_non_utf8", SCRIPT)
assert SPEC and SPEC.loader
AUDIT = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = AUDIT
SPEC.loader.exec_module(AUDIT)


class NonUtf8PathTests(unittest.TestCase):
    def test_non_utf8_tracked_path_is_inventoried(self) -> None:
        previous = Path.cwd()
        with tempfile.TemporaryDirectory() as directory, ExitStack() as stack:
            try:
                os.chdir(directory)
                subprocess.run(["git", "init", "-q"], check=True)
                Path("ArkLib").mkdir()
                Path("ArkLib/Good.lean").write_text(
                    "example : True := by sorry\n", encoding="utf-8")
                subprocess.run(["git", "add", "ArkLib/Good.lean"], check=True)
                track_bytes(Path("."), b"ArkLib/Bad\xff.lean",
                            b"example : True := by sorry\n", stack)
                tree = subprocess.check_output(
                    ["git", "write-tree"], text=True).strip()
                for ref in [None, tree]:
                    paths = {path for path, _ in AUDIT.tracked_sources(ref)}
                    self.assertEqual(len(paths), 2, paths)
                    self.assertIn("ArkLib/Good.lean", paths)
                    self.assertTrue(
                        any(os.fsencode(path).endswith(b"Bad\xff.lean")
                            for path in paths), paths)
                    self.assertEqual(
                        AUDIT.counts(AUDIT.scan_tree(ref))["admission"], 2)
                report = AUDIT.markdown_report(
                    AUDIT.scan_tree(), AUDIT.scan_tree(tree), tree)
                json.dumps({"paths": sorted(paths)})
                self.assertIsInstance(report, str)
            finally:
                os.chdir(previous)


if __name__ == "__main__":
    unittest.main()
