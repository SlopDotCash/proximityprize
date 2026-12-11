"""Non-ASCII tracked paths must stay in the source-trust audit inventory.

Without ``-z``, git C-quotes such paths (``"ArkLib/Caf\\303\\251.lean"``);
the quoted form fails the ``.lean`` suffix filter, so the file -- and any
admission in it -- silently dropped out of both the worktree and the
base-ref inventories.
"""

from __future__ import annotations

import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts" / "source-trust-audit.py"
SPEC = importlib.util.spec_from_file_location("source_trust_audit_paths", SCRIPT)
assert SPEC and SPEC.loader
AUDIT = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = AUDIT
SPEC.loader.exec_module(AUDIT)


class SourceTrustAuditPathsTests(unittest.TestCase):
    def test_non_ascii_tracked_path_is_inventoried(self) -> None:
        previous = Path.cwd()
        with tempfile.TemporaryDirectory() as directory:
            try:
                os.chdir(directory)
                subprocess.run(["git", "init", "-q"], check=True)
                for path in ["ArkLib/Plain.lean", "ArkLib/Café.lean"]:
                    source = Path(path)
                    source.parent.mkdir(parents=True, exist_ok=True)
                    source.write_text("example : True := by sorry\n", encoding="utf-8")
                subprocess.run(["git", "add", "."], check=True)
                tree = subprocess.check_output(
                    ["git", "write-tree"], text=True).strip()
                expected = {"ArkLib/Plain.lean", "ArkLib/Café.lean"}
                for ref in [None, tree]:
                    self.assertEqual(
                        {path for path, _ in AUDIT.tracked_sources(ref)}, expected)
                    self.assertEqual(
                        AUDIT.counts(AUDIT.scan_tree(ref))["admission"], 2)
            finally:
                os.chdir(previous)


if __name__ == "__main__":
    unittest.main()
