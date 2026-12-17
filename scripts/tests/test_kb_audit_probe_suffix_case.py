"""Regression tests: reference sources with non-lowercase suffixes.

``inventory()`` scanned only tracked files whose suffix was exactly one
of the lowercase spellings, so a reference in ``NOTES.MD`` or ``check.PY``
never counted and the evidence it points at read as unreferenced.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS / "kb"))

import audit_probe_retention as audit


class AuditProbeSuffixCaseTests(unittest.TestCase):
    def inventory(self, files):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for rel, text in files.items():
                path = root / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
            tracked = "\0".join(sorted(files)) + "\0"
            with mock.patch.object(audit, "REPO_ROOT", root), \
                    mock.patch.object(
                        audit.subprocess, "check_output",
                        return_value=tracked.encode()):
                return audit.inventory()

    def test_uppercase_suffix_sources_count_as_references(self):
        result = self.inventory({
            "scripts/probes/foo.py": "print(1)\n",
            "scripts/probes/bar.py": "print(2)\n",
            "docs/NOTES.MD": "see foo.py for the probe\n",
            "scripts/check.PY": "# reruns bar.py\n",
        })
        refs = {row["path"]: row["references"] for row in result["records"]}
        self.assertEqual(refs["scripts/probes/foo.py"], ["docs/NOTES.MD"])
        self.assertEqual(refs["scripts/probes/bar.py"], ["scripts/check.PY"])
        self.assertEqual(result["files_with_direct_references"], 2)

    def test_lowercase_suffix_sources_still_count(self):
        result = self.inventory({
            "scripts/probes/foo.py": "print(1)\n",
            "docs/notes.md": "see foo.py\n",
        })
        refs = {row["path"]: row["references"] for row in result["records"]}
        self.assertEqual(refs["scripts/probes/foo.py"], ["docs/notes.md"])


if __name__ == "__main__":
    unittest.main()
