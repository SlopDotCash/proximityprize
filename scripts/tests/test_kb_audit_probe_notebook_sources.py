#!/usr/bin/env python3
"""References in notebooks, diffs and XML must count too.

``inventory()`` scanned a suffix allowlist that included ``.patch``
but not ``.diff``, and no notebook or XML sources at all: a probe
referenced only from a ``.ipynb`` cell, a ``.diff`` hunk or an
``.xml`` manifest read as unreferenced, which is exactly the false
signal the retention audit exists to avoid.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS / "kb"))
import audit_probe_retention as audit


class AuditProbeNotebookSourceTests(unittest.TestCase):
    def test_notebook_diff_and_xml_sources_count(self):
        files = {
            "scripts/probes/foo.py": "print(1)\n",
            "scripts/probes/bar.py": "print(2)\n",
            "scripts/probes/baz.py": "print(3)\n",
            "docs/notebook.ipynb": '{"cells": [{"source": ["see foo.py"]}]}\n',
            "docs/change.diff": "+# reruns bar.py\n",
            "docs/manifest.xml": "<ref>baz.py</ref>\n",
        }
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
                result = audit.inventory()
        refs = {row["path"]: row["references"]
                for row in result["records"]}
        self.assertEqual(refs["scripts/probes/foo.py"],
                         ["docs/notebook.ipynb"])
        self.assertEqual(refs["scripts/probes/bar.py"],
                         ["docs/change.diff"])
        self.assertEqual(refs["scripts/probes/baz.py"],
                         ["docs/manifest.xml"])
        self.assertEqual(result["files_with_direct_references"], 3)


if __name__ == "__main__":
    unittest.main()
