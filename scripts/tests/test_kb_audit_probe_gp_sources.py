#!/usr/bin/env python3
"""References in PARI/GP probe sources must count too.

The tracked ``.gp`` probes load one another with ``read(...)`` (for
example ``s16_l24_run64.gp`` reads ``s16_l24_band_census.gp``, which
reads ``s16_l24_bkz.gp``), but ``inventory()`` did not scan ``.gp``
sources. Evidence referenced only from a GP script therefore read as
unreferenced, which is the false signal the retention audit exists to
avoid.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS / "kb"))
import audit_probe_retention as audit


class AuditProbeGpSourceTests(unittest.TestCase):
    def test_gp_sources_count_as_references(self):
        files = {
            "scripts/probes/helper.gp": "helper() = 1;\n",
            "scripts/probes/runner.gp": 'read("helper.gp");\n',
            "scripts/probes/notes.py": "print(1)\n",
            "scripts/probes/check.gp": "\\\\ mirrors notes.py\n",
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
        self.assertEqual(refs["scripts/probes/helper.gp"],
                         ["scripts/probes/runner.gp"])
        self.assertEqual(refs["scripts/probes/notes.py"],
                         ["scripts/probes/check.gp"])
        self.assertEqual(result["files_with_direct_references"], 2)


if __name__ == "__main__":
    unittest.main()
