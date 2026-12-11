"""A tracked name that is not valid UTF-8 must not abort the probe audit.

Git permits arbitrary bytes in path names. Decoding ``git ls-files -z``
output as strict UTF-8 raises ``UnicodeDecodeError`` before any record is
produced, so one such tracked file loses the whole retention inventory
instead of being inventoried under its real (surrogate-escaped) name.
"""

import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import audit_probe_retention


class NonUtf8TrackedNameTests(unittest.TestCase):
    def test_inventory_survives_a_non_utf8_evidence_name(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            evidence_dir = root / "scripts" / "probes"
            evidence_dir.mkdir(parents=True)
            raw_name = b"bad-\xff.py"
            with open(os.path.join(os.fsencode(evidence_dir), raw_name), "wb") as fh:
                fh.write(b"evidence\n")
            (root / "README.md").write_text("see probes\n", encoding="utf-8")
            tracked = b"scripts/probes/" + raw_name + b"\0README.md\0"
            with mock.patch.object(audit_probe_retention, "REPO_ROOT", root), \
                    mock.patch.object(audit_probe_retention.subprocess,
                                      "check_output", return_value=tracked):
                result = audit_probe_retention.inventory()
            self.assertEqual(result["files"], 1)
            record = result["records"][0]
            self.assertEqual(record["path"], "scripts/probes/bad-\udcff.py")
            self.assertEqual(record["bytes"], len(b"evidence\n"))
            # The JSON inventory the CLI writes must stay encodable.
            json.dumps(result).encode("utf-8")


if __name__ == "__main__":
    unittest.main()
