"""--output must not overwrite retained evidence.

The audit's whole policy is retaining the evidence tree, but
``--output scripts/probes/foo.py`` happily replaced that evidence
file with the JSON inventory. The other kb generators already refuse
to clobber their inputs; this one now refuses an output path inside
the evidence roots.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import audit_probe_retention as apr


class AuditOutputEvidenceTests(unittest.TestCase):
    def run_main(self, root, output):
        argv = ["audit_probe_retention.py", "--output", str(output)]
        stub = {"files": 0, "bytes": 0, "files_with_direct_references": 0,
                "records": []}
        with mock.patch.object(sys, "argv", argv), \
                mock.patch.object(apr, "REPO_ROOT", root), \
                mock.patch.object(apr, "inventory", return_value=stub):
            return apr.main()

    def test_output_over_evidence_file_is_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            evidence = root / "scripts" / "probes" / "foo.py"
            evidence.parent.mkdir(parents=True)
            evidence.write_text("evidence\n", encoding="utf-8")
            with self.assertRaises(SystemExit):
                self.run_main(root, evidence)
            self.assertEqual(evidence.read_text(encoding="utf-8"),
                             "evidence\n")

    def test_aliases_of_evidence_files_are_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            evidence = root / "scripts" / "probes" / "example.py"
            evidence.parent.mkdir(parents=True)
            evidence.write_text("keep")
            symlink, hardlink = root / "link.json", root / "hardlink.json"
            symlink.symlink_to(evidence)
            with self.assertRaises(SystemExit):
                self.run_main(root, symlink)
            hardlink.hardlink_to(evidence)
            with self.assertRaises(SystemExit):
                self.run_main(root, hardlink)
            self.assertEqual(evidence.read_text(), "keep")

    def test_output_outside_evidence_still_written(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            output = root / "inventory.json"
            self.run_main(root, output)
            self.assertTrue(output.is_file())


if __name__ == "__main__":
    unittest.main()
