"""Regression tests for the dedup report pair-display cap."""
import sys
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS / "kb"))

from find_dedup_candidates import DOC_SIMILARITY_CAP, render_doc_similarity_report

DOC = "alpha bravo charlie delta echo foxtrot golf hotel"


def data_for(count):
    return {"files": {
        f"F{i}.lean": {"declarations": [{
            "short_name": f"d{i}", "name": f"Ns.d{i}", "kind": "theorem",
            "namespace": "Ns", "line": 1, "doc": DOC,
        }]} for i in range(count)
    }}


class DedupCapNoteTests(unittest.TestCase):
    def test_truncation_is_noted_with_the_total(self):
        # 14 files with identical docstrings = 91 cross-file pairs > cap.
        lines = render_doc_similarity_report(data_for(14), 0.85)
        text = "\n".join(lines)
        self.assertIn("91 cross-file pairs", lines[0])
        self.assertEqual(
            sum(1 for line in lines if line.startswith("- **")),
            DOC_SIMILARITY_CAP,
        )
        self.assertIn(f"first {DOC_SIMILARITY_CAP} of 91 pairs", text)

    def test_no_note_when_everything_is_shown(self):
        lines = render_doc_similarity_report(data_for(3), 0.85)
        self.assertNotIn("omitted", "\n".join(lines))


if __name__ == "__main__":
    unittest.main()
