#!/usr/bin/env python3
"""Citation CLI input/output failures must exit cleanly, not traceback.

``load_reference_keys`` raises a named ``ValueError`` for a malformed
references export and the output guards raise ``SystemExit``, but
``main`` let the loader (and the final write) escape: a malformed
references.json, a missing fallback .bib, or an output path under a
regular file dumped a Python traceback instead of a one-line refusal.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_lean_citations as citations


class CitationsCliCleanExitTests(unittest.TestCase):
    def run_main(self, root, references_text=None, output=None):
        lean_root = root / "ArkLib"
        lean_root.mkdir(exist_ok=True)
        references = root / "references.json"
        if references_text is not None:
            references.write_text(references_text, encoding="utf-8")
        argv = ["extract_lean_citations.py",
                "--lean-root", str(lean_root),
                "--references-json", str(references),
                "--bib", str(root / "refs.bib"),
                "--output", str(output or root / "citations.json")]
        with mock.patch.object(sys, "argv", argv):
            return citations.main()

    def test_malformed_references_exits_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(SystemExit) as caught:
                self.run_main(Path(tmp), '{"entries": ["K"]}')
            self.assertIn("entries", str(caught.exception))

    def test_missing_bib_fallback_exits_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(SystemExit):
                self.run_main(Path(tmp))

    def test_output_under_regular_file_exits_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            blocker = root / "blocker"
            blocker.write_text("x", encoding="utf-8")
            with self.assertRaises(SystemExit):
                self.run_main(root, '{"entries": {"K": {}}}',
                              output=blocker / "citations.json")


if __name__ == "__main__":
    unittest.main()
