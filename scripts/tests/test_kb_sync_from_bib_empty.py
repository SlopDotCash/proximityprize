"""An empty bibliography must not overwrite the export with an empty map.

A truncated `references.bib` (or one holding only `@string`/`@comment`
blocks) parsed to zero entries and `sync_from_bib.py` happily wrote
`{"count": 0, "entries": {}}` over the good `references.json`; every
citation then resolved against an empty bibliography. Refuse by name
and leave the existing export untouched, as the citation extractor
already refuses an empty entries object.
"""
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
KB = SCRIPTS / "kb"
sys.path.insert(0, str(KB))
spec = importlib.util.spec_from_file_location("sync_from_bib", KB / "sync_from_bib.py")
sync = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sync)


class EmptyBibliography(unittest.TestCase):
    def test_build_payload_refuses_a_bib_with_no_entries(self):
        with tempfile.TemporaryDirectory() as directory:
            for text in ("", "@string{foo = {Bar}}\n", "@comment{nothing here}\n"):
                bib = Path(directory) / "refs.bib"
                bib.write_text(text, encoding="utf-8")
                with self.subTest(text=text):
                    with self.assertRaisesRegex(ValueError, "no bibliography entries"):
                        sync.build_payload(bib)

    def test_cli_leaves_the_existing_export_untouched(self):
        with tempfile.TemporaryDirectory() as directory:
            bib = Path(directory) / "refs.bib"
            bib.write_text("", encoding="utf-8")
            output = Path(directory) / "references.json"
            sentinel = json.dumps({"count": 1, "entries": {"doe2026": {}}}) + "\n"
            output.write_text(sentinel, encoding="utf-8")
            result = subprocess.run(
                [sys.executable, str(KB / "sync_from_bib.py"),
                 "--bib", str(bib), "--output", str(output)],
                capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("no bibliography entries", result.stderr)
            self.assertEqual(output.read_text(encoding="utf-8"), sentinel)


if __name__ == "__main__":
    unittest.main()
