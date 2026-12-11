"""Tests for KB source_metadata target validation."""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import lint


class SourceMetadataTests(unittest.TestCase):
    def test_only_regular_files_inside_sources_tree_pass(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            sources = root / "sources"
            metadata = sources / "ABF26" / "metadata.yml"
            metadata.parent.mkdir(parents=True)
            metadata.write_text("bibkey: ABF26\n", encoding="utf-8")
            outside = root / "outside.yml"
            outside.write_text("bibkey: ABF26\n", encoding="utf-8")
            original = lint.SOURCES_DIR
            lint.SOURCES_DIR = sources
            try:
                self.assertTrue(lint.source_metadata_ok(metadata))
                self.assertFalse(lint.source_metadata_ok(outside))
                self.assertFalse(lint.source_metadata_ok(sources))
                self.assertFalse(lint.source_metadata_ok(sources / "ABF26" / "missing.yml"))
            finally:
                lint.SOURCES_DIR = original


if __name__ == "__main__":
    unittest.main()
