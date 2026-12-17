"""Tests for non-UTF-8 Lean sources in the citation extractor."""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_lean_citations as elc


class CitationsNonUtf8Tests(unittest.TestCase):
    def test_non_utf8_file_does_not_abort_the_map(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "ArkLib"
            root.mkdir()
            # A stray Latin-1 byte in a comment of one file must not
            # abort the whole citation map (parse_file and the probe
            # audit already read with errors="replace").
            (root / "Foo.lean").write_bytes(b"-- caf\xe9 [Smith2020]\n")
            (root / "Bar.lean").write_text(
                "-- [Jones2021]\n", encoding="utf-8"
            )
            payload = elc.extract_citations(root, ["Smith2020", "Jones2021"])
        self.assertEqual(
            payload["keys"],
            {"Jones2021": ["ArkLib/Bar.lean"], "Smith2020": ["ArkLib/Foo.lean"]},
        )


if __name__ == "__main__":
    unittest.main()
