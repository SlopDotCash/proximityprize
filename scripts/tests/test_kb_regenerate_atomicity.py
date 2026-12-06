"""Regeneration must not leave a half-updated generated tree on failure."""
import sys
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import regenerate


class RegenerateAtomicityTests(unittest.TestCase):
    def test_failed_extraction_writes_nothing(self):
        writes = []
        with mock.patch.object(regenerate, "parse_args",
                               return_value=SimpleNamespace(no_paper_stubs=True)), \
             mock.patch.object(regenerate, "build_payload",
                               return_value={"entries": {}}), \
             mock.patch.object(regenerate, "extract_citations",
                               return_value={"keys": []}), \
             mock.patch.object(regenerate, "extract_declarations",
                               side_effect=RuntimeError("boom")), \
             mock.patch.object(regenerate, "write_json",
                               side_effect=lambda path, payload: writes.append(path)):
            with self.assertRaises(RuntimeError):
                regenerate.main()
        self.assertEqual(writes, [])


if __name__ == "__main__":
    unittest.main()
