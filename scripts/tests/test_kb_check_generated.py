import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))

import check_generated


class LoadJsonTest(unittest.TestCase):
    def write_json(self, text: str) -> Path:
        tmp = tempfile.NamedTemporaryFile("w", suffix=".json", delete=False)
        tmp.write(text)
        tmp.close()
        self.addCleanup(Path(tmp.name).unlink)
        return Path(tmp.name)

    def test_duplicate_top_level_key_is_rejected(self):
        path = self.write_json('{"count": 999, "count": 1}')
        with self.assertRaises(ValueError):
            check_generated.load_json(path)

    def test_duplicate_nested_key_is_rejected(self):
        path = self.write_json('{"entries": {"a": 1, "a": 2}}')
        with self.assertRaises(ValueError):
            check_generated.load_json(path)

    def test_plain_json_loads(self):
        path = self.write_json('{"count": 1, "entries": {"a": 2}}')
        self.assertEqual(check_generated.load_json(path), {"count": 1, "entries": {"a": 2}})


if __name__ == "__main__":
    unittest.main()
