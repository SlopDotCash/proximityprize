"""A directory passed as a build log must be a clean module_times error.

main() checked each log with exists(), so a directory passed the check
and parse_logs then crashed with an IsADirectoryError traceback instead
of the parser error a missing log gets.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
import module_times


class DirectoryLogTest(unittest.TestCase):
    def test_directory_log_is_a_parser_error(self):
        with tempfile.TemporaryDirectory() as directory:
            table = Path(directory) / "table.json"
            with patch.object(sys, "argv", [
                    "module_times.py", "update", str(table), directory]):
                with self.assertRaises(SystemExit) as caught:
                    module_times.main()
            self.assertEqual(caught.exception.code, 2)
            self.assertFalse(table.exists())


if __name__ == "__main__":
    unittest.main()
