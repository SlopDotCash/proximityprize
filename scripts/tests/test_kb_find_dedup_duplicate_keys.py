"""find_dedup_candidates.py refuses a catalog with duplicate JSON keys.

Every sibling kb loader parses with object_pairs_hook=_no_duplicate_keys;
this one used plain json.loads, so a catalog naming "files" twice was
read last-wins and the declarations under the first key vanished from
the report without a word.
"""

import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from find_dedup_candidates import main


class DuplicateCatalogKeysTests(unittest.TestCase):
    def test_duplicate_files_key_is_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            inp = Path(tmp) / "decls.json"
            out = Path(tmp) / "dedup.md"
            inp.write_text(
                '{"files": {"ArkLib/A.lean": {"declarations": []}},'
                ' "files": {}, "stats": {}}',
                encoding="utf-8",
            )
            argv = ["find_dedup_candidates.py", "--in", str(inp),
                    "--out", str(out)]
            with mock.patch.object(sys, "argv", argv):
                with self.assertRaises(SystemExit) as caught:
                    main()
            self.assertIn("duplicate key 'files'", str(caught.exception))
            self.assertFalse(out.exists())


if __name__ == "__main__":
    unittest.main()
