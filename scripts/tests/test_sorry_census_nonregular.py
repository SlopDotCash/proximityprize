import importlib.util
import os
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
CENSUS = Path(__file__).resolve().parents[1] / "sorry_census.py"
spec = importlib.util.spec_from_file_location("sorry_census_nonregular", CENSUS)
census = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = census
spec.loader.exec_module(census)


class NonRegularSourceTests(unittest.TestCase):
    @unittest.skipUnless(hasattr(os, "mkfifo"), "requires FIFO support")
    def test_fifo_lean_path_does_not_block_the_census(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            (root / "ArkLib" / "A.lean").write_text(
                "theorem a : True := by sorry\n", encoding="utf-8")
            os.mkfifo(root / "ArkLib" / "Pipe.lean")
            rows = census.census(root)
        self.assertEqual(
            [(row["file"], row["token"], row["kind"]) for row in rows],
            [("ArkLib/A.lean", "sorry", "hole")])


if __name__ == "__main__":
    unittest.main()
