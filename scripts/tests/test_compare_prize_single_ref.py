"""compare_prize must refuse a run with no candidate ref to compare.

With only the promoted ref supplied it printed the base claims with an
empty ``comparisons`` list and exited 0 -- an operator who dropped the
candidate ref (or whose shell expansion came up empty) saw a successful
comparison of nothing.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from compare_prize import compare


class ComparePrizeSingleRefTests(unittest.TestCase):
    def test_fewer_than_two_refs_is_refused_before_any_git_work(self):
        for refs in ([], ["HEAD"]):
            with self.subTest(refs=refs):
                with self.assertRaisesRegex(ValueError, "at least"):
                    compare(Path("/nonexistent"), refs)


if __name__ == "__main__":
    unittest.main()
