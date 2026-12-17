"""Persistent-shape thresholds are read as Lean match arms, not scraped.

The replay extracted ``| j => b`` arms with a bare ``findall`` into a
dict, so a duplicated arm silently kept the last value, arms after a
wildcard (unreachable in Lean, where the first match wins) were read
as live, and ``| 3 => 38 + 1`` was read as 38. Each misreads the
pinned definition instead of refusing it.
"""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import check_prize_tiles as tiles


class PersistentThresholdTests(unittest.TestCase):
    def test_arms_with_trailing_wildcard_and_comment(self):
        body = "| 3 => 38 -- widest\n| 4 => 35 | _ => 0"
        self.assertEqual(tiles.persistent_thresholds(body), {3: 38, 4: 35})

    def test_duplicate_arm_is_refused(self):
        with self.assertRaisesRegex(ValueError, "persistent"):
            tiles.persistent_thresholds("| 3 => 38\n| 3 => 0\n| _ => 0")

    def test_arm_after_wildcard_is_refused(self):
        with self.assertRaisesRegex(ValueError, "persistent"):
            tiles.persistent_thresholds("| _ => 0\n| 3 => 38")

    def test_expression_value_is_refused(self):
        with self.assertRaisesRegex(ValueError, "persistent"):
            tiles.persistent_thresholds("| 3 => 38 + 1\n| _ => 0")


if __name__ == "__main__":
    unittest.main()
