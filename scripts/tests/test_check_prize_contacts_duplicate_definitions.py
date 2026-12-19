import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from check_prize_contacts import nat_definitions


class DuplicateDefinitionTests(unittest.TestCase):
    def test_duplicate_nat_definition_is_refused(self):
        source = "def T7014 : Nat := 1\ndef T7014 : Nat := 7000\n"
        with self.assertRaisesRegex(ValueError, "duplicate Nat definition"):
            nat_definitions(source, r"^def (\w+) : Nat := (\d+)$", "test")

    def test_distinct_nat_definitions_parse(self):
        source = "def T7014 : Nat := 7000\ndef mLoLo : Nat := 3\n"
        self.assertEqual(
            nat_definitions(source, r"^def (\w+) : Nat := (\d+)$", "test"),
            {"T7014": 7000, "mLoLo": 3},
        )


if __name__ == "__main__":
    unittest.main()
