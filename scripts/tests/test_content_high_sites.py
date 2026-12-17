"""Checks at the local contact and content boundaries, without a full census."""

import re
import unittest
from pathlib import Path
from unittest.mock import patch

from scripts.probes import probe_content_high_sites as probe


class ContentHighSitesTests(unittest.TestCase):
    def test_height_slope_threshold(self):
        gamma = probe.A - probe.D + 4
        self.assertEqual(probe.E + gamma, 2 * probe.D)
        self.assertGreater(probe.N - probe.E, 0)
        self.assertLessEqual(10 * probe.D, 29 * gamma)
        with patch.object(probe, "E", probe.E - 1), self.assertRaises(ArithmeticError):
            probe.slope_two()

    def test_schedule_is_specific_to_grade_87(self):
        for q in (1, 2):
            for grade in (86, 88):
                with patch.object(probe.prior, "schedule", return_value=None) as original:
                    self.assertIsNone(probe.schedule(q, grade))
                    original.assert_called_once_with(q, grade)
            self.assertEqual(probe.schedule(q, 87)[-1], ((3, 2, 3448000),))

    def test_corrected_floors_and_unit_content(self):
        with patch.object(probe.prior.bridge, "A", probe.A), probe.prior.bridge.parameters():
            rows = probe.squarefree(last_cap=15784)
        self.assertEqual(
            [(r["raw_floor"], r["margin"]) for r in rows if r["grade"] == 94],
            [(-45865, 89231595), (-71400, 89206024)],
        )
        self.assertTrue(all(r["b"] > r["b0"] for r in rows))
        lean = (
            Path(__file__).resolve().parents[2]
            / "ArkLib/Research/ProximityGap/Frontier/ContactContent.lean"
        ).read_text()
        for row in rows:
            if row["grade"] != 94:
                continue
            tag = {1: "one", 2: "two"}[row["q"]]
            for field, value in (
                ("height", row["counts"][3]), ("loss", row["counts"][8]),
                ("source", row["counts"][9]), ("ordinary", row["b"]),
                ("unit", row["b0"]), ("reserve", row["margin"]),
            ):
                definition = lean.split(f"def Row.{field} ", 1)[1].split("\n\n", 1)[0]
                pattern = rf"\.{tag} => (\d+)"
                self.assertEqual(re.findall(pattern, definition), [str(value)])


if __name__ == "__main__":
    unittest.main()
