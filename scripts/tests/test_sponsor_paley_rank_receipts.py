"""Production Paley rank receipts must match every documented field."""
import sys
import tempfile
import unittest
from pathlib import Path

PROBES_DIR = Path(__file__).resolve().parents[1] / "probes"
sys.path.insert(0, str(PROBES_DIR))

import check_sponsor_paley_rank_counts as rank_counts

HEADS = [
    "field=first n=1073741824 gamma=1 row_sum=-30929 "
    "sum_correlations=956603041 sum_squares=3458971314238109437 "
    "max_offdiag=284174 energy=3714042168113704797195993088 "
    "singular=13846124917414186831211638091153408 "
    "four_subsets=55384499514886485411402581463269376",
    "field=second n=1073741824 gamma=-1 row_sum=-1441 "
    "sum_correlations=2076481 sum_squares=2305707917040268541 "
    "max_offdiag=267550 energy=2475735024454058624663158784 "
    "singular=13846124878717088591847695199502336 "
    "four_subsets=55384499514886485411402581463269376",
]
POPCOUNTS = [
    "popcount 1=-66650 2=29798 63=113066 64=27550 65=-11378 "
    "153391689=4882 536870911=62030 536870912=-65858",
    "popcount 1=0 2=55318 63=0 64=-52042 65=0 "
    "153391689=0 536870911=-2882 536870912=0",
]


class PaleyRankReceiptTests(unittest.TestCase):
    def write_receipts(self, directory, heads, popcounts):
        paths = []
        for index, (head, popcount) in enumerate(zip(heads, popcounts)):
            path = Path(directory, f"receipt{index}")
            path.write_text(head + "\n" + popcount + "\n", encoding="utf-8")
            paths.append(path)
        return paths

    def test_exact_documented_receipts_pass(self):
        with tempfile.TemporaryDirectory() as directory:
            paths = self.write_receipts(directory, HEADS, POPCOUNTS)
            rank_counts.check_receipts(paths)

    def test_fields_outside_rank_identity_are_checked(self):
        # gamma, row_sum, sum_correlations and max_offdiag do not enter the
        # rank identity, so mutating only them used to pass.
        mutated = [
            HEADS[0].replace("gamma=1", "gamma=-1")
                    .replace("row_sum=-30929", "row_sum=999")
                    .replace("sum_correlations=956603041", "sum_correlations=1")
                    .replace("max_offdiag=284174", "max_offdiag=1"),
            HEADS[1].replace("gamma=-1", "gamma=1")
                    .replace("row_sum=-1441", "row_sum=999")
                    .replace("sum_correlations=2076481", "sum_correlations=1")
                    .replace("max_offdiag=267550", "max_offdiag=1"),
        ]
        with tempfile.TemporaryDirectory() as directory:
            paths = self.write_receipts(directory, mutated, POPCOUNTS)
            with self.assertRaises(ArithmeticError):
                rank_counts.check_receipts(paths)

    def test_popcount_line_is_checked(self):
        with tempfile.TemporaryDirectory() as directory:
            paths = self.write_receipts(
                directory, HEADS, ["popcount 1=12345", POPCOUNTS[1]])
            with self.assertRaises(ArithmeticError):
                rank_counts.check_receipts(paths)


if __name__ == "__main__":
    unittest.main()
