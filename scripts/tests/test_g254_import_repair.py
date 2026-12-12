"""Regression test for the g254 broken import (run #110, PR #974).

`g254_conjugate_paired_reversal_probe.py` crashed at import with
FileNotFoundError: it loaded `g216_mellin_alignment_probe.py`, a file
that was never committed (no git history for it on any branch). The
probe now loads the identical helpers from
`g258_quotient_automorphism_positivity_nogo.py` -- same
smallest-primitive-root rule, same subgroup generator, same subset-sum
histograms; `circ_corr_exact` is the exact-arithmetic form of the same
circular correlation. This test pins the repair: the probe imports, and
one recorded cell of its conjugation-symmetry audit still reverses.

The probe loads its helper via a path relative to the repo root, so the
test runs the import from the repo root (as the repo's own test runner
does) and restores the working directory afterwards.
"""
import os
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / 'scripts' / 'probes'))

_prev_cwd = os.getcwd()
os.chdir(REPO_ROOT)
import g254_conjugate_paired_reversal_probe as g254

os.chdir(_prev_cwd)


class G254ImportRepair(unittest.TestCase):
    def test_probe_imports_and_recorded_cell_reverses(self):
        # (8, 1801, r=5): the probe's own verdict condition, plus the
        # recorded values from the repaired run (pairedMin -39865.45,
        # tri 47261.03, pairedFrac -0.843516).
        paired_min, tri = g254.analyze(8, 1801, 5)
        self.assertLess(paired_min, -1e-7 * max(1.0, tri))
        self.assertAlmostEqual(paired_min, -39865.452547495835, delta=1.0)
        self.assertAlmostEqual(tri, 47261.029250429725, delta=1.0)


if __name__ == "__main__":
    unittest.main()
