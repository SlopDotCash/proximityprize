"""Invalid field/embedding inputs must not produce prize lower-bound reports."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import proximity_prize_mca_sampler as sampler


class SamplerInputs(unittest.TestCase):
    def test_codebook_rejects_nonfields_and_repeated_domain_points(self):
        for q, n, k in ((9, 4, 1), (65, 4, 2), (5, 6, 2), (3, 2, 3)):
            with self.subTest(q=q, n=n, k=k), self.assertRaises(ValueError):
                sampler.vandermonde_codewords(q, n, k)

    def test_codebook_size_is_capped_before_allocation(self):
        for q, n, k in ((101, 12, 3), (1000003, 2, 2)):
            with self.subTest(q=q, n=n, k=k), self.assertRaises(ValueError):
                sampler.vandermonde_codewords(q, n, k)

    def test_codebook_entry_count_is_capped_before_allocation(self):
        # The codeword cap alone admits q = n = 131071, k = 1: only 131071
        # codewords, but the materialized codebook is q^k by n int64
        # entries (~137 GB), so validation passed and allocation died with
        # MemoryError instead of the clean limit error.
        for q, n, k in ((131071, 131071, 1), (10007, 10007, 1)):
            with self.subTest(q=q, n=n, k=k), self.assertRaises(ValueError):
                sampler.validate_parameters(q, n, k)
        # The documented reach (q up to 257, k <= 2) still validates, even
        # at the largest domain n = q.
        sampler.validate_parameters(257, 257, 2)
        sampler.validate_parameters(101, 12, 2)

    def test_cli_rejects_invalid_reports_before_creating_artifact(self):
        source = Path(sampler.__file__)
        for q, pairs in ((9, 1), (5, 0)):
            with self.subTest(q=q, pairs=pairs), tempfile.TemporaryDirectory() as folder:
                output = Path(folder) / "report.json"
                result = subprocess.run([sys.executable, str(source), "--q", str(q),
                                         "--n", "4", "--k", "1", "--pairs-per-family",
                                         str(pairs), "--out", str(output)],
                                        capture_output=True, text=True, timeout=30)
                self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                self.assertFalse(output.exists())

    def test_valid_prime_codebook_and_exact_small_bad_set(self):
        code = sampler.vandermonde_codewords(5, 4, 1)
        self.assertEqual(code.shape, (5, 4))
        first, second = np.array([0, 0, 1, 2]), np.array([0, 1, 0, 1])
        # For degree-zero codewords, a support is jointly explained iff both
        # rows are constant on it. Directly enumerating equal-value groups
        # gives the bad scalar set {0,1,3,4} at agreement threshold two.
        self.assertEqual(sampler.bad_gammas_for_pair(first, second, code, 5, 4, 1, 2), 4)

    def test_regime_radii_are_exact_at_integer_boundaries(self):
        # floor(delta * n) must not undershoot when delta * n is an exact
        # integer: in binary floating point (1 - 5/17) / 2 * 17 is
        # 5.999999999999999, and (1 - 1/60 - 0.05) * 60 is
        # 55.99999999999999, so a float floor shaves one off the radius
        # (and drops the udr regime entirely when the exact radius is 1).
        self.assertEqual(sampler.regime_radii(17, 5)["udr"], 6)
        self.assertEqual(sampler.regime_radii(10, 8)["udr"], 1)
        self.assertEqual(sampler.regime_radii(60, 1)["capacity_minus"], 56)
        self.assertEqual(sampler.regime_radii(16, 4)["johnson"], 8)
        self.assertEqual(sampler.regime_radii(12, 2)["johnson"], 7)

    def test_cli_reports_exact_radius_at_integer_boundary(self):
        source = Path(sampler.__file__)
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / "report.json"
            result = subprocess.run(
                [sys.executable, str(source), "--q", "61", "--n", "60", "--k", "1",
                 "--pairs-per-family", "1", "--out", str(output)],
                capture_output=True, text=True, timeout=30)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            rows = {row["regime"]: row["radius"]
                    for row in json.loads(output.read_text())["rows"]}
            self.assertEqual(rows, {"udr": 29, "johnson": 52, "capacity_minus": 56})

    def test_cli_rejects_parameters_with_no_sampling_regime(self):
        # At rate 1 every regime delta is <= 0, and at n=2, k=1 every
        # regime radius floors to 0; both used to exit 0 having written a
        # lower-bound report with no rows at all.
        source = Path(sampler.__file__)
        for n, k in ((4, 4), (2, 1)):
            with self.subTest(n=n, k=k), tempfile.TemporaryDirectory() as folder:
                output = Path(folder) / "report.json"
                result = subprocess.run([sys.executable, str(source), "--q", "5",
                                         "--n", str(n), "--k", str(k),
                                         "--pairs-per-family", "1",
                                         "--out", str(output)],
                                        capture_output=True, text=True, timeout=30)
                self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                self.assertFalse(output.exists())
