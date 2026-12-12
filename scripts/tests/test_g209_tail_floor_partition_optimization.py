"""G209's partition-floor checks must survive Python optimization and fail loudly."""
import subprocess
import sys
from pathlib import Path
import unittest


PROBE = Path(__file__).resolve().parents[1] / "probes/g209_tail_floor_partition_engine.py"
LOAD = f"""
import runpy
probe = runpy.run_path({str(PROBE)!r})
"""


class TailFloorPartitionOptimization(unittest.TestCase):
    def run_probe(self, source, flag):
        return subprocess.run(
            [sys.executable, *([flag] if flag else []), "-c", LOAD + source],
            text=True, capture_output=True, check=False,
        )

    def test_published_cells_pass_in_all_modes(self):
        outputs = []
        for flag in (None, "-O", "-OO"):
            with self.subTest(flag=flag):
                result = subprocess.run(
                    [sys.executable, *([flag] if flag else []), str(PROBE)],
                    text=True, capture_output=True, check=False,
                )
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("ALL PASS", result.stdout)
                outputs.append(result.stdout)
        self.assertEqual(outputs[0], outputs[1])
        self.assertEqual(outputs[0], outputs[2])

    def test_out_of_domain_n_is_refused_in_all_modes(self):
        # check() is only defined for even n >= 2; a bare assert let odd n
        # through under -O/-OO and reported a meaningless mismatch instead.
        for flag in (None, "-O", "-OO"):
            for n in (0, 3, 5):
                with self.subTest(flag=flag, n=n):
                    result = self.run_probe(f"probe['check']({n})\n", flag)
                    self.assertNotEqual(result.returncode, 0, result.stdout)
                    self.assertIn("n must be even", result.stderr)

    def test_a_failing_certificate_exits_nonzero(self):
        # main() used to print FAIL and still exit 0.
        for flag in (None, "-O", "-OO"):
            with self.subTest(flag=flag):
                result = self.run_probe(
                    "original = probe['check']\n"
                    "def corrupted(n):\n"
                    "    row = original(n)\n"
                    "    row['match'] = False\n"
                    "    return row\n"
                    "probe['main'].__globals__['check'] = corrupted\n"
                    "raise SystemExit(probe['main']())\n",
                    flag,
                )
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn("FAIL", result.stdout)


if __name__ == "__main__":
    unittest.main()
