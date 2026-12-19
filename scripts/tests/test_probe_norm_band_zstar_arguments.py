"""Out-of-domain probe_norm_band_zstar_dist arguments refuse, and a z* past
the search window is reported as the anomaly it is."""
import contextlib
import importlib.util
import io
import subprocess
import sys
import unittest
from pathlib import Path
from unittest import mock

PROBES = Path(__file__).parents[1] / "probes"
SCRIPT = PROBES / "probe_norm_band_zstar_dist.py"
sys.path.insert(0, str(PROBES))
spec = importlib.util.spec_from_file_location("probe_norm_band_zstar_dist", SCRIPT)
probe = importlib.util.module_from_spec(spec)
spec.loader.exec_module(probe)


class ArgumentTests(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=120, cwd=PROBES,
        )

    def test_out_of_domain_arguments_refused(self):
        for args in (("--nu", "4", "--nprimes", "0"),
                     ("--nu", "4", "--nprimes", "-1"),
                     ("--nu", "2", "--W", "0", "--nprimes", "1"),
                     ("--nu", "0", "--nprimes", "1"),
                     ("--nu", "-1", "--nprimes", "1"),
                     ("--nu", "4", "--around", "-1"),
                     ("--nu", "2", "--np", "0")):
            with self.subTest(args=args):
                result = self.run_script(*args)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertNotIn("anomalies", result.stdout)

    def test_zstar_past_window_is_an_anomaly(self):
        # A count that never reaches zero in the window means z* is past
        # round(z_fm)+3: the shifted floor the probe hunts, not a skip.
        argv = ["probe", "--nu", "4", "--nprimes", "1", "--around", "14"]
        out = io.StringIO()
        with mock.patch.object(probe, "is_prime", lambda p: True), \
                mock.patch.object(probe, "order_gen", lambda p, n, seed: 2), \
                mock.patch.object(probe, "count_vectors", lambda *a: 1), \
                mock.patch.object(sys, "argv", argv), \
                contextlib.redirect_stdout(out):
            probe.main()
        self.assertIn("anomalies (|z* - round(z_fm)| >= 2): 1", out.getvalue())
        self.assertIn("z*=>", out.getvalue())


if __name__ == "__main__":
    unittest.main()
