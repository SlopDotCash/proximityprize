"""Argument validation for the n=8 MCA brute-force probe.

The arithmetic is field arithmetic mod q: a composite q crashed
(StopIteration / a zero inverse) or enumerated over a ring, and
'smooth' without 8 | q-1 has no order-8 domain to enumerate. Extra
arguments were silently dropped. (The valid run enumerates every
line, so only the refusals are exercised here.)
"""
import runpy
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/audits_2026_11_28/p1mcahalf/brute_n8.py"


class BruteN8Arguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        return result

    def test_line_has_every_projective_point_once(self):
        line_points = runpy.run_path(str(PROBE))["line_points"]
        for q in (3, 11, 17):
            with self.subTest(q=q):
                def normalize(v):
                    inverse = pow(next(x for x in v if x), -1, q)
                    return tuple(x * inverse % q for x in v)
                pts = line_points((1, 0), (0, 1), q, normalize)
                self.assertEqual(len(pts), q + 1)
                self.assertEqual(set(pts), {(0, 1)} | {(1, z) for z in range(q)})

    def test_invalid_arguments_refused(self):
        for args in [(), ("25", "smooth"), ("9", "1"), ("7", "1"), (str(2**127 - 1), "1"), ("13", "smooth"),
                     ("17", "bogus"), ("17", "smooth", "EXTRA"), ("x",)]:
            with self.subTest(args=args):
                result = self.assert_refused(*args)
                self.assertNotIn("max bad", result.stdout)


if __name__ == "__main__":
    unittest.main()
