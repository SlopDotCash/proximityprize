#!/usr/bin/env python3
"""The G180 probe must fail closed when it finds no evidence.

With a primitive-root stub that returns 1, the probe enumerates no
counterexample and checks no element of order exactly n. It previously
still printed its conclusion and exited 0.
"""

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_g180_hypothesis_necessity.py"

CORRECT_SYMPY = """
def isprime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def primitive_root(p):
    phi = p - 1
    factors = set()
    rest = phi
    d = 2
    while d * d <= rest:
        if rest % d == 0:
            factors.add(d)
            while rest % d == 0:
                rest //= d
        d += 1
    if rest > 1:
        factors.add(rest)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in factors):
            return g
    raise ValueError(p)
"""

BROKEN_SYMPY = """
def isprime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def primitive_root(p):
    return 1
"""


def run_probe(sympy_source):
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp, "sympy.py").write_text(sympy_source, encoding="utf-8")
        env = {**os.environ, "PYTHONPATH": tmp}
        return subprocess.run(
            [sys.executable, str(PROBE)],
            capture_output=True,
            text=True,
            env=env,
            timeout=120,
        )


class G180HypothesisNecessityTest(unittest.TestCase):
    def test_probe_reproduces_counterexamples_and_order_check(self):
        result = run_probe(CORRECT_SYMPY)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("counterexamples (x^n=1,x^2!=1,x^m!=-1): 96", result.stdout)
        self.assertIn("order-exactly-n-even => x^m=-1 : True", result.stdout)

    def test_probe_fails_when_it_finds_no_evidence(self):
        result = run_probe(BROKEN_SYMPY)
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertNotIn("does NOT force", result.stdout)


if __name__ == "__main__":
    unittest.main()
