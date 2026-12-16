"""Regression: w6 kfour collinear/mixture pop/timeout read plain decimal only."""
import argparse
import ast
import math
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBES = [ROOT / "scripts/probes/probe_w6_kfour_collinear_cpsat.py", ROOT / "scripts/probes/probe_w6_kfour_mixture_cpsat.py"]


def load_helpers(path):
    tree = ast.parse(path.read_text(encoding="utf-8"))
    nodes = [n for n in tree.body
             if (isinstance(n, ast.FunctionDef) and n.name in {"_plain_int", "_plain_float"})
             or (isinstance(n, ast.Assign)
                 and any(isinstance(t, ast.Name) and t.id == "_PLAIN_FLOAT"
                         for t in n.targets))]
    ns = {"argparse": argparse, "math": math, "re": re, "isfinite": math.isfinite}
    exec(compile(ast.Module(body=nodes, type_ignores=[]), str(path), "exec"), ns)
    return ns


class PlainSpelling(unittest.TestCase):
    def test_non_plain_spellings_refused(self):
        for path in PROBES:
            ns = load_helpers(path)
            for value in ("+2", "0_2", " 2", "2 ", "\u0662", "", "-"):
                with self.subTest(path=path.name, value=value):
                    with self.assertRaises(argparse.ArgumentTypeError):
                        ns["_plain_int"](value)
            for value in ("+0.5", "1_0.5", " 0.5", "nan", "inf", "-inf", "1e999", "."):
                with self.subTest(path=path.name, value=value):
                    with self.assertRaises(argparse.ArgumentTypeError):
                        ns["_plain_float"](value)

    def test_plain_spellings_parse(self):
        for path in PROBES:
            ns = load_helpers(path)
            self.assertEqual([ns["_plain_int"]("13"), ns["_plain_int"]("-2")], [13, -2])
            self.assertEqual(ns["_plain_float"]("3000"), 3000.0)
            self.assertEqual(ns["_plain_float"]("1e-3"), 0.001)


if __name__ == "__main__":
    unittest.main()
