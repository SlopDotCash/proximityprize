"""Replay the three fixed-input probes and check the paper ledger against the review."""

import csv
import re
import subprocess
import sys
import unittest
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SURVEY = ROOT / "docs/research/proximity-gap/surveys/2026-12-17-opencryptology"
PROBES = ("shifted_pair_rank", "short_residual_products", "deep_list_budget")


def run_probe(name, *args):
    path = ROOT / "scripts/probes" / f"probe_{name}.py"
    return subprocess.run(
        [sys.executable, "-B", str(path), *args], cwd=ROOT,
        text=True, capture_output=True, timeout=120,
    )


class OpenCryptologyReview(unittest.TestCase):
    def test_coverage(self):
        with SURVEY.with_suffix(".tsv").open(encoding="utf8", newline="") as src:
            rows = list(csv.DictReader(src, delimiter="\t", quoting=csv.QUOTE_NONE))
        self.assertEqual(len(rows), 1494)
        self.assertEqual(Counter(r["month"] for r in rows), {
            "2026-09": 434, "2026-10": 426, "2026-11": 420, "2026-12": 214,
        })
        self.assertEqual({r["paper"] for r in rows},
                         {f"2026/{i}" for i in range(1850, 3349)
                          if i not in {2020, 2127, 2564, 3010, 3267}})
        for row in rows:
            self.assertEqual(row["url"], "https://opencryptology.org/" + row["paper"])
            self.assertRegex(row["abstract_sha256"], r"^[0-9a-f]{64}$")
        self.assertEqual(sum(r["full_text_phrase_hits"] != "-" for r in rows), 72)
        kept = [r["paper"] for r in rows if r["review"] != "Screened"]
        self.assertEqual(len(kept), 25)
        text = SURVEY.with_suffix(".md").read_text(encoding="utf8")
        linked = re.findall(r"^\| \[(\d{4}) · [^\]]+\]\(https://opencryptology.org/2026/\1", text, re.M)
        self.assertCountEqual(kept, ["2026/" + number for number in linked])

    def test_fixed_inputs(self):
        for name in PROBES:
            for arg in ("--bogus", "extra"):
                with self.subTest(name=name, arg=arg):
                    result = run_probe(name, arg)
                    self.assertEqual(result.returncode, 2)
                    self.assertIn("usage:", result.stderr)
                    self.assertEqual(result.stdout, "")

    def replay(self, name):
        result = run_probe(name)
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout

    def test_shifted_rank(self):
        text = self.replay("shifted_pair_rank")
        for field, expected in (("pair classes", 25698), ("applicable rank/radius tests", 6460),
                                ("positive equalities", 2234)):
            self.assertEqual(sum(map(int, re.findall(field + r"=(\d+)", text))), expected)
        self.assertIn("over 9 primes", text)

    def test_short_products(self):
        text = self.replay("short_residual_products").split("Reed-Solomon, n=2^30")[1]
        rows = [line.split(" | ") for line in text.splitlines() if line.startswith("1/")]
        self.assertEqual([(r[6], r[7]) for r in rows],
                         [("150", "103"), ("151", "106"), ("149", "104"), ("149", "106")])
        self.assertEqual(re.findall(r"through ([\d,]+) errors", text),
                         ["178,017,295", "333,872,067", "461,517,097", "567,141,778"])

    def test_split_sampling(self):
        text = self.replay("deep_list_budget")
        rows = [line.split(" | ") for line in text.splitlines() if line.startswith("1/")]
        self.assertEqual([int(row[3]) for row in rows], [136, 137, 138, 140])
        self.assertEqual([int(row[5]) for row in rows], [164] * 4)
