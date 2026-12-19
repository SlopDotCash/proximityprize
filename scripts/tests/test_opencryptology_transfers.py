"""Replay the literature transfers and check the paper ledger against the review."""

import csv
import re
import subprocess
import sys
import unittest
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SURVEY = ROOT / "docs/research/proximity-gap/surveys/2026-12-17-opencryptology"
PROBES = (
    "shifted_pair_rank", "short_residual_products", "deep_list_budget",
    "short_contact_profiles", "short_first_order", "pair_excess", "deep_batch_directions",
    "deep_linear_checks", "two_fibre_limit", "shifted-pair-extraction",
    "shifted-pair-specialization", "shifted-pair-erasure", "shifted-coset-cubic",
    "shifted-marked-list", "contact_branches", "contact_components", "contact_half_limit", "contact_discriminant",
    "deep_flat_moments", "deep_quartic_projection", "deep_paired_projection",
    "mca_covered_hits", "fourth_root_palettes", "eighth_root_palettes", "deep_weighted_stages",
    "contact_support", "deep_listfold", "shifted-check-distance", "deep_power_sums", "deep_fold_queries",
)


def run_probe(name, *args):
    stem = name if "-" in name or name == "fourth_root_palettes" else f"probe_{name}"
    path = ROOT / "scripts/probes" / f"{stem}.py"
    return subprocess.run(
        [sys.executable, "-B", str(path), *args], cwd=ROOT,
        text=True, capture_output=True, timeout=300,
    )


class OpenCryptologyReview(unittest.TestCase):
    def test_coverage(self):
        with SURVEY.with_suffix(".tsv").open(encoding="utf8", newline="") as src:
            rows = list(csv.DictReader(src, delimiter="\t", quoting=csv.QUOTE_NONE))
        self.assertEqual(len(rows), 1500)
        self.assertEqual(Counter(r["month"] for r in rows), {
            "2026-09": 434, "2026-10": 426, "2026-11": 420, "2026-12": 220,
        })
        self.assertEqual({r["paper"] for r in rows},
                         {f"2026/{i}" for i in range(1850, 3355)
                          if i not in {2020, 2127, 2564, 3010, 3267}})
        for row in rows:
            self.assertEqual(row["url"], "https://opencryptology.org/" + row["paper"])
            self.assertRegex(row["abstract_sha256"], r"^[0-9a-f]{64}$")
        self.assertEqual(sum(r["full_text_phrase_hits"] != "-" for r in rows), 72)
        kept = [r["paper"] for r in rows if r["review"] != "Screened"]
        self.assertEqual(len(kept), 28)
        text = SURVEY.with_suffix(".md").read_text(encoding="utf8")
        linked = re.findall(r"^\| \[(\d{4}) · [^\]]+\]\(https://opencryptology.org/2026/\1", text, re.M)
        self.assertCountEqual(kept, ["2026/" + number for number in linked])

    def test_indexed_pages(self):
        with Path(str(SURVEY) + "-pages.tsv").open(encoding="utf8", newline="") as src:
            hits = list(csv.DictReader(src, delimiter="\t"))
        with SURVEY.with_suffix(".tsv").open(encoding="utf8", newline="") as src:
            papers = {r["paper"]: r for r in csv.DictReader(src, delimiter="\t", quoting=csv.QUOTE_NONE)}
        triples = [(r["paper"], r["phrase"], int(r["page"])) for r in hits]
        self.assertEqual(len(triples), 1360)
        self.assertEqual(triples, sorted(set(triples)))
        self.assertEqual(len({p for p, _, _ in triples}), 159)
        self.assertEqual(len({(p, i) for p, _, i in triples}), 843)
        self.assertEqual(len({s for _, s, _ in triples}), 20)
        for row, (p, _, i) in zip(hits, triples, strict=True):
            self.assertGreater(i, 0)
            self.assertEqual(row["url"], papers[p]["url"] + f".pdf#page={i}")
        original = {"list decoding", "proximity gap", "proximity prize",
                    "hidden derivative", "correlated agreement"}
        self.assertEqual({p for p, s, _ in triples if s in original},
                         {p for p, r in papers.items() if r["full_text_phrase_hits"] != "-"})

    def test_fixed_inputs(self):
        for name in PROBES:
            for arg in ("--bogus", "extra"):
                with self.subTest(name=name, arg=arg):
                    positional = name in ("shifted-pair-specialization", "shifted-check-distance")
                    args = ["supports.txt", arg] if positional else [arg]
                    result = run_probe(name, *args)
                    self.assertEqual(result.returncode, 2)
                    self.assertIn("usage:", result.stderr)
                    self.assertEqual(result.stdout, "")

    def replay(self, name, *args):
        result = run_probe(name, *args)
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

    def test_shifted_extraction(self):
        text = self.replay("shifted-pair-extraction")
        self.assertIn("9 primes  widths 1 and 2  scalar ranks=[21, 23, 25, 27, 29, 31, 32]", text)
        self.assertIn("heads=21  bad=22  extras=[3]", text)
        self.assertIn("heads=20  bad=21  extras=[0]", text)

    def test_contact_profiles_and_published_first_failure_floors(self):
        text = self.replay("short_contact_profiles")
        rows = [line.split(" | ") for line in text.splitlines() if line.startswith("1/")]
        self.assertEqual([(r[0], r[1], r[2]) for r in rows], [
            ("1/2", "323,513,943", "+102,906"), ("1/4", "555,064,234", "+47,086"),
            ("1/8", "713,799,711", "+83,521"), ("1/16", "822,354,717", "+136,916"),
        ])
        self.assertEqual(re.findall(r"(\w+) at D=.* to -\d+ with one more error", text),
                         ["tangent", "secant", "tangent", "high"])
        profiles = (SURVEY.parent.parent / "short-contact-profiles.md").read_text(encoding="utf8")
        for rate, errors, *_ in rows:
            floor = int(errors.replace(",", "")) + 1
            self.assertIn(f"| {errors} | {floor:,} |", profiles, rate)

    def test_first_order_products(self):
        text = self.replay("short_first_order")
        self.assertEqual(re.findall(r"safe ([\d,]+)", text),
                         ["332,938,915", "570,341,442", "731,117,861", "839,518,741"])
        self.assertEqual(re.findall(r"rank barrier at (\d{3}(?:,\d{3}){2}),", text),
                         ["332,969,544", "570,379,882", "731,154,483", "839,549,999"])

    def test_pair_excess(self):
        text = self.replay("pair_excess")
        self.assertIn("Normalized pairs 625, multiple labels 480, covered pairs 6400", text)
        rows = [line.split(" | ") for line in text.splitlines() if line.startswith("1/")]
        self.assertEqual(len(rows), 4)
        for row in rows:
            self.assertLess(int(row[4]), int(row[3]))
            self.assertLessEqual(int(row[3]), 2**108)

    def test_modified_fold(self):
        text = self.replay("deep_batch_directions").split("rate | expanded errors")[1]
        rows = [line.split(" | ") for line in text.splitlines() if line.startswith("1/")]
        self.assertEqual([int(r[3]) for r in rows], [132, 133, 134, 136])
        self.assertIn("Reuse obstruction checked on 8 primes", text)
        text = self.replay("deep_linear_checks")
        rows = [line.split(" | ") for line in text.splitlines() if line.startswith("1/")]
        self.assertEqual([int(r[2]) for r in rows], [35, 35, 37, 33])

    def test_shifted_erasure(self):
        text = self.replay("shifted-pair-erasure")
        self.assertIn("34 certified labels, all 33 erasure patterns [(61, 6), (62, 27)]", text)
        self.assertEqual(re.findall(r"minimum (\d+)", text), ["65", "64", "64"])

    def test_shifted_rotations(self):
        text = self.replay("shifted-coset-cubic")
        self.assertIn("production minima [15790318, 2308410, 1154203", text)
        self.assertIn("F_17 marked cases 128 rational moving branches 51", text)
        text = self.replay("shifted-marked-list")
        self.assertIn("interpolation surplus 57860 roots 8533352616 degree 8331499167", text)
        self.assertIn("four charts, interpolation surplus 59955", text)
        self.assertIn("three charts, interpolation surplus 14706 contact loss 197676", text)
        self.assertIn("velocity endpoint margin 1058140958 resultant bound 196596", text)
        self.assertIn("no fifth site", text)
        self.assertIn("four rebased charts, universal heights (15, 20)", text)

    def test_contact_branch_costs(self):
        text = self.replay("contact_branches")
        rows = [line.split(" | ") for line in text.splitlines() if line.startswith("1/")]
        self.assertEqual(len(rows), 8)
        self.assertEqual([r[6] for r in rows[::2]], [
            "191 (8 weighted)", "120 (2 weighted)", "200 (9 weighted)", "454 (17 weighted)",
        ])
        self.assertEqual(len(re.findall(r"to -[0-9]+ with one more error", text)), 8)

    def test_contact_components(self):
        text = self.replay("contact_components")
        rows = [line.split(" | ") for line in text.splitlines() if line.startswith("1/")]
        self.assertEqual([r[2] for r in rows], [
            "324,048,110", "324,048,141", "555,064,642", "555,064,643",
            "713,960,326", "713,960,360", "822,441,853", "822,441,858",
        ])
        for row in rows:
            M, U, G = (int(n.replace(",", "")) for n in row[3:6])
            self.assertEqual(U - M, G)
            self.assertGreater(G, 0)
        self.assertIn("Quarter-rate secant obstructed at 555,064,644", text)

    def test_contact_half_limit(self):
        text = self.replay("contact_half_limit")
        self.assertIn("Half rate safe through 324,049,861 at budget n", text)
        self.assertIn("2 <= h <= 195,225,786", text)
        self.assertIn("324,049,863 errors the high-weight test fails for all h >= 2", text)

    def test_sampled_flat_moments(self):
        text = self.replay("deep_flat_moments")
        self.assertEqual(re.findall(r"obstruction through j=(\d+)", text), ["65", "51", "42", "35"])
        self.assertEqual(re.findall(r"2 output\(s\), e=([0-9,]+), L", text), [
            "362,694,021", "616,084,091", "778,846,645", "882,157,775",
        ])
        self.assertEqual(len(re.findall("conditional ", text)), 8)

    def test_sampled_projections(self):
        for name, col, expected in [
            ("deep_quartic_projection", 1, [805306368, 402653184, 201326592, 100663296]),
            ("deep_paired_projection", 2, [94, 92, 91, 86]),
        ]:
            text = self.replay(name)
            rows = [line.split(" | ") for line in text.splitlines() if line.startswith("1/")]
            self.assertEqual([int(row[col].replace(",", "")) for row in rows], expected)
            for row in rows:
                self.assertLess(int(row[col+1].replace(",", "")), int(row[col+2].replace(",", "")))

    def test_fourth_root_controls(self):
        text = self.replay("fourth_root_palettes", "--controls")
        self.assertIn("direct joint census comparisons 324", text)
        self.assertIn("2 fields, 24 words, 8192 sites, 4 simultaneous fibres", text)
        self.assertNotIn("list at least", text)

    def test_eighth_root_controls(self):
        text = self.replay("eighth_root_palettes", "--controls")
        self.assertIn("two fields, 56 words, 8192 sites, eight simultaneous fibres", text)
        self.assertIn("direct joint census comparisons 324", text)
        self.assertIn("small census comparisons 138", text)
        self.assertNotIn("budget excess", text)

    def test_weighted_stages(self):
        text = self.replay("deep_weighted_stages")
        rows = [line.split(" | ") for line in text.splitlines() if line.startswith("1/")]
        self.assertEqual([r[1] for r in rows[:4]], [
            "351,459,876", "599,662,224", "763,069,705", "869,444,371",
        ])
        self.assertEqual(len(rows), 16)
        two = [r for r in rows[4:] if r[4:6] == ["15", "2"]]
        self.assertEqual([r[2] for r in two], [
            "355,073,562", "605,467,933", "768,067,154", "872,540,353",
        ])
        self.assertTrue(all(int(r[6]) >= 128 for r in rows[4:]))

    def test_contact_discriminant(self):
        text = self.replay("contact_discriminant")
        rows = [line.split(" | ") for line in text.splitlines() if line.startswith("1/")]
        self.assertEqual([r[2] for r in rows], [
            "714,302,884", "714,302,915", "823,352,009", "823,352,014",
        ])
        self.assertEqual([r[6] for r in rows], ["17", "17", "10", "10"])
        self.assertIn("impossible at 823,352,015 errors for every r and h", text)
        self.assertIn("impossible at 714,302,917 errors for every h >= 2", text)

    def test_contact_support(self):
        text = self.replay("contact_support")
        rows = [line.split(" | ") for line in text.splitlines() if line.startswith("1/")]
        self.assertEqual([r[:4] for r in rows], [
            ["1/8", "n", "714,302,915", "+31"], ["1/16", "n", "823,352,013", "+4"],
        ])
        self.assertIn("impossible at 714,302,916 errors", text)
        self.assertIn("At 823,352,014 errors, the uniform secant fails", text)

    def test_shifted_distance(self):
        text = self.replay("shifted-check-distance")
        self.assertEqual(text.count("raw deletion ranks 32768"), 3)
        self.assertEqual(text.count("minimum lifting defect 2"), 3)
        invalid = run_probe("shifted-check-distance", "--cross-check")
        self.assertEqual(invalid.returncode, 2)
        self.assertEqual(invalid.stdout, "")

    def test_listfold(self):
        text = self.replay("deep_listfold")
        self.assertIn("Split filters 324/343. Common responses 2/131, ordinary 5/131.", text)
        rows = [line.split(" | ") for line in text.splitlines() if line.startswith("1/")]
        self.assertEqual(len(rows), 12)
        for index, labels, bits, queries in [
            (0, "points", 129, [229, 111, 74, 55]), (1, "2", 132, [215, 104, 69, 52]),
            (2, "3", 132, [215, 104, 69, 52]),
        ]:
            self.assertEqual([int(r[5]) for r in rows[index::3]], queries)
            self.assertTrue(all(r[1] == labels and int(r[3]) >= bits for r in rows[index::3]))

    def test_power_sum_challenges(self):
        text = self.replay("deep_power_sums")
        self.assertIn("subspaces 27 point tuples 1899 nonzero batches 1084", text)
        self.assertEqual(re.findall(r"shortened caps (\d+) of", text), ["4", "3", "3", "2"])
        rows = [line.split(" | ") for line in text.splitlines() if line.startswith("1/")]
        self.assertEqual(len(rows), 24)
        for i, draws in [(0, [507, 505, 569, 532]), (1, [177, 177, 174, 171]),
                         (5, [116, 114, 110, 106])]:
            self.assertEqual([int(r[3]) for r in rows[i::6]], draws)
        for i, (folds, queries) in enumerate(zip([24, 23, 22, 21], [215, 104, 69, 52])):
            for row in rows[6*i:6*i+6]:
                self.assertEqual(int(row[4]), int(row[3]) + 3 * folds)
                self.assertGreaterEqual(int(row[6]), 128)
                self.assertEqual(int(row[7]), queries)

    def test_fold_query_samplers(self):
        text = self.replay("deep_fold_queries")
        self.assertIn("256 good sets, 1152 affine and 1800 projective walks", text)
        self.assertIn("16 pencils, 7 prescribed collisions", text)
        rows = [line.split(" | ") for line in text.splitlines() if line.startswith("1/")]
        self.assertEqual([int(r[4]) for r in rows], [4864, 2481, 1707, 1294, 4591, 2340, 1601, 1230])
        walks = re.findall(r"mixed projective \((\d+), (\d+), .*?\) \((\d+),", text)
        self.assertEqual([int(r[0]) for r in walks], [2862, 1439, 992, 795, 2688, 1355, 954, 757])
        self.assertEqual([int(r[2]) for r in walks], [2710, 1371, 961, 755, 2550, 1291, 905, 723])
        for row, (bits, length, _) in zip(rows, walks, strict=True):
            self.assertLess(int(bits), int(row[4]))
            self.assertLessEqual(10 * int(length), 11 * int(row[1]))

    def test_named_list_ledger(self):
        text = SURVEY.with_suffix(".md").read_text(encoding="utf8")
        prize = (SURVEY.parent.parent / "full-prize-review.md").read_text(encoding="utf8")
        for a, b in [(324049861, 324049861), (555064642, 555064643),
                     (714302915, 714302915), (823352013, 823352014)]:
            self.assertIn(f"| {a+1:,} | {b+1:,} |", text)
            self.assertRegex(prize, f"{a+1:,}–[0-9,]+ [|] {b+1:,}–")
        self.assertIn("714,302,916–918,552,532", prize)
        self.assertIn("714,302,916–918,552,563", prize)

    def test_mca_covered_hit_credits(self):
        for rate, intervals, heads, tight, line in [
            ("2", 5270, 750, 2147480933, "with credit 2147477790 without 2162201397"),
            ("4", 9450, 699, 2147483288, "with credit 2147483288 without 2152041997"),
        ]:
            text = self.replay("mca_covered_hits", "--rate", rate, "--local-only")
            self.assertIn(f"surviving intervals {intervals} head cases {heads}", text)
            self.assertIn(f"with credit {tight}", text)
            self.assertIn(line, text)
            self.assertIn("Controls only", text)
            self.assertNotIn("written safety", text)
        for opts in (("--rate", "8"), ("--workers", "0"), ("--local",)):
            self.assertEqual(run_probe("mca_covered_hits", *opts).returncode, 2)
