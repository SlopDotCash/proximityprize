"""Regression tests: near-duplicate docstrings missed by anchor bucketing.

Declarations were bucketed only by their three longest docstring words,
so two long docstrings whose longest words happen to differ were never
compared -- even at 0.94 Jaccard similarity the report showed 0 pairs.
"""
import random
import sys
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS / "kb"))

import find_dedup_candidates as dedup


def catalog(docs):
    files = {}
    for index, doc in enumerate(docs):
        files[f"f{index}.lean"] = {"declarations": [{
            "short_name": f"decl{index}", "name": f"N{index}.decl{index}",
            "kind": "theorem", "namespace": f"N{index}", "line": 1,
            "doc": doc,
        }]}
    return {"files": files, "stats": {}}


class DedupDocAnchorMissTests(unittest.TestCase):
    def test_long_docstrings_with_distinct_longest_words_are_compared(self):
        shared = [f"shared{i:03d}word" for i in range(92)]
        doc_a = " ".join(shared + ["aaaaaaaaaaaaaaa1", "bbbbbbbbbbbbbbb2",
                                   "ccccccccccccccc3"])
        doc_b = " ".join(shared + ["ddddddddddddddd4", "eeeeeeeeeeeeeee5",
                                   "fffffffffffffff6"])
        words_a, words_b = dedup._doc_words(doc_a), dedup._doc_words(doc_b)
        self.assertGreaterEqual(dedup._jaccard(words_a, words_b), 0.85)
        report = "\n".join(dedup.render_doc_similarity_report(
            catalog([doc_a, doc_b]), 0.85))
        self.assertIn("1 cross-file pairs", report)

    def test_matches_brute_force_on_random_docstrings(self):
        rng = random.Random(20261212)
        vocab = [f"word{i:03d}term" for i in range(120)]
        docs = []
        for _ in range(40):
            base = rng.sample(vocab, 60)
            docs.append(" ".join(base))
            mutated = base[:]
            for _ in range(rng.randrange(0, 8)):
                mutated[rng.randrange(len(mutated))] = rng.choice(vocab)
            docs.append(" ".join(mutated))
        for threshold in (0.5, 0.85):
            report = "\n".join(dedup.render_doc_similarity_report(
                catalog(docs), threshold))
            word_sets = [dedup._doc_words(doc) for doc in docs]
            expected = sum(
                1 for i, a in enumerate(word_sets)
                for b in word_sets[i + 1:]
                if dedup._jaccard(a, b) >= threshold)
            self.assertIn(f"{expected} cross-file pairs", report,
                          f"threshold {threshold}")

    def test_threshold_outside_unit_interval_is_refused(self):
        docs = ["alpha bravo charlie delta echo foxtrot",
                "golf hotel india juliet kilo lima"]
        for threshold in (0, -0.5, 1.5, float("nan"), float("inf"),
                          float("-inf")):
            with self.assertRaisesRegex(ValueError, r"\(0, 1\]"):
                dedup.render_doc_similarity_report(catalog(docs), threshold)

    def test_cli_rejects_bad_threshold_with_clear_error(self):
        for text in ("0", "nan", "inf"):
            with self.assertRaises(dedup.argparse.ArgumentTypeError):
                dedup._doc_threshold_arg(text)
        self.assertEqual(dedup._doc_threshold_arg("1"), 1.0)


if __name__ == "__main__":
    unittest.main()
