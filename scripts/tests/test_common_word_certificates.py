"""Quick checks of the common-word examples, away from the checkout root."""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

PROBES = Path(__file__).resolve().parents[1] / "probes"


class CommonWordCertificates(unittest.TestCase):
    def run_script(self, source, *flags):
        with tempfile.TemporaryDirectory() as cwd:
            return subprocess.run(
                [
                    sys.executable,
                    "-B",
                    *flags,
                    "-c",
                    "import sys\nsys.path.insert(0, sys.argv.pop())\n" + source,
                    str(PROBES),
                ],
                cwd=cwd,
                capture_output=True,
                text=True,
                timeout=90,
            )

    def test_saturated_pair_with_common_locators(self):
        result = self.run_script("import probe_saturated_cubic_pair as c\nc.main()")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("deficient 15, sections 5+5+5", result.stdout)
        self.assertEqual(result.stdout.count("labels 15 r,m,b (3, 9, 4)"), 2)
        self.assertIn("labels 7 r,m,b (2, 7, 4)", result.stdout)

    def test_fixed_word_and_shortening(self):
        result = self.run_script(
            "import probe_fixed_word as f\n"
            "f.product_test(8, 2, 97, [11, 7, 7])\n"
            "f.product_test(16, 2, 65537, [79, 59, 45, 37, 35, 35])\n"
            "f.extra_hits()\n"
            "f.interior()\n"
            "f.packed()\n"
            "import probe_common_word_inverse as t\n"
            "t.sparse()\n"
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("[11, 7, 7] actual 7", result.stdout)
        self.assertIn(
            "extra hits: full length 15, compressed length 1 for all 70 markings",
            result.stdout,
        )
        self.assertIn("interior parent and children 3 1 0", result.stdout)
        self.assertIn("good, spurious projections 89 8", result.stdout)
        self.assertIn("old secants, stable count, new secants 4 8 10 10", result.stdout)

    def test_nonjoint_supports_and_joint_only_labels(self):
        result = self.run_script(
            "import probe_locator_annihilator as l\n"
            "p=17\n"
            "x=l.grid(8,p)\n"
            "u=[a*a%p for a in x]\n"
            "v=[a**3%p for a in x]\n"
            "print('labels',len(l.verify(x,u,v,2,3,p)))\n"
            "w=[0]*4+[1]*4\n"
            "print('persistent',list(l.verify(x,[0]*8,w,2,4,p)))\n"
            "print('joint',list(l.verify(x,w,[0]*8,2,4,p)))\n"
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("labels 16\n", result.stdout)
        self.assertIn("persistent [0]\n", result.stdout)
        self.assertIn("joint []\n", result.stdout)

    def test_weighted_labels_and_persistent_fits(self):
        result = self.run_script("import probe_locator_weights as w\nw.main()")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("local weights 300 55 (395, 0, 30, 715)", result.stdout)
        self.assertIn("full capacity 43 84 165", result.stdout)
        self.assertIn("persistent (1285, 0, 2, 1287)", result.stdout)
        self.assertIn("persistent (0, 1285, 2, 1287)", result.stdout)

    def test_pencil_discrepancies_and_rank_drops(self):
        result = self.run_script(
            "import probe_locator_pencil as pencil\n"
            "pencil.controls()\n"
            "pencil.budget_tests()"
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("six-site line 7 (2, 3, 2, 3, 5, 3)", result.stdout)
        self.assertIn("product quotient (2, 3, 1, 3, 6, 3)", result.stdout)
        self.assertIn("prices (1287, 630, 630)", result.stdout)
        self.assertIn("prices (10, 9, 7)", result.stdout)
        self.assertIn("core deduction 2 weight/cap (33, 33)", result.stdout)
        self.assertIn("rank cap 6291456 necessary sum 109", result.stdout)

    def test_fourth_and_fifth_power_obstructions(self):
        result = self.run_script(
            "import probe_mca_taylor_dual as dual\ndual.partitions()"
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("E3 former (1,5) gap -", result.stdout)
        self.assertIn("E3 former (1,1,1,4) at 321877579 -", result.stdout)
        self.assertIn("E2d (1, 1, 1, 4) vertical price gap ", result.stdout)
        self.assertIn("new partition comparisons 182", result.stdout)

    def test_verifiers_require_assertions(self):
        for module in (
            "probe_fixed_word",
            "probe_common_word_inverse",
            "probe_locator_annihilator",
            "probe_opposite_jet_split",
            "probe_locator_weights",
            "probe_locator_pencil",
            "probe_mca_taylor_offcore",
            "probe_mca_taylor_weighted",
            "probe_mca_taylor_dual",
        ):
            with self.subTest(module=module):
                result = self.run_script(
                    f"import runpy\nrunpy.run_module('{module}',run_name='__main__')",
                    "-O",
                )
                self.assertNotEqual(result.returncode, 0)
                # A dependency can reject optimized mode during import.
                self.assertRegex(
                    result.stderr,
                    r"assertions must be enabled|the checks require assertions|[Rr]un with assertions enabled",
                )


if __name__ == "__main__":
    unittest.main()
