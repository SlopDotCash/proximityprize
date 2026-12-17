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

    def test_verifiers_require_assertions(self):
        for module in (
            "probe_fixed_word",
            "probe_common_word_inverse",
            "probe_locator_annihilator",
            "probe_opposite_jet_split",
        ):
            with self.subTest(module=module):
                result = self.run_script(
                    f"import runpy\nrunpy.run_module('{module}',run_name='__main__')",
                    "-O",
                )
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("assertions must be enabled", result.stderr)


if __name__ == "__main__":
    unittest.main()
