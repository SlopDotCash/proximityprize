"""Argument validation for the SW1-CTR structured-families probe.

cell/hill/witness handed a composite p, a p with no mu_n, or
out-of-range n/k/a to a bare Engine assert; --max-pairs below 1
sliced the direction family nonsensically; --out outside witness,
--pmin/--pmax/--per outside sweep, and --hill-evals outside hill
were silently ignored; and a witness --out naming the probe source
was only opened after the full cell run, clobbering it.
"""

import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/sw1_ctr_structured_families.py"


class Sw1CtrArguments(unittest.TestCase):
    def assert_refused(self, probe, *args):
        result = subprocess.run([sys.executable, str(probe), *args],
                                capture_output=True, text=True, timeout=60, cwd=probe.parent)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_or_ignored_arguments_refused_before_running(self):
        with tempfile.TemporaryDirectory() as folder:
            folder = Path(folder)
            probe = folder / PROBE.name
            shutil.copy(PROBE, probe)
            original = probe.read_text()
            (folder / "sw1_ctr_witness_16_65537.txt").symlink_to(probe)
            (folder / "alias").symlink_to(folder)
            for args in [
                    ("witness",),
                    ("witness", "--out", ""),
                    ("witness", "--out", str(folder / "alias" / probe.name)),
                    ("sweep", "--k", "8", "--a", "7"),
                    ("sweep", "--pmax", "29"),
                    ("sweep", "--p", "17"),
                    ("selftest", "--n", "16"),
                    ("cell", "--p", "15"),
                    ("cell", "--p", "263"),
                    ("cell", "--k", "0"),
                    ("cell", "--a", "17"),
                    ("cell", "--max-pairs", "0"),
                    ("hill", "--hill-evals", "0"),
                    ("cell", "--out", str(folder / "x.txt")),
                    ("sweep", "--out", str(folder / "x.txt")),
                    ("cell", "--per", "1"),
                    ("cell", "--hill-evals", "10"),
                    ("witness", "--out", str(probe)),
                    ("witness", "--out", str(folder / "missing" / "x.txt")),
            ]:
                with self.subTest(args=args):
                    self.assert_refused(probe, *args)
            self.assertEqual(probe.read_text(), original)

    def test_abbreviated_long_options_refused(self):
        # argparse accepts unambiguous long-option prefixes by
        # default, so --se/--ma/--o silently meant
        # --seed/--max-pairs/--out; only full spellings are
        # documented and they must be spelled out.
        for args in [
                ("cell", "--se", "7"),
                ("cell", "--ma", "3"),
                ("hill", "--hill-e", "10"),
                ("witness", "--o", "x.txt"),
                ("sweep", "--pma", "20"),
        ]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60,
                    cwd=PROBE.parent)
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertIn("unrecognized arguments", result.stderr)
                self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
