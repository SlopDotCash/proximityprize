"""Mixed-tower probes must exit nonzero when they find violations.

inherit_probe.py printed its violation count and adapted36.py printed its
no-good-completion count, but both then exited 0 either way, so a caller
gating on the exit code read a refuted claim as a pass.
"""
from pathlib import Path
import subprocess
import sys
import textwrap
import unittest

ROOT = Path(__file__).resolve().parents[2]
PROBES = ROOT / "docs/kb/mixed-tower-probes"


def run_mutated(probe, old, new):
    code = textwrap.dedent(
        f"""
        source = open({str(probe)!r}, encoding="utf-8").read()
        assert source.count({old!r}) == 1
        exec(compile(source.replace({old!r}, {new!r}), "probe", "exec"),
             {{"__name__": "probe"}})
        """
    )
    return subprocess.run([sys.executable, "-c", code],
                          capture_output=True, text=True, timeout=600)


class MixedTowerProbeExitCodes(unittest.TestCase):
    def test_inherit_violations_exit_nonzero(self):
        # Force every R-window check to count as a violation.
        result = run_mutated(
            PROBES / "inherit_probe.py",
            "abs(sum(x**e for x in R))>1e-9",
            "abs(sum(x**e for x in R))>=0",
        )
        self.assertIn("violations:", result.stdout)
        self.assertNotEqual(result.returncode, 0, result.stdout)

    def test_adapted36_no_good_exit_nonzero(self):
        # Force every sampled case to count as no-good.
        result = run_mutated(
            PROBES / "adapted36.py",
            "if not any(spec_ok(D+[orb],t) for D in outs):",
            "if True:",
        )
        self.assertIn("no-good-completion:", result.stdout)
        self.assertNotEqual(result.returncode, 0, result.stdout)


if __name__ == "__main__":
    unittest.main()
