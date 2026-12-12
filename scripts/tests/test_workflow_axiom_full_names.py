"""Workflow axiom audits must compare fully qualified declaration names.

The multiline-rank and six-error audits reduced each reported name to its
last component (`name.rsplit('.', 1)[1]`) before comparing with the
expected set, so a namesake in a sub-namespace
(`...IncidenceDependencyArithmetic.Sub.coordinate_count_bound`) satisfied
the audit while the actual declaration was never reported.
"""

from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
FRONTIER = "ArkLib/Research/ProximityGap/Frontier"

CASES = [
    (".github/workflows/multiline-rank-kernel.yml", "multiline-axioms.log",
     "_IncidenceDependencyArithmetic"),
    (".github/workflows/six-error-support-multiplicity.yml",
     "six-error-axioms.log", "_SixErrorRankSupportMultiplicity"),
]


def printed_names(source: str) -> list:
    text = (ROOT / FRONTIER / f"{source}.lean").read_text(encoding="utf-8")
    return re.findall(r"^#print axioms (\S+)$", text, re.M)


def extract_audit(workflow: str, log_name: str) -> str:
    lines = (ROOT / workflow).read_text(encoding="utf-8").splitlines()
    programs, current = [], None
    for line in lines:
        if current is None:
            if "python3 - <<'PY'" in line:
                current = []
            continue
        if line.strip() == "PY":
            programs.append("\n".join(current))
            current = None
            continue
        current.append(line[10:] if line.startswith("          ") else line)
    matches = [p for p in programs if log_name in p]
    assert len(matches) == 1, (workflow, log_name, len(matches))
    return matches[0]


def report(name: str) -> str:
    return f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"


class FullNameAuditTest(unittest.TestCase):
    def run_audit(self, workflow, log_name, names) -> int:
        program = extract_audit(workflow, log_name)
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, log_name).write_text(
                "\n".join(map(report, names)) + "\n", encoding="utf-8")
            return subprocess.run(
                [sys.executable, "-"], input=program, cwd=tmp,
                capture_output=True, text=True).returncode

    def test_exact_reports_pass(self):
        for workflow, log_name, source in CASES:
            with self.subTest(workflow=workflow):
                self.assertEqual(
                    self.run_audit(workflow, log_name, printed_names(source)), 0)

    def test_subnamespace_namesake_does_not_satisfy_audit(self):
        for workflow, log_name, source in CASES:
            with self.subTest(workflow=workflow):
                names = printed_names(source)
                # Same count, same last components, wrong declarations:
                # insert a sub-namespace before each final component.
                namesakes = [
                    name.rsplit(".", 1)[0] + ".Sub." + name.rsplit(".", 1)[1]
                    for name in names
                ]
                self.assertNotEqual(
                    self.run_audit(workflow, log_name, namesakes), 0)


if __name__ == "__main__":
    unittest.main()
