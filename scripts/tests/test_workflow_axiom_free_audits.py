"""Workflow axiom audits must accept a genuinely axiom-free declaration.

Lean prints ``'name' does not depend on any axioms`` when a declaration
depends on no axioms at all.  The sibling audits in these workflows already
match that form; the four audits covered here only matched
``'name' depends on axioms: [...]``, so a proof that sheds its last axiom
failed the audit it should pass cleanest.  They also accepted a duplicated
report for one declaration (set/search based checks never counted reports).
"""

from __future__ import annotations

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

AUDITS = [
    (
        ".github/workflows/first-sponsor-udr.yml",
        "udr-axioms.log",
        [
            "ProximityGap.UDRwire.epsMCA_rs_udr_le_full",
            "ProximityGap.FirstSponsorUDRFloor.canonical_epsMCA_quarter_le",
            "ProximityGap.FirstSponsorUDRFloor.quarter_le_canonical_threshold",
        ],
    ),
    (
        ".github/workflows/multiline-rank-kernel.yml",
        "pencil-cycle-axioms.log",
        ["ProximityGap.PencilCycleShortening.pencilCycle_jumps_mem"],
    ),
    (
        ".github/workflows/multiline-rank-kernel.yml",
        "pencil-tree-axioms.log",
        [
            "ProximityGap.PencilTreeRank.coefficients_mem_of_parent_jumps",
            "ProximityGap.PencilTreeRank.finrank_coefficients_le",
            "ProximityGap.PencilTreeRank.span_coefficient_differences_eq_span_jumps",
            "ProximityGap.PencilTreeRank.coefficient_difference_rank_add_distance_le",
        ],
    ),
    (
        ".github/workflows/multiline-rank-kernel.yml",
        "rich-pencil-disjoint-axioms.log",
        [
            "ProximityGap.RichPencilDisjoint.distance_le_twice_radius_of_meeting_rich_pencils",
            "ProximityGap.RichPencilDisjoint.other_heads_eq_of_collinear_triples",
        ],
    ),
]


def extract_audit(workflow: str, log_name: str) -> str:
    """Return the inline ``python3 - <<'PY'`` program that reads ``log_name``."""
    lines = (ROOT / workflow).read_text(encoding="utf-8").splitlines()
    programs: list[str] = []
    current: list[str] | None = None
    for line in lines:
        if current is None:
            if "python3 - <<'PY'" in line:
                current = []
            continue
        stripped = line.strip()
        if stripped == "PY" or line.startswith("      - name:"):
            programs.append("\n".join(current))
            current = None
            continue
        current.append(line[10:] if line.startswith("          ") else line)
    if current is not None:
        programs.append("\n".join(current))
    matches = [program for program in programs if log_name in program]
    if len(matches) != 1:
        raise AssertionError(f"{workflow}: expected one audit reading {log_name}, got {len(matches)}")
    return matches[0]


def report(name: str, axioms: str = "propext, Classical.choice, Quot.sound") -> str:
    return f"'{name}' depends on axioms: [{axioms}]"


class WorkflowAxiomFreeAuditsTest(unittest.TestCase):
    def run_audit(self, workflow: str, log_name: str, log_text: str) -> int:
        program = extract_audit(workflow, log_name)
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, log_name).write_text(log_text, encoding="utf-8")
            proc = subprocess.run(
                [sys.executable, "-"],
                input=program,
                cwd=tmp,
                capture_output=True,
                text=True,
            )
        return proc.returncode

    def test_exact_reports_pass(self) -> None:
        for workflow, log_name, names in AUDITS:
            with self.subTest(log=log_name):
                log = "\n".join(report(name) for name in names) + "\n"
                self.assertEqual(self.run_audit(workflow, log_name, log), 0)

    def test_axiom_free_declaration_passes(self) -> None:
        for workflow, log_name, names in AUDITS:
            with self.subTest(log=log_name):
                lines = [f"'{names[0]}' does not depend on any axioms"]
                lines += [report(name) for name in names[1:]]
                self.assertEqual(self.run_audit(workflow, log_name, "\n".join(lines) + "\n"), 0)

    def test_duplicate_report_rejected(self) -> None:
        for workflow, log_name, names in AUDITS:
            with self.subTest(log=log_name):
                lines = [report(names[0])] + [report(name) for name in names]
                self.assertNotEqual(self.run_audit(workflow, log_name, "\n".join(lines) + "\n"), 0)

    def test_sorry_ax_rejected(self) -> None:
        for workflow, log_name, names in AUDITS:
            with self.subTest(log=log_name):
                lines = [report(names[0], "propext, sorryAx")]
                lines += [report(name) for name in names[1:]]
                self.assertNotEqual(self.run_audit(workflow, log_name, "\n".join(lines) + "\n"), 0)


if __name__ == "__main__":
    unittest.main()
