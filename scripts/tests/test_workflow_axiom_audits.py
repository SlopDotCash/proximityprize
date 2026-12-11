#!/usr/bin/env python3
"""Workflow axiom audits must name every declaration they claim to audit.

Counting ``depends on axioms`` reports is not enough: duplicating one
``#print axioms`` line while dropping another keeps the count (and the
printed "N declarations axiom-clean" claim) while one declaration is never
audited.  These tests extract each workflow's inline audit program and run
it against synthetic Lean logs built from the ``#print axioms`` lines in
the audited sources.
"""

from pathlib import Path
import re
import subprocess
import sys
import tempfile
import textwrap
import unittest

REPO = Path(__file__).resolve().parents[2]
FRONTIER = "ArkLib/Research/ProximityGap/Frontier"

# workflow -> (axiom log the audit reads, Lean sources whose #print axioms
# lines feed that log, in workflow order)
CASES = {
    "incidence-research.yml": (
        "incidence-axioms.log",
        ["_IncidenceTripleMass", "_IncidenceAffineLines",
         "_IncidenceCanonicalTriples"],
    ),
    "sponsor-finite.yml": (
        "incidence-axioms.log",
        ["_IncidenceFullScaleCores", "_IncidenceWeightedTriples",
         "_IncidenceCanonicalWeighted", "_IncidenceExteriorLineCap",
         "_IncidenceCanonicalExterior", "_IncidenceConstantLineCap",
         "_IncidenceCanonicalConstant"],
    ),
    "sponsor-weighted.yml": (
        "weighted-axioms.log",
        ["_IncidenceWeightedTriples", "_IncidenceExteriorLineCap",
         "_IncidenceConstantLineCap"],
    ),
}


def printed_names(sources):
    names = []
    for source in sources:
        text = (REPO / FRONTIER / f"{source}.lean").read_text(encoding="utf-8")
        names.extend(re.findall(r"^#print axioms (\S+)$", text, re.M))
    return names


def audit_program(workflow):
    lines = (REPO / ".github/workflows" / workflow).read_text(
        encoding="utf-8").splitlines()
    starts = [i for i, line in enumerate(lines)
              if line.strip() == "python3 - <<'PY'"]
    if len(starts) != 1:
        raise AssertionError(
            f"{workflow}: expected one inline audit program, found {len(starts)}")
    start = starts[0]
    end = next(i for i in range(start + 1, len(lines))
               if lines[i].strip() == "PY")
    return textwrap.dedent("\n".join(lines[start + 1:end]))


def run_audit(workflow, log_text):
    log_name, _ = CASES[workflow]
    with tempfile.TemporaryDirectory() as directory:
        (Path(directory) / log_name).write_text(log_text, encoding="utf-8")
        return subprocess.run(
            [sys.executable, "-c", audit_program(workflow)],
            cwd=directory, capture_output=True, text=True)


def report(name, axioms="[propext, Classical.choice, Quot.sound]"):
    if axioms is None:
        return f"'{name}' does not depend on any axioms"
    return f"'{name}' depends on axioms: {axioms}"


class WorkflowAxiomAuditTests(unittest.TestCase):
    def test_exact_reports_pass(self):
        for workflow, (_, sources) in CASES.items():
            with self.subTest(workflow=workflow):
                names = printed_names(sources)
                self.assertEqual(len(names), len(set(names)))
                result = run_audit(workflow, "\n".join(map(report, names)))
                self.assertEqual(result.returncode, 0, result.stderr)

    def test_duplicated_report_cannot_cover_a_missing_declaration(self):
        for workflow, (_, sources) in CASES.items():
            with self.subTest(workflow=workflow):
                names = printed_names(sources)
                # Same report count, but the last declaration is never
                # audited: the first report appears twice instead.
                log = "\n".join(map(report, [names[0]] + names[:-1]))
                result = run_audit(workflow, log)
                self.assertNotEqual(result.returncode, 0,
                                    "duplicate report passed the audit")

    def test_axiom_free_declaration_passes(self):
        for workflow, (_, sources) in CASES.items():
            with self.subTest(workflow=workflow):
                names = printed_names(sources)
                log = "\n".join([report(names[0], None)]
                                + [report(name) for name in names[1:]])
                result = run_audit(workflow, log)
                self.assertEqual(result.returncode, 0, result.stderr)

    def test_sorry_axiom_fails(self):
        for workflow, (_, sources) in CASES.items():
            with self.subTest(workflow=workflow):
                names = printed_names(sources)
                log = "\n".join([report(names[0], "[sorryAx]")]
                                + [report(name) for name in names[1:]])
                result = run_audit(workflow, log)
                self.assertNotEqual(result.returncode, 0)


if __name__ == "__main__":
    unittest.main()
