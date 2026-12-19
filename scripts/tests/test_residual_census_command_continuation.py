"""A `variable` binder may finish in column 0 inside its brackets.

Lean requires each new `variable`/`include`/`omit` item to start past
the command's column (`checkColGt`), but binder interiors are parsed
with `withoutPosition`, so `variable (h :` followed by `False)` in
column 0 is one command. `command_text` ended the command at that
line anyway, dropping the section variable: a provider including the
empty-typed variable then read as unconditional and discharged its
residual. A lone `in` line (the trailing one-shot combinator, also
without a column check) likewise belongs to the command, so the
variable stays scoped to the next declaration instead of leaking
into the section frame.
"""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import residual_census as rc


def census_status(source: str) -> tuple[str, str]:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "ArkLib").mkdir()
        (root / "ArkLib" / "Probe.lean").write_text(source, encoding="utf-8")
        decls, residuals, _near = rc.collect(root)
        rc.find_providers(decls, residuals)
    assert len(residuals) == 1, residuals
    providers = residuals[0]["providers"]
    return residuals[0]["status"], providers[0]["verdict"] if providers else ""


class ResidualCommandContinuationTest(unittest.TestCase):
    def test_column0_line_inside_binder_continues(self):
        self.assertEqual(
            rc.command_text(["variable (h :\n", "False)\n", "theorem x\n"],
                            0, "(h :"),
            ("(h : False)", 1))
        self.assertEqual(
            rc.command_text(["variable (h : False\n", ")\n", "theorem x\n"],
                            0, "(h : False"),
            ("(h : False )", 1))
        self.assertEqual(
            rc.command_text(["variable (h :\n", "\n", "False)\n", "theorem x\n"],
                            0, "(h :"),
            ("(h : False)", 2))
        # The `(` inside the quoted binder name is not a bracket, so the
        # command still ends once the real binder closes.
        self.assertEqual(
            rc.command_text(["variable («(» :\n", "False)\n", "theorem x\n"],
                            0, "(«(» :"),
            ("(«(» : False)", 1))

    def test_column0_binder_after_close_stays_out(self):
        # A new binder at the command's column fails Lean's `checkColGt`,
        # so it is not a continuation.
        self.assertEqual(
            rc.command_text(["variable (h : False)\n", "(g : Nat)\n"],
                            0, "(h : False)"),
            ("(h : False)", 0))
        self.assertEqual(
            rc.command_text(["variable (h : False)\n", "theorem x\n"],
                            0, "(h : False)"),
            ("(h : False)", 0))
        self.assertEqual(
            rc.command_text(["variable (h :\n", "  False)\n", "theorem x\n"],
                            0, "(h :"),
            ("(h :   False)", 1))

    def test_lone_in_line_keeps_one_shot_scope(self):
        body, last = rc.command_text(
            ["variable (h : False)\n", "in\n", "theorem x\n"], 0, "(h : False)")
        self.assertEqual((body, last), ("(h : False) in", 1))
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = root / "Probe.lean"
            path.write_text(
                "section\n\nvariable (h : False)\nin\n"
                "theorem t1 : True := trivial\n\n"
                "theorem t2 : True := trivial\n\nend\n",
                encoding="utf-8")
            decls = rc.parse_file(path, root)
        by_name = {d["name"]: d for d in decls}
        self.assertEqual([e["name"] for e in by_name["t1"]["section_vars"]], ["h"])
        self.assertEqual(by_name["t2"]["section_vars"], [])

    def test_split_variable_does_not_discharge(self):
        status, verdict = census_status(
            "def FooResidual : Prop := True\n\nsection\n\n"
            "variable (h :\nFalse)\n\ninclude h\n\n"
            "theorem fooProvider : FooResidual := h.elim\n\nend\n")
        self.assertEqual(status, "open")
        self.assertEqual(verdict, "conditional")

    def test_plain_variable_controls(self):
        status, verdict = census_status(
            "def FooResidual : Prop := True\n\nsection\n\n"
            "variable (h : False)\n\ninclude h\n\n"
            "theorem fooProvider : FooResidual := h.elim\n\nend\n")
        self.assertEqual((status, verdict), ("open", "conditional"))
        status, verdict = census_status(
            "def FooResidual : Prop := True\n\nsection\n\n"
            "variable (h :\n  False)\n\ninclude h\n\n"
            "theorem fooProvider : FooResidual := h.elim\n\nend\n")
        self.assertEqual((status, verdict), ("open", "conditional"))


if __name__ == "__main__":
    unittest.main()
