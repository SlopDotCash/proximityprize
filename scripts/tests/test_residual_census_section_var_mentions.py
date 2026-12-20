"""Section-variable inclusion must read mentions the way Lean resolves them.

`included_section_entries` used `mentions_word`, whose dot rules are tuned
for residual names: a qualifying dot before counts (`Ns.Residual`) and a
dot after rejects (`Residual.foo` is a namespace use).  A section
variable resolves the other way round: `x.spec` is a projection on `x`
(or a qualified constant) and never the variable, while `spec.n` is a
projection on the variable itself and does reference it.  So a variable
mentioned only through a projection (`FooResidual spec.n`,
`pSpec.challenges`) was not included, an instance variable depending on
it through a projection (`[Good spec.n]`) looked dependency-free and was
always included, and `other.spec` credited the variable with a mention
it never had.
"""

from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import residual_census
from residual_census import included_section_entries


def census(source: str):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "ArkLib").mkdir()
        (root / "ArkLib" / "A.lean").write_text(source, encoding="utf-8")
        decls, residuals, _near = residual_census.collect(root)
        residual_census.find_providers(decls, residuals)
        return residuals


SPEC = {"opener": "(", "name": "spec", "type": "Spec"}
GOOD_INST = {"opener": "[", "name": None, "type": "Good spec.n"}


def decl(result: str, variables, kind: str = "theorem", body: str = ""):
    return {
        "kind": kind,
        "binders": "",
        "result": result,
        "body": body,
        "section_vars": variables,
        "includes": [],
        "omit_names": [],
        "omit_types": [],
    }


def names(entries):
    return [(e["opener"], e["name"]) for e in entries]


class SectionVarMentions(unittest.TestCase):
    def test_projection_on_the_variable_includes_it(self):
        self.assertEqual(
            names(included_section_entries(decl("FooResidual spec.n", [SPEC]))),
            [("(", "spec")],
        )

    def test_projection_on_another_term_does_not(self):
        self.assertEqual(
            included_section_entries(decl("FooResidual other.spec", [SPEC])),
            [],
        )

    def test_qualified_constant_does_not(self):
        self.assertEqual(
            included_section_entries(decl("Ns.spec", [SPEC])),
            [],
        )

    def test_bare_mention_control(self):
        self.assertEqual(
            names(included_section_entries(decl("FooResidual spec", [SPEC]))),
            [("(", "spec")],
        )

    def test_longer_name_control(self):
        self.assertEqual(
            included_section_entries(decl("FooResidual spec2", [SPEC])),
            [],
        )

    def test_instance_dependency_through_projection_excludes(self):
        self.assertEqual(
            included_section_entries(decl("FooResidual 3", [SPEC, GOOD_INST])),
            [],
        )

    def test_instance_dependency_through_projection_includes(self):
        self.assertEqual(
            names(
                included_section_entries(
                    decl("FooResidual spec.n", [SPEC, GOOD_INST])
                )
            ),
            [("(", "spec"), ("[", None)],
        )

    def test_dependency_chain_through_projection(self):
        h = {"opener": "(", "name": "h", "type": "spec.n = 3"}
        self.assertEqual(
            names(included_section_entries(decl("FooResidual h", [SPEC, h]))),
            [("(", "spec"), ("(", "h")],
        )

    def test_def_body_projection_includes(self):
        self.assertEqual(
            names(
                included_section_entries(
                    decl("Nat", [SPEC], kind="def", body="spec.n + 1")
                )
            ),
            [("(", "spec")],
        )


class SectionVarProvider(unittest.TestCase):
    def test_unmentioned_instance_variable_does_not_block(self):
        residuals = census(
            "def FooResidual : Prop := True\n"
            "structure Spec where n : Nat\n"
            "class Good (n : Nat) : Prop\n"
            "section\n"
            "variable (spec : Spec) [Good spec.n]\n"
            "theorem foo : FooResidual := trivial\n"
            "end\n"
        )
        self.assertEqual(residuals[0]["status"], "discharged")


if __name__ == "__main__":
    unittest.main()
