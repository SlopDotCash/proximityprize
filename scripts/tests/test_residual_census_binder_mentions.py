"""Binder mentions in a residual result follow local-variable dot rules.

`assess` (and the `extra_explicit_binders` helper) decided whether a
binder is used in the residual result with `mentions_word`, whose dot
rules serve residual names: a dot before counts (`Ns.Residual`) and a
dot after rejects (`Residual.foo` is a namespace use). A binder is a
local variable and resolves the other way round, so both directions
were wrong:

* `FooResidual s.hx` credited the unused hypothesis binder `hx` with a
  use (the projection is on `s`), discharging a conditional provider;
* `FooResidual x.n` / `FooResidual h.1` rejected the genuine use of
  the binder through its own projection, recording it as an extra
  assumption and demoting the provider to conditional.

`argument_names` rescues neither direction: `bare_identifier` reads
`s.hx`/`x.n` as the dotted identifiers `s.hx`/`x.n`, never as the
binder name.
"""
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from residual_census import extra_explicit_binders

SCRIPT = Path(__file__).resolve().parents[1] / "residual_census.py"


def _load_census():
    spec = importlib.util.spec_from_file_location("residual_census", SCRIPT)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


rc = _load_census()

FOO = "def FooResidual (k : Nat) : Prop := True\n"


class ExtraExplicitBinderMentions(unittest.TestCase):
    def test_projection_on_another_term_does_not_discharge(self):
        binders = "(hx : 0 < n) (s : Spec)"
        self.assertEqual(
            extra_explicit_binders(binders, "FooResidual s.hx"), ["hx"]
        )

    def test_qualified_constant_does_not_discharge(self):
        binders = "(hx : 0 < n)"
        self.assertEqual(
            extra_explicit_binders(binders, "FooResidual Ns.hx"), ["hx"]
        )

    def test_projection_on_the_binder_discharges(self):
        binders = "(h : P ∧ Q)"
        self.assertEqual(extra_explicit_binders(binders, "FooResidual h.1"), [])

    def test_projection_chain_on_the_binder_discharges(self):
        binders = "(h : P ∧ Q ∧ R)"
        self.assertEqual(
            extra_explicit_binders(binders, "FooResidual h.2.1"), []
        )

    def test_bare_mention_control(self):
        binders = "(hx : 0 < n)"
        self.assertEqual(extra_explicit_binders(binders, "FooResidual hx"), [])

    def test_longer_name_control(self):
        binders = "(hx : 0 < n)"
        self.assertEqual(
            extra_explicit_binders(binders, "FooResidual hx2"), ["hx"]
        )


class CensusCase(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)

    def row(self, source, name="FooResidual"):
        folder = self.root / "ArkLib"
        folder.mkdir(parents=True, exist_ok=True)
        (folder / "Fixture.lean").write_text(source, encoding="utf-8")
        decls, residuals, _ = rc.collect(self.root)
        rc.find_providers(decls, residuals)
        return {r["name"]: r for r in residuals}[name]

    def provider(self, source, provider):
        matches = [p for p in self.row(source)["providers"] if p["name"] == provider]
        self.assertEqual(len(matches), 1, matches)
        return matches[0]


class BinderMentionCensus(CensusCase):
    def test_projection_on_another_term_keeps_provider_conditional(self):
        src = FOO + (
            "theorem foo_of_unused_hyp (s : Spec) (hx : 0 < s.n) : "
            "FooResidual s.hx := trivial\n"
        )
        p = self.provider(src, "foo_of_unused_hyp")
        self.assertEqual(p["extra_explicit_binders"], ["hx"])
        self.assertEqual(p["verdict"], "conditional")
        self.assertEqual(self.row(src)["status"], "open")

    def test_result_binder_used_through_projection_is_not_extra(self):
        src = FOO + (
            "theorem foo_forall_spec : ∀ (x : Spec), FooResidual x.n := trivial\n"
        )
        p = self.provider(src, "foo_forall_spec")
        self.assertEqual(p["extra_explicit_binders"], [])
        self.assertEqual(p["verdict"], "instance")
        self.assertEqual(self.row(src)["status"], "instance_only")

    def test_proof_binder_used_through_projection_is_not_extra(self):
        src = FOO + (
            "theorem foo_of_and (h : P ∧ Q) : FooResidual h.1 := trivial\n"
        )
        p = self.provider(src, "foo_of_and")
        self.assertEqual(p["extra_explicit_binders"], [])
        self.assertEqual(p["verdict"], "instance")

    def test_bare_argument_control_discharges(self):
        src = FOO + "theorem foo_of_k (k : Nat) : FooResidual k := trivial\n"
        p = self.provider(src, "foo_of_k")
        self.assertEqual(p["extra_explicit_binders"], [])
        self.assertEqual(p["verdict"], "uniform")
        self.assertEqual(self.row(src)["status"], "discharged")


if __name__ == "__main__":
    unittest.main()
