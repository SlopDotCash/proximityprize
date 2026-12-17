import Lean.Util.CollectAxioms
import ArkLib.Extensions.ProofSystem.Whir.Zook.Encoding

/-!
# WHIR message and randomness blocks

The product representation allows empty auxiliary and seed blocks.
-/

namespace Whir.Zook

example (x : MessageWithRandomness ℕ 2 0 3 0) :
    ((equivProd ℕ 2 0 3 0).symm ((equivProd ℕ 2 0 3 0) x)).mask = x.mask := rfl

example (x y : MessageWithRandomness ℕ 2 0 3 0) :
    (2 • x + y).main 1 = 2 * x.main 1 + y.main 1 := by
  change 2 • x.main 1 + y.main 1 = _
  rw [smul_eq_mul]

example {C : ModuleCode (Fin 5) ℕ ℕ} (enc : Encoder 2 0 3 0 C)
    (m : Fin 2 → ℕ) (a s : Fin 0 → ℕ) (x y : Fin 3 → ℕ)
    (h : enc ⟨m, a, x, s⟩ = enc ⟨m, a, y, s⟩) : x = y := by
  suffices (x, s) = (y, s) from congrArg Prod.fst this
  exact injective_randomness enc m a h

run_cmd do
  for ax in ← Lean.collectAxioms ``Whir.Zook.injective_randomness do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in randomness injectivity"

end Whir.Zook
