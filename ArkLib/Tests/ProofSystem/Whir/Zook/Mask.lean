import Lean.Util.CollectAxioms
import ArkLib.Extensions.ProofSystem.Whir.Zook.Mask

/-!
# Row masks in a right module

Use matrix units to distinguish the two multiplication orders. Even with
one message entry, one variable and two powers, an arbitrary semiring
does not give the commutative mask identity.
-/

namespace Whir.Zook

example (σ : Fin 1 → Fin 2 → ℕ) (u : Fin 2) :
    suffixMask σ (k := 0) Fin.elim0 u = σ 0 u := by
  simp [suffixMask]

example {R : Type} [CommSemiring R] (σ : Fin 2 → Fin 2 → R)
    (m : Fin 1 → R) (X : Fin 1 → R) :
    lcMatVec (maskForm R 1 1 3 (X, m)) (suffixMask σ X) 0 =
      maskValue (dₛ := 3) σ m X :=
  maskForm_apply (R := R) (M := R) (k := 1) (dₘ := 1) (dₛ := 3) σ m X

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℕ

private def samples (i e : Fin 2) : Mat :=
  if i = 1 ∧ e = 1 then !![0, 1; 0, 0] else 0

private def point (_ : Fin 1) : Mat := !![0, 0; 1, 0]

private def message (_ : Fin 1) : Mat := 1

-- The two products are distinct matrix units. Compare the first diagonal entry.
example : maskValue (dₛ := 3) samples message point 0 0 = 1 := by
  decide +kernel

example : lcMatVec (maskForm Mat 1 1 3 (point, message)) (suffixMask samples point) 0 0 0 = 0 := by
  decide +kernel

run_cmd do
  for decl in [``maskForm_apply_of_commute, ``maskForm_apply, ``masked_row_eq_iff,
      ``exists_close_iff] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end Whir.Zook
