/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (c58c040c3d40a1dc3fd637c6a05e60adef321906).
-/
import ArkLib.Extensions.Commitments.Functional.Akita.TraceEvaluation

/-!
# Evaluating a packed opening over the field of order five

At packing point one the message $X = ψ(0,1)$ evaluates to one. A zero claim
weight makes the target zero for the same authenticated opening. In the padded
table the selected coordinate has index $1 + 2(0 + 2·2) = 9$. Index 13 lies in
the absent fourth block.

In degree four, $u = Y - Y^3$ has $u^2 = 2$. At packing point $u$, the
message $uY^2 = ψ(0,u)$ evaluates to two.

Parts of this file were produced with OpenAI Codex.
-/

open Akita Akita.FoldShape ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus
open VanishingCheck.DigitRange CompPoly

namespace ArkLibTest.TraceEvaluation

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev R := PrimePowTwoRing 5 1
private def X : R := Xpow (primePowTwoModulus 5 1) 1

private abbrev F : FoldShape where
  source := ⟨⟨1, 1, 1, 1, 1, 1, 1, by decide, by decide⟩, 1, 1, 4, 4, .b4, 1⟩
  degree := 1
  rank := 1
  le := by decide

private def scalar (n : ℕ) : F.TraceScalar 5 0 := ⟨(n : R), by simp⟩

private def atPack (t : ℕ) : F.TracePoint 5 0 :=
  ⟨by decide, by decide, 0, 0, rfl, by decide, #v[scalar t], #v[], #v[]⟩

private abbrev pt := atPack 1

private def st : F.Commitments 5 := ⟨fun _ _ _ ↦ 1, fun _ _ ↦ X, fun _ ↦ X⟩

private def x : F.Opening 5 where
  src := ⟨fun _ _ _ ↦ X, fun _ _ _ ↦ X⟩
  factors := fun _ _ ↦ 1
  digits := fun _ ↦ X

private theorem observe_X : pt.observe X = 1 :=
  (pt.trace_eq_iff X 1).mp (by decide +kernel)

private theorem valid : x.Weak st (pt.evaluation (fun _ ↦ 1) 1) 1 1 := by
  refine ⟨⟨⟨by decide +kernel, by decide +kernel, ?_⟩,
    ⟨fun _ _ ↦ isUnit_one, by decide +kernel, by decide +kernel⟩,
    ⟨?_, ?_⟩⟩, by decide +kernel, ?_⟩
  · intro p i j l
    apply (residual_eq_zero_iff _ _).mp
    revert p i j l
    decide +kernel
  · change (show PolyMatrix R 1 1 from st.matrix .opening) *ᵥ x.digits = st.v
    decide +kernel
  · intro j l
    apply (residual_eq_zero_iff _ _).mp
    revert j l
    decide +kernel
  · have h : x.evaluation 0 0 = X := by decide +kernel
    have hb : pt.blockWeights 0 = 1 := by decide +kernel
    simp only [Evaluation.scalar, TracePoint.evaluation, dot_eq_sum, Fintype.sum_unique, one_mul]
    change pt.blockWeights 0 * pt.observe (x.evaluation 0 0) = 1
    rw [hb, one_mul, h, observe_X]

private theorem eval_X : (pt.decode (x.src.message 0)).eval pt.point = 1 := by
  have h := valid.trace_eq
  rw [dot_eq_sum, Fintype.sum_unique, one_mul] at h
  exact h

example : ¬ x.Weak st (pt.evaluation (fun _ ↦ 1) 0) 1 1 := by
  intro h
  have he := h.trace_eq
  rw [dot_eq_sum, Fintype.sum_unique, one_mul] at he
  exact (show (1 : F.TraceScalar 5 0) ≠ 0 by decide +kernel) (eval_X.symm.trans he)

example : x.Weak st (pt.evaluation (fun _ ↦ 0) 0) 1 1 := by
  rw [Opening.weak_iff_trace]
  exact ⟨valid.toAuthenticates, valid.partials, by simp [dot_eq_sum]⟩

private abbrev G : FoldShape :=
  { F with source := { F.source with layout.blocks := 3, entries := 2 } }

private def padded : G.TracePoint 5 0 :=
  ⟨by decide, by decide, 1, 2, rfl, by decide, #v[scalar 1], #v[scalar 0], #v[scalar 0, scalar 1]⟩

private def msg : Fin 3 → PolyVec R 2 := fun i j ↦ if i = 2 ∧ j = 0 then X else 0

example : (padded.decode msg).get 9 = 1 := by
  have h := padded.decode_get msg 2 0 (1 : Fin 2)
  have hv : (psiLinearEquiv 5 1 0 padded.h2 padded.hk).symm X = ![0, 1] := by
    rw [LinearEquiv.symm_apply_eq]
    decide +kernel
  exact h.trans (congrFun hv (1 : Fin 2))

example : (padded.decode msg).get 13 = 0 :=
  padded.decode_padding msg 3 1 (by decide)

example : (padded.decode msg).eval padded.point = 1 := by
  have hb : padded.blockWeights = ![0, 0, 1] := by
    funext i
    fin_cases i <;> decide +kernel
  have hx : dot padded.positionWeights (msg 2) = X := by decide +kernel
  have ho : padded.observe X = 1 := (padded.trace_eq_iff X 1).mp (by decide +kernel)
  rw [← padded.row_eq_eval, hb, dot_eq_sum, Fin.sum_univ_three]
  simp [hx, ho]

example : scaledTrace 1 0 X X = 2 := by decide +kernel
example : scaledTrace 1 0 1 X = 0 := by decide +kernel

private def Y : PrimePowTwoRing 5 2 := Xpow (primePowTwoModulus 5 2) 1

example : scaledTrace 2 1 ((Y - Y ^ 3) * Y ^ 2) (Y ^ 2) = 2 * (Y - Y ^ 3) := by decide +kernel

private abbrev four : FoldShape where
  source := ⟨⟨1, 1, 1, 1, 1, 2, 2, by decide, by decide⟩, 1, 1, 4, 4, .b4, 1⟩
  degree := 2
  rank := 1
  le := by decide

private def offCube : four.TracePoint 5 0 :=
  ⟨by decide, by decide, 0, 0, rfl, by decide, #v[⟨2, by simp⟩, ⟨3, by simp⟩], #v[], #v[]⟩

private def u : four.TraceScalar 5 1 :=
  ⟨Y - Y ^ 3, by rw [mem_fixedSubring_iff]; decide +kernel⟩

private def quadratic : four.TracePoint 5 1 :=
  ⟨by decide, by decide, 0, 0, rfl, by decide, #v[u], #v[], #v[]⟩

private def packed : PrimePowTwoRing 5 2 := u.val * Y ^ 2

example : (quadratic.decode (fun _ _ ↦ packed)).get 1 = u := by
  have h := quadratic.decode_get (fun _ _ ↦ packed) 0 0 (1 : Fin 2)
  have hv : (psiLinearEquiv 5 2 1 quadratic.h2 quadratic.hk).symm packed = ![0, u] := by
    rw [LinearEquiv.symm_apply_eq]
    decide +kernel
  exact h.trans (congrFun hv (1 : Fin 2))

private def checkRuntime : IO Unit := do
  for t in [:5] do
    let ev := (atPack t).evaluation (fun _ ↦ scalar 1) (scalar 0)
    for a in [:5] do
      for b in [:5] do
        let z : R := a + b * X
        let expected : R := (1 - (t : R)) * a + (t : R) * b
        unless (ev.observe z).val == expected do
          throw <| IO.userError s!"wrong trace for {a} + {b}X at {t}"
  unless (offCube.observe Y).val == (1 : PrimePowTwoRing 5 2) do
    throw <| IO.userError "the weight of X at (2,3) should be 2 times (1 - 3) modulo five"
  let ext := quadratic.decode fun _ _ ↦ packed
  unless (quadratic.observe packed).val == 2 && (ext.get 1).val == u.val do
    throw <| IO.userError "wrong evaluation or decoded coordinate over the quadratic extension"
  let table := padded.decode msg
  unless (table.get 9).val == (1 : R) && (table.get 13).val == (0 : R) do
    throw <| IO.userError "wrong packed index or nonzero padding"

end ArkLibTest.TraceEvaluation

/-- Check the trace on base and extension scalars and the layout of a padded table. -/
def main : IO Unit := ArkLibTest.TraceEvaluation.checkRuntime

#eval ArkLibTest.TraceEvaluation.checkRuntime
