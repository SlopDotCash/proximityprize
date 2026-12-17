/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FixedHasseRows
import ArkLib.Research.ProximityGap.Frontier.FixedHasseTranslation
import ArkLib.Research.ProximityGap.Frontier.PlaneCurveReflexivity

/-! # Concrete triangular Hasse rows

Identifies the multivariate translated-coefficient rows of `FixedHasseRows` with
binomial Hasse rows in `FixedHasseTranslation`. Thus the same rows are used for
interpolation independence, local determinant orders, and global degree savings.
-/

set_option autoImplicit false
noncomputable section
open Finset Polynomial
namespace ArkLib.ProximityGap.Frontier.FixedHasseBasis
open FixedHasseTranslation TangentVeronesePacking PlaneCurveReflexivity
variable {K ι : Type*} [Field K] [Fintype ι]

def exp (w : ℕ × ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 w.1 + Finsupp.single 1 w.2

@[simp] theorem exp_apply_zero (w : ℕ × ℕ) : exp w 0 = w.1 := by simp [exp]
@[simp] theorem exp_apply_one (w : ℕ × ℕ) : exp w 1 = w.2 := by simp [exp]
@[simp] theorem order_exp (w : ℕ × ℕ) : FixedHasseRows.order (exp w) = w.1 + w.2 := by
  simp [FixedHasseRows.order, Fin.sum_univ_two]

theorem exp_pair (α : Fin 2 →₀ ℕ) : exp (α 0, α 1) = α := by
  ext i; fin_cases i <;> simp

theorem hasse_monomial (A B : K) (w o : ℕ × ℕ) :
    FixedHasseRows.hasse ![A,B] (exp o) (MvPolynomial.monomial (exp w) 1) =
      jet A B w o := by
  classical
  rw [FixedHasseRows.hasse]
  change (FixedHasseRows.shift ![A, B] (MvPolynomial.monomial (exp w) 1)).coeff
    (Finsupp.single 0 o.1 + Finsupp.single 1 o.2) = _
  rw [← coeff_mv2EquivBiv]
  have he : MvPolynomial.monomial (exp w) (1 : K) =
      MvPolynomial.X 0 ^ w.1 * MvPolynomial.X 1 ^ w.2 := by
    simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype, Fin.prod_univ_two]
  rw [he, map_mul, map_pow, map_pow, FixedHasseRows.shift_X, FixedHasseRows.shift_X]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow, map_add,
    mv2EquivBiv_X0, mv2EquivBiv_X1, mv2EquivBiv_C]
  have hh := coeff_mixed (w.1 + w.2) w o (1 : K) A B
  simpa only [TangentVeronesePacking.monomial, one_pow, map_one, one_mul, mixed, map_add] using hh

/-- Actual binomial jet rows on the triangular two-variable columns are independent. -/
theorem independent (p : ι → K × K) (hp : Function.Injective p) (q : ι → ℕ)
    {s : ℕ} (hs : ∑ i, q i ≤ s + 1)
    (J : Finset (ι × (Fin 2 →₀ ℕ))) (hJ : ∀ u ∈ J, FixedHasseRows.order u.2 < q u.1) :
    LinearIndependent K (fun u : J => fun w : ↥(monomials s) =>
      jet (p u.val.1).1 (p u.val.1).2 w.val (u.val.2 0, u.val.2 1)) := by
  classical
  let pp (i : ι) : Fin 2 → K := ![(p i).1,(p i).2]
  have hi : Function.Injective pp := by
    intro i j hij
    apply hp; apply Prod.ext
    · exact congrFun hij 0
    · exact congrFun hij 1
  have hh := FixedHasseRows.rows_linearIndependent pp hi q hs J hJ
  rw [Fintype.linearIndependent_iff] at hh ⊢
  intro c hc
  apply hh c
  funext α
  have hα : α.val 0 + α.val 1 ≤ s := by
    simpa [FixedHasseRows.order, Fin.sum_univ_two] using α.property
  have hm : (α.val 0, α.val 1) ∈ monomials s := by
    simp only [monomials, mem_filter, mem_product, mem_range]; omega
  have h := congrFun hc ⟨(α.val 0, α.val 1), hm⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
  convert h using 1
  apply sum_congr rfl
  intro u _
  congr 1
  change FixedHasseRows.hasse (pp u.val.1) u.val.2 (MvPolynomial.monomial α.val 1) = _
  simpa only [exp_pair] using hasse_monomial (p u.val.1).1 (p u.val.1).2
    (α.val 0, α.val 1) (u.val.2 0, u.val.2 1)

/-- Indexed version, suitable for inserting the jets into a square determinant. -/
theorem indexed_independent {τ : Type*} [Finite τ]
    (p : ι → K × K) (hp : Function.Injective p) (q : ι → ℕ)
    {s : ℕ} (hs : ∑ i, q i ≤ s + 1) (head : τ → ι) (o : τ → ℕ × ℕ)
    (hinj : Function.Injective (fun i => (head i, o i)))
    (ho : ∀ i, (o i).1 + (o i).2 < q (head i)) :
    LinearIndependent K (fun i : τ => fun w : ↥(monomials s) =>
      jet (p (head i)).1 (p (head i)).2 w.val (o i)) := by
  classical
  let _ := Fintype.ofFinite τ
  let key (i : τ) := (head i, exp (o i))
  let J := univ.image key
  have hkey : Function.Injective key := by
    intro i j h
    apply hinj
    apply Prod.ext
    · simpa only [key] using congrArg (fun x : ι × (Fin 2 →₀ ℕ) => x.1) h
    · apply Prod.ext
      · simpa only [key, exp_apply_zero] using congrArg (fun x => x.2 0) h
      · simpa only [key, exp_apply_one] using congrArg (fun x => x.2 1) h
  have hh := independent p hp q hs J (by
    intro u hu
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    simpa [key] using ho i)
  let lift (i : τ) : J := ⟨key i, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
  have hlift : Function.Injective lift := fun i j h => hkey (congrArg Subtype.val h)
  simpa only [Function.comp_def, lift, key, exp_apply_zero, exp_apply_one, Prod.mk.eta]
    using hh.comp lift hlift

#print axioms indexed_independent
#print axioms hasse_monomial
#print axioms independent
end ArkLib.ProximityGap.Frontier.FixedHasseBasis
