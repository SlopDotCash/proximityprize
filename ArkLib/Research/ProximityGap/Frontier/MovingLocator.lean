/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CubicLocatorLift

/-!
# A common centre with a different monic cofactor on each selected support

The denominator and corrected locators can have any matching excess
degree. Off-grid cofactors allow recovery of each support from its
agreement pattern. This extends the fibre step of `CubicLocatorLift.realize`.
-/

namespace ProximityGap.MovingLocator

open Finset Polynomial CubicLocatorLift

variable {I J F : Type} [Field F]

/-- The numerator loses its leading term. Division saves the denominator degree. -/
theorem quotient_spec {b e : ℕ} (D : F[X]) (hD : D.IsMonicOfDegree e) (hb : 0 < b) (R L : F[X])
    (hR : R.IsMonicOfDegree (b + e)) (hL : L.IsMonicOfDegree (b + e))
    (hd : D ∣ R - L) :
    ((R - L) /ₘ D).natDegree < b ∧
    ∀ u : F, D.eval u ≠ 0 →
      ((R - L) /ₘ D).eval u = (R.eval u - L.eval u) / D.eval u := by
  constructor
  · have := IsMonicOfDegree.natDegree_sub_lt (by omega : b + e ≠ 0) hR hL
    rw [natDegree_divByMonic _ hD.2, hD.1]
    omega
  · intro u hu
    have eq : D * ((R - L) /ₘ D) = R - L := by
      obtain ⟨q, hq⟩ := hd
      rw [hq, mul_divByMonic_cancel_left _ hD.2]
    apply (eq_div_iff hu).mpr
    have he := congrArg (eval u) eq
    simp only [eval_mul, eval_sub] at he
    exact (mul_comm _ _).trans he

/-- Allow a separate monic cofactor for each support. The
ordinary fibres recover the selected set from the evaluation word, and
the exceptional fibre contributes an additional `h-1` common agreements. -/
theorem realize [Fintype I] [Fintype J] [DecidableEq F]
    (D : I × J ↪ F) (a : I ↪ F) (p : I)
    {d e : ℕ} (B : F[X]) (hB : B.IsMonicOfDegree (d + e))
    (ha : ∀ i, i ≠ p → B.eval (a i) ≠ 0)
    {h b : ℕ} (hj : Fintype.card J = h) (hh : 0 < h) (hb : 0 < b)
    (powers : ∀ i j, D (i, j) ^ h = a i)
    (family : Finset (Finset I)) (R : F[X]) (hR : R.IsMonicOfDegree (b + (d + e)))
    (A : Finset I → F[X])
    (data : ∀ S ∈ family, S.card = b + d ∧ p ∉ S ∧ (A S).IsMonicOfDegree e ∧
      (∀ i, i ≠ p → (A S).eval (a i) ≠ 0) ∧ B ∣ R - A S * loc a S) :
    ∃ (w : I × J → F) (P : Finset I → F[X]),
      Set.InjOn (fun S => fun x => (P S).eval (D x)) (family : Set (Finset I)) ∧
      ∀ S ∈ family, (P S).natDegree < b * h ∧
        (b + d) * h + (h - 1) ≤ (univ.filter fun x => (P S).eval (D x) = w x).card := by
  classical
  obtain ⟨Z, _, zc⟩ := exists_subset_card_eq (s := (univ : Finset J))
    (show h - 1 ≤ univ.card by rw [card_univ, hj]; omega)
  let H : F[X] := ∏ j ∈ Z, (X - C (D (p, j)))
  have hH : H.natDegree = h - 1 := by simpa [H] using zc
  have zero (i : I) (j : J) : H.eval (D (i, j)) = 0 ↔ i = p ∧ j ∈ Z := by
    simp [H, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, D.injective.eq_iff, and_comm]
  let q (S : Finset I) := (R - A S * loc a S) /ₘ B
  let P (S : Finset I) := H * (q S).comp (X ^ h)
  let value (i : I) (v : F) := (R.eval (a i) - v) / B.eval (a i)
  let w (x : I × J) := H.eval (D x) * value x.1 0
  have spec (S : Finset I) (hs : S ∈ family) : (q S).natDegree < b ∧
      ∀ i, i ≠ p → (q S).eval (a i) = value i ((A S * loc a S).eval (a i)) := by
    obtain ⟨sz, _, hA, _, hd⟩ := data S hs
    have hL : (loc a S).IsMonicOfDegree (b + d) :=
      ⟨by simpa [loc] using sz, monic_prod_X_sub_C _ _⟩
    have hC : (A S * loc a S).IsMonicOfDegree (b + (d + e)) := by
      refine ⟨?_, hA.2.mul hL.2⟩
      rw [natDegree_mul hA.2.ne_zero hL.2.ne_zero, hA.1, hL.1]
      omega
    have hq := quotient_spec B hB hb R _ hR hC hd
    exact ⟨hq.1, fun i hi => hq.2 _ (ha i hi)⟩
  have ordinary (S : Finset I) (hs : S ∈ family) (i : I) (j : J) (hi : i ≠ p) :
      (P S).eval (D (i, j)) = w (i, j) ↔ i ∈ S := by
    have nz : H.eval (D (i, j)) ≠ 0 := by simp [zero, hi]
    simp only [P, eval_mul, eval_comp, eval_pow, eval_X, powers, (spec S hs).2 i hi]
    have hA := (data S hs).2.2.2.1 i hi
    simp [w, nz, value, hA, div_left_inj₀ (ha i hi), loc, eval_prod, Finset.prod_eq_zero_iff,
      sub_eq_zero, a.injective.eq_iff]
  refine ⟨w, P, ?_, ?_⟩
  · intro S hs T ht eq
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp (hj.symm ▸ hh : 0 < Fintype.card J)
    ext i
    by_cases hi : i = p
    · subst i
      simp [(data S hs).2.1, (data T ht).2.1]
    rw [← ordinary S hs i j hi, ← ordinary T ht i j hi]
    exact iff_of_eq (congrArg (fun y => y = w (i, j)) (congrFun eq (i, j)))
  · intro S hs
    obtain ⟨sz, sp, _⟩ := data S hs
    constructor
    · apply lt_of_le_of_lt (natDegree_mul_le (p := H) (q := (q S).comp (X ^ h)))
      rw [hH, natDegree_comp, natDegree_X_pow]
      have := Nat.mul_le_mul_right h (spec S hs).1
      rw [Nat.succ_mul] at this
      omega
    let A := S ×ˢ (univ : Finset J)
    let B := ({p} : Finset I) ×ˢ Z
    have cab : Disjoint A B := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h h'
      have hip : i = p := mem_singleton.mp (mem_product.mp h').1
      subst i
      exact sp (mem_product.mp h).1
    have hcard : (A ∪ B).card = (b + d) * h + (h - 1) := by
      rw [card_union_of_disjoint cab]
      simp [A, B, sz, hj, zc]
    rw [← hcard]
    apply card_le_card
    rintro ⟨i, j⟩ hmem
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hmem with ha' | hb'
    · have hi := (mem_product.mp ha').1
      exact (ordinary S hs i j (fun h => sp (h ▸ hi))).2 hi
    · have hip := mem_singleton.mp (mem_product.mp hb').1
      have hz := (zero i j).mpr ⟨hip, (mem_product.mp hb').2⟩
      simp [P, w, hz]

/-- Corrected products with a common residue coincide if they share at least
`b` distinct roots away from the denominator. The cofactors may have grid roots. -/
theorem shared_roots {b e : ℕ} (hb : 0 < b) (D R L M : F[X])
    (hD : D.IsMonicOfDegree e) (hR : R.IsMonicOfDegree (b + e))
    (hL : L.IsMonicOfDegree (b + e)) (hM : M.IsMonicOfDegree (b + e))
    (hl : D ∣ R - L) (hm : D ∣ R - M) (s : Finset F) (hs : b ≤ s.card)
    (h : ∀ x ∈ s, D.eval x ≠ 0 ∧ L.eval x = 0 ∧ M.eval x = 0) : L = M := by
  have h₁ := quotient_spec D hD hb R L hR hL hl
  have h₂ := quotient_spec D hD hb R M hR hM hm
  have he : (R - L) /ₘ D = (R - M) /ₘ D := by
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ s
    · intro x hx
      obtain ⟨hd, hu, hv⟩ := h x hx
      rw [h₁.2 x hd, h₂.2 x hd, hu, hv]
    · exact (max_lt h₁.1 h₂.1).trans_le hs
  have cancel (P : F[X]) (hp : D ∣ P) : D * (P /ₘ D) = P := by
    obtain ⟨q, rfl⟩ := hp
    rw [mul_divByMonic_cancel_left _ hD.2]
  have eq := congrArg (D * ·) he
  rw [cancel _ hl, cancel _ hm] at eq
  linear_combination -eq

/-- Eliminate the unknown even factors evaluated at one antipodal pair of poles. -/
theorem pair_equation (a s t p q M N : F) (hn : 2 * a * N ≠ 0)
    (hp : M * (a ^ 2 + p - a * s) = N * (a ^ 2 + q - a * t))
    (hm : M * (a ^ 2 + p + a * s) = N * (a ^ 2 + q + a * t)) :
    s * (a ^ 2 + q) = t * (a ^ 2 + p) := by
  apply mul_left_cancel₀ hn
  linear_combination (a ^ 2 + p - a * s) * hm - (a ^ 2 + p + a * s) * hp

/-- Two pole pairs force equal monic quadratics or two even quadratics. -/
theorem two_pairs (a b s t p q : F) (hne : a ^ 2 ≠ b ^ 2)
    (ha : s * (a ^ 2 + q) = t * (a ^ 2 + p))
    (hb : s * (b ^ 2 + q) = t * (b ^ 2 + p)) :
    s = t ∧ (s = 0 ∨ p = q) := by
  have hst : s = t := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination ha - hb
  refine ⟨hst, ?_⟩
  by_cases hz : s = 0
  · exact Or.inl hz
  · subst t
    exact Or.inr (add_left_cancel (mul_left_cancel₀ hz ha)).symm

#print axioms shared_roots
#print axioms pair_equation
#print axioms two_pairs
#print axioms quotient_spec
#print axioms realize

end ProximityGap.MovingLocator
