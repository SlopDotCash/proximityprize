/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Data.CodingTheory.PlotkinBoundCard
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Doublets, the norm carry, and the size of one quotient state

The list bound here is for a common reduced norm and a common odd residual.
The sharper bound also retains a finite carry jet block at the doublets.
It is not a bound on the number of states, and hence not an all-center prize bound.
The norm carry gives a genuine derivative condition at doublets. The even sector
also shows that the reduced norm can be injective on an entire large list.
-/

set_option autoImplicit false
open Polynomial Finset
open scoped Classical

namespace ProximityGap.DyadicNormCarryFibres

variable {F : Type} [Field F]

/-- Norm in the quotient variable. -/
noncomputable def norm (A B : F[X]) : F[X] := A ^ 2 - X * B ^ 2

/-- The correction discarded by reduction modulo the quotient-domain locator. -/
noncomputable def carry (A B D : F[X]) : F[X] := norm A B /ₘ D

/-- The exact reconstruction, including the carry. -/
theorem norm_reconstruction (A B D : F[X]) :
    norm A B %ₘ D + D * carry A B D = norm A B :=
  modByMonic_add_div _ _

/-- A doublet is a double root of the full norm. -/
theorem norm_derivative_at_doublet (A B : F[X]) (y : F)
    (hA : A.eval y = 0) (hB : B.eval y = 0) :
    (derivative (norm A B)).eval y = 0 := by
  simp [norm, derivative_sub, derivative_mul, pow_two, hA, hB]

/-- The second jet is another norm of derivative residuals; doublet agreement
does not force this new norm to vanish. -/
theorem norm_second_derivative_at_doublet (A B : F[X]) (y : F)
    (hA : A.eval y = 0) (hB : B.eval y = 0) :
    (derivative (derivative (norm A B))).eval y =
      2 * ((derivative A).eval y ^ 2 - y * (derivative B).eval y ^ 2) := by
  simp [norm, derivative_sub, derivative_mul, derivative_add, pow_two, hA, hB]
  ring

/-- At a doublet, the reduced norm's derivative fixes the carry value. -/
theorem carry_at_doublet (A B D : F[X]) (y : F)
    (hD : D.eval y = 0) (hA : A.eval y = 0) (hB : B.eval y = 0) :
    (derivative (norm A B %ₘ D)).eval y +
      (derivative D).eval y * (carry A B D).eval y = 0 := by
  have h := congrArg (fun P : F[X] => (derivative P).eval y)
    (norm_reconstruction A B D)
  simpa [derivative_add, derivative_mul, hD,
    norm_derivative_at_doublet A B y hA hB] using h

/-- A degree bound on the norm change becomes a smaller degree bound on its carry. -/
theorem carry_degree_lt {P D : F[X]} {m d : ℕ} (hD : D.Monic)
    (hDm : D.natDegree = m) (hd : 0 < d) (hP : P.natDegree < m + d) :
    (P /ₘ D).natDegree < d := by
  rw [natDegree_divByMonic P hD, hDm]
  omega

/-- The receiver-dependent norm change has degree below `m+d`.
This is smaller than the degree bound on the full norm. -/
theorem norm_change_degree_lt (U V E O : F[X]) {m d : ℕ}
    (_hd : 0 < d) (hmd : 2*d ≤ m)
    (hU : U.natDegree < m) (hV : V.natDegree < m)
    (hE : E.natDegree < d) (hO : O.natDegree < d) :
    (norm (U-E) (V-O) - norm U V).natDegree < m+d := by
  have hexp : norm (U-E) (V-O) - norm U V =
      E^2 - C 2*(U*E) - X*O^2 + C 2*(X*(V*O)) := by
    simp only [norm, map_ofNat]
    ring
  have hEE : (E^2).natDegree ≤ 2*E.natDegree := natDegree_pow_le
  have hOO : (O^2).natDegree ≤ 2*O.natDegree := natDegree_pow_le
  have hUE : (C 2*(U*E)).natDegree ≤ U.natDegree + E.natDegree := by
    exact (natDegree_C_mul_le _ _).trans natDegree_mul_le
  have hXO : (X*O^2).natDegree ≤ 1+2*O.natDegree := by
    exact (natDegree_mul_le.trans (Nat.add_le_add_left hOO _)).trans (by simp)
  have hVO : (C 2*(X*(V*O))).natDegree ≤ 1+V.natDegree+O.natDegree := by
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_mul_le.trans
    have h := (show (V*O).natDegree ≤ V.natDegree+O.natDegree from natDegree_mul_le)
    simp only [natDegree_X]
    omega
  rw [hexp]
  have h1 := natDegree_sub_le (E^2) (C 2*(U*E))
  have h2 := natDegree_sub_le (E^2-C 2*(U*E)) (X*O^2)
  have h3 := natDegree_add_le (E^2-C 2*(U*E)-X*O^2) (C 2*(X*(V*O)))
  omega

/-- The low-degree correction is linear in the two message parts: their quadratic
norm has degree below the locator and contributes no carry. -/
theorem carry_change_eq_linear (U V E O D : F[X]) {m d : ℕ}
    (hD : D.Monic) (hDm : D.natDegree = m) (hmd : 2*d ≤ m)
    (hE : E.natDegree < d) (hO : O.natDegree < d) :
    carry (U-E) (V-O) D - carry U V D =
      (C 2 * (X*V*O-U*E)) /ₘ D := by
  have hEE : (E^2).natDegree ≤ 2*E.natDegree := natDegree_pow_le
  have hOO : (O^2).natDegree ≤ 2*O.natDegree := natDegree_pow_le
  have hXO : (X*O^2).natDegree ≤ 1+2*O.natDegree := by
    exact (natDegree_mul_le.trans (Nat.add_le_add_left hOO _)).trans (by simp)
  have hn : (norm E O).natDegree < m := by
    have h := natDegree_sub_le (E^2) (X*O^2)
    dsimp [norm]
    omega
  have hz : norm E O /ₘ D = 0 := by
    apply (divByMonic_eq_zero_iff hD).mpr
    rw [degree_eq_natDegree hD.ne_zero, hDm]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hn)
  have hexp : norm (U-E) (V-O) - norm U V =
      norm E O + C 2*(X*V*O-U*E) := by
    simp only [norm, map_ofNat]
    ring
  rw [carry, carry, ← sub_divByMonic, hexp, add_divByMonic, hz, zero_add]

/-- If two norms differ by a locator multiple, their carries differ by that quotient. -/
theorem carry_difference (A A' B D J : F[X]) (hD : D.Monic)
    (h : norm A B - norm A' B = D*J) :
    carry A B D - carry A' B D = J := by
  rw [carry, carry, ← sub_divByMonic, h, mul_divByMonic_cancel_left J hD]

/-- The derivative values at the doublets do not distinguish a nonzero carry
difference vanishing at those same doublets. -/
theorem carry_alias_on_roots (A A' B D J : F[X]) (hD : D.Monic)
    (h : norm A B - norm A' B = D*J) (hJ : J ≠ 0) :
    carry A B D ≠ carry A' B D ∧
      ∀ y : F, J.eval y = 0 → (carry A B D).eval y = (carry A' B D).eval y := by
  have he := carry_difference A A' B D J hD h
  constructor
  · intro hc
    exact hJ (by simpa [hc] using he.symm)
  · intro y hy
    have hh := congrArg (fun P : F[X] => P.eval y) he
    exact sub_eq_zero.mp (by simpa [eval_sub, hy] using hh)

/-- The same obstruction preserves an entire jet block: a norm difference
`D * J^s` leaves the carry unchanged modulo `J^s`, while the full carries differ. -/
theorem carry_alias_mod_power (A A' B D J : F[X]) (s : ℕ)
    (hD : D.Monic) (hJ : J.Monic)
    (h : norm A B - norm A' B = D*J^s) :
    carry A B D ≠ carry A' B D ∧
      carry A B D %ₘ J^s = carry A' B D %ₘ J^s := by
  have he := carry_difference A A' B D (J^s) hD h
  constructor
  · intro hc
    exact (hJ.pow s).ne_zero (by simpa [hc] using he.symm)
  · apply sub_eq_zero.mp
    rw [← sub_modByMonic, he, modByMonic_self (hJ.pow s)]

/-- Equality of the reduced norm and the carry jet block gives norm divisibility. -/
theorem norm_difference_dvd_of_jet_state (A A' B D J : F[X]) (s : ℕ)
    (hJ : J.Monic)
    (hR : norm A B %ₘ D = norm A' B %ₘ D)
    (hC : carry A B D %ₘ J^s = carry A' B D %ₘ J^s) :
    D*J^s ∣ norm A B - norm A' B := by
  have hq : J^s ∣ carry A B D - carry A' B D := by
    apply (modByMonic_eq_zero_iff_dvd (hJ.pow s)).mp
    rw [sub_modByMonic, hC, sub_self]
  obtain ⟨K, hK⟩ := hq
  refine ⟨K, ?_⟩
  have h1 := norm_reconstruction A B D
  have h2 := norm_reconstruction A' B D
  rw [hR] at h1
  linear_combination -h1 + h2 + D * hK

/-- A Vandermonde identity pays for one additional doublet locator. -/
theorem jet_vandermonde_dvd (U B E₁ E₂ E₃ D J : F[X]) (s : ℕ)
    (h12 : D*J^s ∣ norm (U-E₁) B - norm (U-E₂) B)
    (h13 : D*J^s ∣ norm (U-E₁) B - norm (U-E₃) B)
    (he12 : J ∣ E₁-E₂) (he13 : J ∣ E₁-E₃) :
    D*J^(s+1) ∣ (E₁-E₂)*(E₁-E₃)*(E₂-E₃) := by
  obtain ⟨C12, h12⟩ := h12
  obtain ⟨C13, h13⟩ := h13
  obtain ⟨T12, he12⟩ := he12
  obtain ⟨T13, he13⟩ := he13
  have hi : (E₁-E₂)*(E₁-E₃)*(E₂-E₃) =
      (norm (U-E₁) B - norm (U-E₂) B)*(E₁-E₃) -
      (norm (U-E₁) B - norm (U-E₃) B)*(E₁-E₂) := by
    simp only [norm]
    ring
  refine ⟨C12*T13-C13*T12, ?_⟩
  rw [hi, h12, h13, he12, he13, pow_succ]
  ring

/-- Once enough carry jets are retained, the common-state cap is two.
The doublet congruence is exactly `E ≡ U mod J`. -/
theorem jet_state_card_le_two (L : Finset F[X]) (U B D J R C : F[X])
    (s a : ℕ) (hD : D.Monic) (hJ : J.Monic)
    (hbound : 3*a < D.natDegree + (s+1)*J.natDegree)
    (hdeg : ∀ E ∈ L, E.natDegree ≤ a)
    (hR : ∀ E ∈ L, norm (U-E) B %ₘ D = R)
    (hC : ∀ E ∈ L, carry (U-E) B D %ₘ J^s = C)
    (hE : ∀ E ∈ L, E %ₘ J = U %ₘ J) : L.card ≤ 2 := by
  by_contra h
  obtain ⟨E₁, E₂, E₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ :=
    Finset.two_lt_card_iff.mp (Nat.lt_of_not_ge h)
  have hn12 := norm_difference_dvd_of_jet_state (U-E₁) (U-E₂) B D J s hJ
    ((hR E₁ h₁).trans (hR E₂ h₂).symm) ((hC E₁ h₁).trans (hC E₂ h₂).symm)
  have hn13 := norm_difference_dvd_of_jet_state (U-E₁) (U-E₃) B D J s hJ
    ((hR E₁ h₁).trans (hR E₃ h₃).symm) ((hC E₁ h₁).trans (hC E₃ h₃).symm)
  have he12 : J ∣ E₁-E₂ := by
    apply (modByMonic_eq_zero_iff_dvd hJ).mp
    rw [sub_modByMonic, hE E₁ h₁, hE E₂ h₂, sub_self]
  have he13 : J ∣ E₁-E₃ := by
    apply (modByMonic_eq_zero_iff_dvd hJ).mp
    rw [sub_modByMonic, hE E₁ h₁, hE E₃ h₃, sub_self]
  have hv := jet_vandermonde_dvd U B E₁ E₂ E₃ D J s hn12 hn13 he12 he13
  have hp : (E₁-E₂)*(E₁-E₃)*(E₂-E₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h₁₂) (sub_ne_zero.mpr h₁₃))
      (sub_ne_zero.mpr h₂₃)
  have hlo := natDegree_le_of_dvd hv hp
  rw [hD.natDegree_mul (hJ.pow (s+1)), natDegree_pow] at hlo
  have hd12 := (natDegree_sub_le E₁ E₂).trans (max_le (hdeg E₁ h₁) (hdeg E₂ h₂))
  have hd13 := (natDegree_sub_le E₁ E₃).trans (max_le (hdeg E₁ h₁) (hdeg E₃ h₃))
  have hd23 := (natDegree_sub_le E₂ E₃).trans (max_le (hdeg E₂ h₂) (hdeg E₃ h₃))
  have hm1 : ((E₁-E₂)*(E₁-E₃)).natDegree ≤
      (E₁-E₂).natDegree + (E₁-E₃).natDegree := natDegree_mul_le
  have hm2 : ((E₁-E₂)*(E₁-E₃)*(E₂-E₃)).natDegree ≤
      ((E₁-E₂)*(E₁-E₃)).natDegree + (E₂-E₃).natDegree := natDegree_mul_le
  omega

private theorem eval_agreement_card_le (D : Finset F) {E G : F[X]} {a : ℕ}
    (hE : E.natDegree ≤ a) (hG : G.natDegree ≤ a) (hne : E ≠ G) :
    (D.filter (fun y => E.eval y = G.eval y)).card ≤ a := by
  classical
  apply le_trans (card_le_degree_of_subset_roots (p := E - G) ?_)
    (le_trans (natDegree_sub_le E G) (max_le hE hG))
  intro y hy
  apply (mem_roots (sub_ne_zero.mpr hne)).mpr
  simpa [IsRoot, eval_sub] using sub_eq_zero.mpr (mem_filter.mp hy).2

private theorem square_choice {u e r : F} (h : (u - e)^2 = (u - r)^2) :
    e = r ∨ e = 2*u-r := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact Or.inl (sub_right_injective h)
  · right
    linear_combination -h

/-- The binary Plotkin inequality for one common-square state, with all doublets retained.
The degree parameter `a` is inclusive; use `a = d-1` for degree below `d`. -/
theorem common_square_list_bound {L a : ℕ} (E : Fin L → F[X])
    (D J : Finset F) (U : F[X]) (hJ : J ⊆ D) (ha : a ≤ D.card)
    (hdeg : ∀ i, (E i).natDegree ≤ a) (hinj : Function.Injective E)
    (hsq : ∀ i j, ∀ y ∈ D, (U.eval y - (E i).eval y)^2 =
      (U.eval y - (E j).eval y)^2)
    (hdbl : ∀ i, ∀ y ∈ J, (E i).eval y = U.eval y) :
    (L : ℝ) * ((D.card : ℝ) + J.card - 2*a) ≤ 2*((D.card : ℝ)-a) := by
  classical
  by_cases hL : L = 0
  · subst L
    have h := (show (a : ℝ) ≤ D.card by exact_mod_cast ha)
    simp only [Nat.cast_zero, zero_mul]
    linarith
  have hLp : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL
  let i₀ : Fin L := ⟨0, by omega⟩
  let T := D \ J
  let c : Fin L → T → Bool := fun i y => decide ((E i).eval (y : F) = (E i₀).eval (y : F))
  have hcode : ∀ i j (y : T), c i y = c j y ↔ (E i).eval (y : F) = (E j).eval (y : F) := by
    intro i j y
    have hi := square_choice (hsq i i₀ (y : F) (mem_sdiff.mp y.prop).1)
    have hj := square_choice (hsq j i₀ (y : F) (mem_sdiff.mp y.prop).1)
    dsimp [c]
    simp only [decide_eq_decide]
    constructor
    · intro h
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact hi.trans hj.symm
      · exact hi.trans (h.mp hi).symm
      · exact (h.mpr hj).trans hj.symm
      · exact hi.trans hj.symm
    · intro h
      rw [h]
  have hdist : ∀ i j : Fin L, i ≠ j →
      ((D.card - a : ℕ) : ℝ) ≤ hammingDist (c i) (c j) := by
    intro i j hij
    have hroot := eval_agreement_card_le D (hdeg i) (hdeg j) (hinj.ne hij)
    have hpart := card_filter_add_card_filter_not (s := D)
      (fun y => (E i).eval y = (E j).eval y)
    have heq : hammingDist (c i) (c j) =
        (D.filter (fun y => (E i).eval y ≠ (E j).eval y)).card := by
      unfold hammingDist
      apply card_bij (fun (y : T) _ => (y : F))
      · intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        exact mem_filter.mpr ⟨(mem_sdiff.mp y.prop).1, fun he => hy ((hcode i j y).mpr he)⟩
      · intro y hy z hz he
        exact Subtype.ext he
      · intro y hy
        obtain ⟨hyD, hne⟩ := mem_filter.mp hy
        have hyJ : y ∉ J := by
          intro hj
          exact hne ((hdbl i y hj).trans (hdbl j y hj).symm)
        refine ⟨⟨y, mem_sdiff.mpr ⟨hyD, hyJ⟩⟩, ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and]
        exact fun he => hne ((hcode i j _).mp he)
    rw [heq]
    exact_mod_cast (show D.card - a ≤ _ by omega)
  have hp := ArkLib.CS25.plotkin_card_le c (by decide) (D.card-a) hdist hLp
  have hcard : Fintype.card T = D.card - J.card := by
    simp [T, card_sdiff_of_subset hJ]
  rw [hcard] at hp
  norm_num only [Fintype.card_bool, Nat.cast_ofNat] at hp
  rw [Nat.cast_sub ha, Nat.cast_sub (card_le_card hJ)] at hp
  nlinarith

/-- Common reduced norm and common odd residual imply the common-square hypothesis. -/
theorem square_eq_of_norm_eval_eq (U B E G : F[X]) (y : F)
    (h : (norm (U-E) B).eval y = (norm (U-G) B).eval y) :
    (U.eval y - E.eval y)^2 = (U.eval y - G.eval y)^2 := by
  simpa [norm] using h

/-- A list of actual low-degree even parts with common norm and odd residual.
The set `J` consists of retained doublets, not merely roots of the norm. -/
theorem norm_state_list_bound {L a : ℕ} (E : Fin L → F[X])
    (D J : Finset F) (U B : F[X]) (R : F → F)
    (hJ : J ⊆ D) (ha : a ≤ D.card)
    (hdeg : ∀ i, (E i).natDegree ≤ a) (hinj : Function.Injective E)
    (hstate : ∀ i, ∀ y ∈ D, (norm (U-E i) B).eval y = R y)
    (hdbl : ∀ y ∈ J, R y = 0 ∧ B.eval y = 0) :
    (L : ℝ) * ((D.card : ℝ) + J.card - 2*a) ≤ 2*((D.card : ℝ)-a) := by
  apply common_square_list_bound E D J U hJ ha hdeg hinj
  · intro i j y hy
    exact square_eq_of_norm_eval_eq U B (E i) (E j) y
      ((hstate i y hy).trans (hstate j y hy).symm)
  · intro i y hy
    have h := hstate i y (hJ hy)
    obtain ⟨hR, hB⟩ := hdbl y hy
    have hs : (U.eval y - (E i).eval y)^2 = 0 := by
      simpa [norm, hB, hR] using h
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hs)).symm

/-- In the even sector, enough agreements make the reduced norm injective on the list.
This obstructs bounding the number of norm states by a strict contraction of list size. -/
theorem even_state_injective (D : Finset F) (U E G : F[X]) {d : ℕ}
    (hE : E ∈ degreeLT F d) (hG : G ∈ degreeLT F d)
    (hhits : d ≤ (D.filter (fun y => E.eval y = U.eval y)).card)
    (hstate : ∀ y ∈ D, (norm (U-E) 0).eval y = (norm (U-G) 0).eval y) : E = G := by
  classical
  apply sub_eq_zero.mp
  apply eq_zero_of_degree_lt_of_eval_finset_eq_zero
    (D.filter (fun y => E.eval y = U.eval y))
  · exact lt_of_lt_of_le (mem_degreeLT.mp ((degreeLT F d).sub_mem hE hG))
      (by exact_mod_cast hhits)
  · intro y hy
    obtain ⟨hyD, hyE⟩ := mem_filter.mp hy
    have h := hstate y hyD
    have hs : (U.eval y - G.eval y)^2 = 0 := by simpa [norm, hyE] using h.symm
    have hG' : U.eval y - G.eval y = 0 := sq_eq_zero_iff.mp hs
    simpa [eval_sub, hyE] using hG'

/-- Numerical specialization of the genuine common-state inequality, BLS predecessor. -/
theorem bls_state_cap (L : ℕ)
    (h : (L : ℝ) * (536870912 + 12583043 - 2*268435455) ≤
      2*(536870912-268435455)) : L ≤ 42 := by
  have : (L : ℝ) < 43 := by linarith
  have : L < 43 := by exact_mod_cast this
  omega

/-- The two named-prime half-rate predecessors have common-state cap twelve. -/
theorem named_state_cap (L : ℕ) (c : ℝ) (hc : 41943860 ≤ c)
    (h : (L : ℝ) * (536870912 + c - 2*268435455) ≤
      2*(536870912-268435455)) : L ≤ 12 := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have : (L : ℝ) < 13 := by nlinarith
  have : L < 13 := by exact_mod_cast this
  omega

/-- Both the high-jet alias degree condition and the cap-two condition hold at BLS. -/
theorem bls_jet_window :
    21*12583043 ≤ (268435454 : ℕ) ∧
      3*268435455 < (536870912 : ℕ)+22*12583043 ∧
      (268435456 : ℕ) ≤ 22*12583043 := by norm_num

/-- The same pair of conditions holds at both named half-rate predecessors. -/
theorem named_jet_windows :
    (6*41945334 ≤ (268435454 : ℕ) ∧
      3*268435455 < (536870912 : ℕ)+7*41945334 ∧
      (268435456 : ℕ) ≤ 7*41945334) ∧
    (6*41943860 ≤ (268435454 : ℕ) ∧
      3*268435455 < (536870912 : ℕ)+7*41943860 ∧
      (268435456 : ℕ) ≤ 7*41943860) := by norm_num

#print axioms carry_at_doublet
#print axioms norm_second_derivative_at_doublet
#print axioms carry_degree_lt
#print axioms norm_change_degree_lt
#print axioms carry_change_eq_linear
#print axioms carry_alias_on_roots
#print axioms carry_alias_mod_power
#print axioms jet_state_card_le_two
#print axioms common_square_list_bound
#print axioms norm_state_list_bound
#print axioms square_eq_of_norm_eval_eq
#print axioms even_state_injective
#print axioms bls_state_cap
#print axioms named_state_cap
#print axioms bls_jet_window
#print axioms named_jet_windows

end ProximityGap.DyadicNormCarryFibres
