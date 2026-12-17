/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.LocalIncidence
import ArkLib.ToMathlib.RingTheory.MvPolynomial.Bidegree

/-! # Incidence ingredients for pinned MCA cuts

Two general facts used by the pinned (shortened Taylor prefix) count of bad MCA challenges.

* `exists_lift`: a polynomial of bidegree at most `(l*a, l*b)` is the image under
  `bidegreeMap σ R a b` of a polynomial of total degree at most `l`. A shortened agreement cut
  using `l` Taylor coefficients therefore has degree `l` in the `(a, b)` embedding.
* `card_le_escape`: the local incidence bound `LocalIncidence.card_le`, where a nonsingleton
  subfamily may instead be small (at most `q*c+1` points) provided every set of at most `c`
  points is cut out by one linear equation. In the MCA application the small subfamilies are
  witnesses on one affine message pair, and the linear equations are products of at most `c`
  factors `Z - z`.

Nothing here is specific to Reed–Solomon codes. No threshold is claimed.
-/

set_option autoImplicit false

namespace ProximityGap.S16L27PinnedMca

open MvPolynomial Finset

noncomputable section

section Lift

variable {σ R : Type*} [CommSemiring R]

/-- An exponent of bidegree `((l+1)a, (l+1)b)` splits off one exponent of bidegree `(a, b)`. -/
theorem split_exponent {a b l : ℕ} {m : Option σ →₀ ℕ}
    (h : m ∈ bidegreeExponents σ ((l + 1) * a) ((l + 1) * b)) :
    ∃ m₁ ∈ bidegreeExponents σ a b, ∃ m₂ ∈ bidegreeExponents σ (l * a) (l * b),
      m = m₁ + m₂ := by
  classical
  rw [mem_bidegreeExponents] at h
  obtain ⟨j, hj, hdeg⟩ := Finsupp.exists_le_degree_eq m.some (min m.some.degree b)
    (min_le_left _ _)
  obtain ⟨j', hj'⟩ := le_iff_exists_add.mp hj
  have hd : m.some.degree = j.degree + j'.degree := by rw [hj', map_add]
  have h1 := h.1
  have h2 := h.2
  rw [Nat.succ_mul] at h1 h2
  refine ⟨j.optionElim (min (m none) a), ?_, j'.optionElim (m none - min (m none) a), ?_, ?_⟩
  · rw [mem_bidegreeExponents, Finsupp.optionElim_apply_none, Finsupp.some_optionElim, hdeg]
    exact ⟨min_le_right _ _, min_le_right _ _⟩
  · rw [mem_bidegreeExponents, Finsupp.optionElim_apply_none, Finsupp.some_optionElim]
    rw [hdeg] at hd
    constructor
    · rcases le_total (m none) a with ha | ha
      · rw [min_eq_left ha]; omega
      · rw [min_eq_right ha]; omega
    · rcases le_total m.some.degree b with hb | hb
      · rw [min_eq_left hb] at hd; omega
      · rw [min_eq_right hb] at hd; omega
  · ext v
    cases v with
    | none =>
      simp only [Finsupp.add_apply, Finsupp.optionElim_apply_none]
      rcases le_total (m none) a with ha | ha
      · rw [min_eq_left ha]; omega
      · rw [min_eq_right ha]; omega
    | some i =>
      simp only [Finsupp.add_apply, Finsupp.optionElim_apply_some]
      rw [← Finsupp.some_apply, hj', Finsupp.add_apply]

variable [Nontrivial R]

/-- Every monomial of bidegree at most `(l*a, l*b)` is the image of a product of `l`
embedding variables. -/
theorem exists_monomial_lift (a b : ℕ) :
    ∀ (l : ℕ) (m : Option σ →₀ ℕ), m ∈ bidegreeExponents σ (l * a) (l * b) →
      ∃ q : MvPolynomial (bidegreeExponents σ a b) R, q.totalDegree ≤ l ∧
        bidegreeMap σ R a b q = monomial m 1
  | 0, m, h => by
    refine ⟨1, by simp, ?_⟩
    rw [mem_bidegreeExponents, zero_mul, zero_mul] at h
    have hs : m.some = 0 := (Finsupp.degree_eq_zero_iff _).mp (Nat.le_zero.mp h.2)
    have hm : m = 0 := by
      ext v
      cases v with
      | none => simpa using h.1
      | some i => simpa [Finsupp.some_apply] using congrArg (fun f => f i) hs
    rw [hm, map_one, ← C_apply, map_one]
  | l + 1, m, h => by
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := split_exponent h
    obtain ⟨q, hq, hmap⟩ := exists_monomial_lift a b l m₂ hm₂
    refine ⟨X ⟨m₁, hm₁⟩ * q, ?_, ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      omega
    · rw [map_mul, bidegreeMap_X, hmap, monomial_mul_monomial, one_mul]

/-- A polynomial of bidegree at most `(l*a, l*b)` has a preimage of total degree at most `l`
under `bidegreeMap σ R a b`. -/
theorem exists_lift (a b l : ℕ) (P : MvPolynomial (Option σ) R)
    (hP : P ∈ restrictBidegree σ R (l * a) (l * b)) :
    ∃ P' : MvPolynomial (bidegreeExponents σ a b) R, P'.totalDegree ≤ l ∧
      bidegreeMap σ R a b P' = P := by
  classical
  have hsupp : ∀ m ∈ P.support, m ∈ bidegreeExponents σ (l * a) (l * b) := fun m hm =>
    (mem_restrictBidegree.mp hP) m hm
  choose q hq hmap using fun m : P.support => exists_monomial_lift (R := R) a b l m.1
    (hsupp m.1 m.2)
  refine ⟨∑ m : P.support, C (P.coeff m) * q m, ?_, ?_⟩
  · refine totalDegree_finsetSum_le fun m _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact hq m
  · simp only [map_sum, map_mul, hmap]
    have hC (c : R) : bidegreeMap σ R a b (C c) = C c := by
      simp [bidegreeMap]
    simp only [hC, C_mul_monomial, mul_one]
    rw [Finset.sum_coe_sort P.support fun m => monomial m (P.coeff m)]
    exact P.support_sum_monomial_coeff

end Lift

section Incidence

variable {F σ ι : Type*} [Field F] [IsAlgClosed F] [Finite σ] [Fintype ι]

/-- Every subset of at most `c` points of `S` is cut out within `S` by one linear equation. -/
def Sliceable (c : ℕ) (S : Finset (σ → F)) : Prop :=
  ∀ V ⊆ S, V.card ≤ c → ∃ f : MvPolynomial σ F, f.totalDegree ≤ 1 ∧
    ∀ x ∈ S, (aeval x f = 0 ↔ x ∈ V)

omit [IsAlgClosed F] [Finite σ] in
theorem Sliceable.mono {c : ℕ} {S S' : Finset (σ → F)} (h : Sliceable c S) (hS : S' ⊆ S) :
    Sliceable c S' := by
  intro V hV hc
  obtain ⟨f, hf, he⟩ := h V (hV.trans hS) hc
  exact ⟨f, hf, fun x hx => he x (hS hx)⟩

/-- Covering by `q` chunks of at most `c` points, each costing at most `M`. -/
theorem card_le_chunks {α : Type*} {c : ℕ} (M : ℚ) (hM : 0 ≤ M) :
    ∀ (q : ℕ) (C : Finset α), (∀ V ⊆ C, V.card ≤ c → (V.card : ℚ) ≤ M) →
      C.card ≤ q * c → (C.card : ℚ) ≤ q * M
  | 0, C, _, hC => by
    have : C.card = 0 := by simpa using hC
    simp [this]
  | q + 1, C, hb, hC => by
    classical
    by_cases hsmall : C.card ≤ c
    · calc (C.card : ℚ) ≤ M := hb C (Subset.refl _) hsmall
        _ ≤ (q + 1 : ℕ) * M := by
          rw [Nat.cast_succ]
          nlinarith [show (0 : ℚ) ≤ q from Nat.cast_nonneg q]
    · obtain ⟨V, hV, hVc⟩ := Finset.exists_subset_card_eq (show c ≤ C.card by omega)
      have hrest : (C \ V).card ≤ q * c := by
        rw [card_sdiff_of_subset hV, hVc]
        rw [Nat.succ_mul] at hC
        omega
      have ih := card_le_chunks M hM q (C \ V)
        (fun W hW hWc => hb W (hW.trans sdiff_subset) hWc) hrest
      have hsplit : (C.card : ℚ) = V.card + (C \ V).card := by
        rw [card_sdiff_of_subset hV]
        have : V.card ≤ C.card := card_le_card hV
        push_cast [this]
        ring
      rw [hsplit, Nat.cast_succ]
      have hV' := hb V hV hVc.le
      nlinarith

/-- Local incidence with an escape for small sliceable subfamilies. Each nonsingleton subfamily
either admits pinned cuts as in `LocalIncidence.LocalCuts`, or has at most `q*c+1` points;
in the second case `q+1 ≤ R` slices of at most `c` points pay for it. -/
theorem card_le_escape {P : Ideal (MvPolynomial σ F)} [hP : P.IsPrime]
    (r : (σ → F) → ι → Prop) {A c q : ℕ} {R : ℚ} (hR : 1 ≤ R) (hq : ((q + 1 : ℕ) : ℚ) ≤ R)
    (S : Finset (σ → F)) (hS : ∀ x ∈ S, x ∈ zeroLocus F P)
    (hA : ∀ x ∈ S, A ≤ {i | r x i}.ncard)
    (hslice : Sliceable c S)
    (htests : ∀ T ⊆ S, 1 < T.card →
      LocalIncidence.LocalCuts r A R T ∨ T.card ≤ q * c + 1) :
    (S.card : ℚ) ≤ affineDegree P * R ^ (affineHilbertPolynomial P).natDegree := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, (affineHilbertPolynomial P).natDegree = d := ⟨_, rfl⟩
  rw [hd]
  induction d generalizing P S with
  | zero =>
    have hf := finite_zeroLocus_and_ncard_le_affineDegree (K := F) P hd
    have hsub : (S : Set (σ → F)) ⊆ zeroLocus F P := fun x hx => hS x hx
    have hcard := Set.ncard_le_ncard hsub hf.1
    rw [Set.ncard_coe_finset] at hcard
    rw [pow_zero, mul_one]
    exact (Nat.cast_le.mpr hcard).trans hf.2
  | succ e ih =>
    have hp : 0 ≤ R ^ e := pow_nonneg (zero_le_one.trans hR) _
    by_cases hsmall : S.card ≤ 1
    · rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simpa using mul_nonneg (affineDegree_nonneg P)
          (pow_nonneg (zero_le_one.trans hR) (e + 1))
      apply (show (S.card : ℚ) ≤ 1 by exact_mod_cast hsmall).trans
      exact one_le_mul_of_one_le_of_one_le (LocalIncidence.one_le_degree x (hS x hx))
        (one_le_pow₀ hR)
    -- Points of `S` on a proper cut of degree at most `b` cost `b * deg P * R ^ e`.
    have hcut : ∀ (f : MvPolynomial σ F) (b : ℕ), f ∉ P → f.totalDegree ≤ b →
        (((S : Set (σ → F)) ∩ {y | aeval y f = 0}).ncard : ℚ) ≤
          b * affineDegree P * R ^ e := by
      intro f b hne hdeg
      refine ncard_inter_cut_le_of_retained_le (1 : MvPolynomial σ F) hne hdeg S
        (fun y hy => ⟨hS y hy, by simp⟩) hp fun Q hQ => ?_
      have hmin := (Ideal.mem_retainedMinimalPrimes.mp hQ).1
      have : Q.IsPrime := hmin.isPrime
      have hdim : (affineHilbertPolynomial Q).natDegree = e := by
        have := principalCut_natDegree_affineHilbertPolynomial_add_one hne hmin
        omega
      have hchild := ih (P := Q) (S := S.filter (· ∈ zeroLocus F Q))
        (fun y hy => (mem_filter.mp hy).2) (fun y hy => hA y (mem_filter.mp hy).1)
        (hslice.mono (filter_subset _ _))
        (fun T hT => htests T (hT.trans (filter_subset _ _))) hdim
      have heqQ : (S : Set (σ → F)) ∩ zeroLocus F Q =
          (↑(S.filter (· ∈ zeroLocus F Q)) : Set (σ → F)) := by ext; simp
      rw [heqQ, Set.ncard_coe_finset]
      exact hchild
    rcases htests S (Subset.refl _) (lt_of_not_ge hsmall) with hcuts | hfew
    · obtain ⟨u, b, cuts, hu, hratio, hf⟩ := hcuts
      have hc : 0 < ((A - u.card : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hu
      have hl : (S.card : ℚ) * ((A - u.card : ℕ) : ℚ) ≤
          ∑ i ∈ uᶜ, ((S.bipartiteBelow r i).card : ℚ) := by
        have hl' : S.card * (A - u.card) ≤ ∑ i ∈ uᶜ, (S.bipartiteBelow r i).card := by
          refine Finset.card_mul_sub_card_le_sum_compl_card_bipartiteBelow r u fun x hx => ?_
          rw [← Set.ncard_coe_finset, Finset.coe_bipartiteAbove]
          simpa using hA x hx
        exact_mod_cast hl'
      have hcuti : ∀ i ∈ uᶜ, ((S.bipartiteBelow r i).card : ℚ) ≤
          b * affineDegree P * R ^ e := by
        intro i hi
        obtain ⟨hdeg, ⟨x, hx, hmiss⟩, heval⟩ := hf i (mem_compl.mp hi)
        have hne : cuts i ∉ P := fun h => hmiss ((heval x hx).mpr (hS x hx _ h))
        have heq : (↑(S.bipartiteBelow r i) : Set (σ → F)) =
            (S : Set (σ → F)) ∩ {y | aeval y (cuts i) = 0} := by
          rw [Finset.coe_bipartiteBelow]
          ext y
          exact and_congr_right fun hy => heval y hy
        rw [← Set.ncard_coe_finset, heq]
        exact hcut (cuts i) b hne hdeg
      have hupp : ∑ i ∈ uᶜ, ((S.bipartiteBelow r i).card : ℚ) ≤
          ((Fintype.card ι - u.card : ℕ) : ℚ) * (b * affineDegree P * R ^ e) := by
        refine (Finset.sum_le_card_nsmul _ _ _ hcuti).trans_eq ?_
        rw [nsmul_eq_mul, Finset.card_compl]
      refine le_of_mul_le_mul_right (hl.trans (hupp.trans ?_)) hc
      calc
        _ = (((Fintype.card ι - u.card) * b : ℕ) : ℚ) * (affineDegree P * R ^ e) := by
          rw [Nat.cast_mul]
          ring
        _ ≤ (R * ((A - u.card : ℕ) : ℚ)) * (affineDegree P * R ^ e) :=
          mul_le_mul_of_nonneg_right hratio (mul_nonneg (affineDegree_nonneg P) hp)
        _ = _ := by rw [pow_succ]; ring
    · obtain ⟨x₀, hx₀⟩ : S.Nonempty := by
        rw [← Finset.card_pos]; omega
      have hD : 1 ≤ affineDegree P * R ^ e :=
        one_le_mul_of_one_le_of_one_le (LocalIncidence.one_le_degree x₀ (hS x₀ hx₀))
          (one_le_pow₀ hR)
      have hslices : ∀ V ⊆ S.erase x₀, V.card ≤ c →
          (V.card : ℚ) ≤ affineDegree P * R ^ e := by
        intro V hV hVc
        obtain ⟨f, hfdeg, hfe⟩ := hslice V (hV.trans (erase_subset _ _)) hVc
        have hne : f ∉ P := by
          intro hmem
          have h0 : aeval x₀ f = 0 := hS x₀ hx₀ f hmem
          exact (Finset.notMem_erase x₀ S) (hV ((hfe x₀ hx₀).mp h0))
        have hsub : (V : Set (σ → F)) ⊆ (S : Set (σ → F)) ∩ {y | aeval y f = 0} := by
          intro y hy
          have hyS : y ∈ S := erase_subset _ _ (hV hy)
          exact ⟨hyS, (hfe y hyS).mpr hy⟩
        have hle := Set.ncard_le_ncard hsub ((S.finite_toSet).inter_of_left _)
        rw [Set.ncard_coe_finset] at hle
        have := hcut f 1 hne hfdeg
        rw [Nat.cast_one, one_mul] at this
        exact (Nat.cast_le.mpr hle).trans this
      have hcardC : (S.erase x₀).card ≤ q * c := by
        rw [card_erase_of_mem hx₀]
        omega
      have hchunk := card_le_chunks (affineDegree P * R ^ e)
        (zero_le_one.trans hD) q (S.erase x₀) hslices hcardC
      have hS1 : (S.card : ℚ) = (S.erase x₀).card + 1 := by
        rw [card_erase_of_mem hx₀]
        have : 1 ≤ S.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
        push_cast [this]
        ring
      rw [hS1, pow_succ]
      have hq' : (q : ℚ) + 1 ≤ R := by exact_mod_cast hq
      calc ((S.erase x₀).card : ℚ) + 1 ≤ q * (affineDegree P * R ^ e) + 1 := by linarith
        _ ≤ q * (affineDegree P * R ^ e) + affineDegree P * R ^ e := by linarith
        _ = ((q : ℚ) + 1) * (affineDegree P * R ^ e) := by ring
        _ ≤ R * (affineDegree P * R ^ e) :=
          mul_le_mul_of_nonneg_right hq' (zero_le_one.trans hD)
        _ = affineDegree P * (R ^ e * R) := by ring

end Incidence

end

end ProximityGap.S16L27PinnedMca

#print axioms ProximityGap.S16L27PinnedMca.exists_lift
#print axioms ProximityGap.S16L27PinnedMca.card_le_escape
