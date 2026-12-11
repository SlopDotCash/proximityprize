/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SecondPrimeEighthAssembly
import ArkLib.Research.ProximityGap.Frontier.HalfSuccessorJetInterpolation

/-! # Head removal, conditioned interpolation and residual factor accounting

This module supplies the generic pieces of the "remove the rich heads, then interpolate the rest"
pipeline of `docs/research/proximity-gap/half-core-weighted-jets.md` at arbitrary parameters.

## What is proved

1. `residual_accounting`: the two-surface factor accounting of
   `TwoSurfaceFactorAccounting.two_surface_accounting` for an arbitrary subset `G0` of the bad
   scalars, under the hypothesis that every subset of `G0` lying on one polynomial affine head has
   at most `L` elements. Then no value-linear factor can carry more than `L` labels, so the bound
   has no head term: `G0.card ≤ s₁ + ∑ labels`, each value-linear factor costs at most `L`, each
   nonlinear factor at most `max L price`.
2. `removed_heads`: with `R` the set of heads carrying more than `H` bad labels, every head of `R`
   has joint core at least `t - e / H`, distinct heads of `R` share at most `d` core sites, the
   labels off `R` meet every head in at most `H` points, and the labels on `R` are bounded by
   `j (e + 1)`, by the collinear core-union charge, and by its Bonferroni form.
3. `ownership`: `p` cores of size at least `c` with pairwise overlaps at most `d` give an ownership
   count `own x ≤ p` with `∑ own = p c`, `∑ own² ≤ p c + p (p - 1) d`, and
   `∑_{x ∈ S} own x ≤ ∑_i |S ∩ C_i|`.
4. `conditioned_surface`: a mixed Hasse surface with site orders `r - u own(x)` and strict
   coordinate weight `w ≤ r t - p u d`, from a per-site row inequality and a global count; it
   vanishes on every section whose agreement set `S` has `t ≤ |S|` and `∑_{x ∈ S} own x ≤ p d`.
5. `agreement_core_inter_le`: a polynomial section of degree at most `d` that is not the head
   `A + z B` at its own scalar agrees with the received line on at most `d` sites of that head's
   joint core.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.SecondPrimeResidualAccounting

open Finset Polynomial Code
open ArkLib.ProximityGap.Frontier.GeneralLinearFactorExtraction
open ArkLib.ProximityGap.Frontier.SecondPrimePrimitiveSurface
open ArkLib.ProximityGap.Frontier.SecondPrimeSectionResultant
open ArkLib.ProximityGap.Frontier.SecondPrimeCoordinateWeight
open ArkLib.ProximityGap.Frontier.WeightedSylvesterDegree
open ArkLib.ProximityGap.Frontier.HalfPredecessorBadEventRichPointBridge
open ArkLib.ProximityGap.Frontier.HalfPredecessorLineCoreGeometry
open ArkLib.ProximityGap.Frontier.HalfPredecessorSecantLines
open ArkLib.ProximityGap.Frontier.TwoSurfaceFactorAccounting
open ArkLib.ProximityGap.Frontier.SecondPrimeEighthAssembly
open ArkLib.ProximityGap.Frontier.HalfPredecessorRateQuarterDeterminantMultiplicity
open scoped NNReal

/-! ## Residual factor accounting on a subset of the bad scalars -/

section Residual

variable {I F K : Type} [Fintype I] [Nonempty I] [DecidableEq I]
variable [Field F] [Fintype F] [DecidableEq F] [Field K] [Infinite K]

/-- Two-surface factor accounting on a subset `G0` of the bad scalars in which every head carries
at most `L` labels. -/
theorem residual_accounting {dom : I ↪ F} {d n t : ℕ} {δ : ℝ≥0}
    {u : WordStack F (Fin 2) I} (φ : F →+* K)
    (fam : BadScalarRichPointFamily dom (d + 1) δ u) (G0 : Finset F) (hG0 : G0 ⊆ fam.G)
    (hn : Fintype.card I = n) (ht : t ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (hdt : d < t) (hJ : n * d < t ^ 2)
    {b₁ s₁ W₁ s₂ L : ℕ} (hs₂ : 1 ≤ s₂) (hs₂L : s₂ < L + 1)
    (Q₁ Q₂ : K[X][X][X]) (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0)
    (hQ₁Deg : Q₁.natDegree ≤ b₁) (hQ₁Tot : TotalDegreeLe Q₁ s₁) (hQ₁Wt : weight d Q₁ ≤ W₁)
    (hQ₂Tot : TotalDegreeLe Q₂ s₂)
    (hQ₁Root : ∀ z ∈ G0, Q₁.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0)
    (hComp : ∀ (f : K[X][X][X]) (G : Finset F), Irreducible f → 0 < f.natDegree → f ∣ Q₁ →
      G ⊆ G0 → L < G.card →
      (∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0) → f ∣ Q₂)
    (hLinGap : (s₂ * (L + 1 - s₂) + 3 * (L + 1) * (s₂ - 1)) * n <
      (L + 1) * (L + 1 - s₂) * (t - d))
    (hNoHead : ∀ h ∈ lineParameters fam, ∀ G ⊆ G0, G ⊆ pointsOn fam h → G.card ≤ L)
    {price : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hcap : NonlinearComponentCap price)
    (hchar : ∀ r : ℕ, 0 < r → r ≤ max ((2 * b₁ - 2) * W₁) b₁ → (r : K) ≠ 0) :
    ∃ (l : ℕ) (S : Finset K[X][X][X]) (labels : K[X][X][X] → ℕ),
      l ≤ b₁ ∧ (∀ f ∈ S, 0 < f.natDegree) ∧ (∑ f ∈ S, f.natDegree = l) ∧
      G0.card ≤ s₁ + ∑ f ∈ S, labels f ∧
      (∀ f ∈ S, labels f ≤
        if f.natDegree ≤ 1 then L
        else max L (price n d t (W₁ - (l - f.natDegree) * d) s₂ f.natDegree)) := by
  classical
  have hQ₁CoeffDeg : ∀ j, (Q₁.coeff j).natDegree ≤ s₁ := by
    intro j
    by_cases hj : Q₁.coeff j = 0
    · simp [hj]
    · have := hQ₁Tot j hj; omega
  obtain ⟨P₁, E₀, hP₁ne, hP₁prim, hP₁dvd, hP₁deg, hE₀sub, hE₀card, hP₁root⟩ :=
    primitive_surface φ hQ₁ G0 (fun z => (fam.q z).map φ) s₁ hQ₁CoeffDeg hQ₁Root
  obtain ⟨Fset, hFmem, hFnon, hFprodDvd, hFsumDeg, hFcov⟩ :=
    nonassociated_factor_cover P₁ hP₁ne hP₁prim
  have hFne : ∀ f ∈ Fset, f ≠ 0 := fun f hf => (hFmem f hf).1.ne_zero
  have hFdvdQ₁ : ∀ f ∈ Fset, f ∣ Q₁ := fun f hf => (hFmem f hf).2.2.trans hP₁dvd
  have hFprodDvdQ₁ : (∏ f ∈ Fset, f) ∣ Q₁ := hFprodDvd.trans hP₁dvd
  let l := ∑ f ∈ Fset, f.natDegree
  have hl : l ≤ b₁ := hFsumDeg.trans (hP₁deg.le.trans hQ₁Deg)
  let G₁ := G0 \ E₀
  have hG₁cov : ∀ z ∈ G₁, ∃ f ∈ Fset, f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0 := by
    intro z hz
    obtain ⟨hzG, hzE⟩ := Finset.mem_sdiff.mp hz
    exact hFcov (φ z) ((fam.q z).map φ) (hP₁root z hzG hzE)
  obtain ⟨assign, hAsub, hAroot, _, hAcard⟩ :=
    exists_disjoint_assignment G₁ Fset
      (fun z f => f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0) hG₁cov
  have hAsubG0 : ∀ f ∈ Fset, assign f ⊆ G0 := fun f hf =>
    (hAsub f hf).trans Finset.sdiff_subset
  have hAsubG : ∀ f ∈ Fset, assign f ⊆ fam.G := fun f hf => (hAsubG0 f hf).trans hG0
  refine ⟨l, Fset, fun f => (assign f).card, hl, fun f hf => (hFmem f hf).2.1, rfl, ?_, ?_⟩
  · have hE : G0.card = E₀.card + G₁.card := by
      have h := Finset.card_sdiff_add_card_eq_card hE₀sub
      dsimp only [G₁]; omega
    rw [hE, hAcard]
    exact Nat.add_le_add_right hE₀card _
  intro f hf
  have hdegpos := (hFmem f hf).2.1
  by_cases hfDeg1 : f.natDegree ≤ 1
  · simp only [hfDeg1, ↓reduceIte]
    by_contra hbig
    push Not at hbig
    have hfQ₂ : f ∣ Q₂ := hComp f (assign f) (hFmem f hf).1 hdegpos (hFdvdQ₁ f hf)
      (hAsubG0 f hf) hbig (hAroot f hf)
    have hfTot : TotalDegreeLe f s₂ := by
      have hQ₂t := totalDegree_le_of_totalDegreeLe hQ₂Tot
      obtain ⟨R, hR⟩ := hfQ₂
      have hRne : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hQ₂)
      have hft : Bivariate.totalDegree f ≤ s₂ := by
        rw [hR, Bivariate.totalDegree_mul (hFne f hf) hRne] at hQ₂t
        omega
      exact fun j hj => (totalDegreeLe_self f j hj).trans hft
    obtain ⟨h, hhMem, hsub⟩ := linear_factor_is_head_of_gap φ fam hs₂ hs₂L hdt hn ht hLinGap
      f (hFmem f hf).1 (by omega) hfTot (assign f) (hAsubG f hf) hbig (hAroot f hf)
    have := hNoHead h hhMem (assign f) (hAsubG0 f hf) hsub
    omega
  · simp only [hfDeg1, ↓reduceIte]
    have hb2 : 2 ≤ f.natDegree := by omega
    by_cases hsmall : (assign f).card ≤ L
    · exact hsmall.trans (le_max_left _ _)
    · push Not at hsmall
      apply le_trans _ (le_max_right _ _)
      have hfQ₂ : f ∣ Q₂ := hComp f (assign f) (hFmem f hf).1 hdegpos (hFdvdQ₁ f hf)
        (hAsubG0 f hf) hsmall (hAroot f hf)
      have hfTot : TotalDegreeLe f s₂ := by
        have hQ₂t := totalDegree_le_of_totalDegreeLe hQ₂Tot
        obtain ⟨R, hR⟩ := hfQ₂
        have hRne : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hQ₂)
        have hft : Bivariate.totalDegree f ≤ s₂ := by
          rw [hR, Bivariate.totalDegree_mul (hFne f hf) hRne] at hQ₂t
          omega
        exact fun j hj => (totalDegreeLe_self f j hj).trans hft
      have hfWt : weight d f ≤ W₁ - (l - f.natDegree) * d :=
        (factor_weight_le_residual hQ₁ Fset hFne hFprodDvdQ₁ d hf).trans
          (Nat.sub_le_sub_right hQ₁Wt _)
      have hfDegLe : f.natDegree ≤ b₁ :=
        (Finset.single_le_sum (f := natDegree) (fun _ _ => Nat.zero_le _) hf).trans hl
      have hcharF : ∀ r : ℕ, 0 < r →
          r ≤ max ((2 * f.natDegree - 2) * (W₁ - (l - f.natDegree) * d) -
            f.natDegree * (f.natDegree - 1) * d) f.natDegree →
          (r : K) ≠ 0 := by
        intro r hrpos hrle
        apply hchar r hrpos
        have h1 : (2 * f.natDegree - 2) * (W₁ - (l - f.natDegree) * d) -
            f.natDegree * (f.natDegree - 1) * d ≤ (2 * b₁ - 2) * W₁ := by
          apply (Nat.sub_le _ _).trans
          exact Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
        exact hrle.trans (max_le_max h1 hfDegLe)
      have hbound := nonlinear_population_le_of_cap hcap φ fam ht (hn ▸ hJ) f (hFmem f hf).1
        hb2 hfTot hfWt hcharF (assign f) (hAsubG f hf) (hAroot f hf)
      rwa [hn] at hbound

end Residual

#print axioms residual_accounting

/-! ## Sections off a head meet its joint core in at most `d` sites -/

section CoreMeet

variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

/-- A polynomial section of degree at most `d` which is not the polynomial head `A + z B` at its
own scalar agrees with the received line on at most `d` sites of the joint core of `(A, B)`. -/
theorem agreement_core_inter_le (dom : I ↪ F) (u₀ u₁ : I → F) {d : ℕ} (q A B : F[X]) (z : F)
    (hq : q.natDegree ≤ d) (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ d)
    (hne : q ≠ A + C z * B) :
    (fullAgreement dom u₀ u₁ z q ∩ jointCore dom u₀ u₁ A B).card ≤ d := by
  classical
  set S := fullAgreement dom u₀ u₁ z q ∩ jointCore dom u₀ u₁ A B with hS
  by_contra hlt
  push Not at hlt
  have hD : q - (A + C z * B) ≠ 0 := sub_ne_zero.mpr hne
  apply hD
  have hdeg : (q - (A + C z * B)).natDegree ≤ d := by
    apply (natDegree_sub_le _ _).trans (max_le hq _)
    apply (natDegree_add_le _ _).trans (max_le hA _)
    exact natDegree_C_mul_le _ _ |>.trans hB
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun x : S => dom (x : I))
    (dom.injective.comp Subtype.val_injective)
  · intro x
    have hx : (x : I) ∈ fullAgreement dom u₀ u₁ z q ∩ jointCore dom u₀ u₁ A B := x.property
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
    simp only [fullAgreement, jointCore, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    simp only [eval_sub, eval_add, eval_mul, eval_C, h1, h2.1, h2.2, sub_self]
  · simpa using hdeg.trans_lt hlt

end CoreMeet

/-! ## Ownership counts for chosen cores -/

section Ownership

/-- Ownership counts for `p` cores of size at least `c` with pairwise overlaps at most `d`:
exactly `c` sites are taken from each core. -/
theorem ownership {I : Type*} [Fintype I] [DecidableEq I] {p c d : ℕ} (C : Fin p → Finset I)
    (hc : ∀ i, c ≤ (C i).card) (hd : ∀ i j, i ≠ j → (C i ∩ C j).card ≤ d) :
    ∃ own : I → ℕ, (∀ x, own x ≤ p) ∧ (∑ x, own x = p * c) ∧
      (∑ x, own x ^ 2 ≤ p * c + p * (p - 1) * d) ∧
      ∀ S : Finset I, ∑ x ∈ S, own x ≤ ∑ i, (S ∩ C i).card := by
  classical
  have hsub : ∀ i, ∃ D : Finset I, D ⊆ C i ∧ D.card = c := fun i =>
    Finset.exists_subset_card_eq (hc i)
  choose D hDsub hDcard using hsub
  let own : I → ℕ := fun x => (Finset.univ.filter fun i : Fin p => x ∈ D i).card
  have hown_sum : ∀ x, own x = ∑ i : Fin p, if x ∈ D i then 1 else 0 := fun x => by
    simp only [own, Finset.card_filter]
  have hS : ∀ S : Finset I, ∑ x ∈ S, own x = ∑ i : Fin p, (S ∩ D i).card := by
    intro S
    simp_rw [hown_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
  refine ⟨own, fun x => ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · rw [hS Finset.univ]
    simp [Finset.univ_inter, hDcard, Finset.sum_const, Finset.card_univ, mul_comm]
  · have hpoint : ∀ x, own x ^ 2 = ∑ i : Fin p, ∑ j : Fin p,
        if x ∈ D i ∩ D j then 1 else 0 := by
      intro x
      rw [sq, hown_sum x, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hi : x ∈ D i <;> by_cases hj : x ∈ D j <;> simp [hi, hj]
    have hsq : ∑ x, own x ^ 2 = ∑ i : Fin p, ∑ j : Fin p, (D i ∩ D j).card := by
      simp_rw [hpoint]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsq]
    have hinner : ∀ i : Fin p, ∑ j : Fin p, (D i ∩ D j).card ≤ c + (p - 1) * d := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ (fun j => (D i ∩ D j).card) (Finset.mem_univ i),
        Finset.inter_self, hDcard]
      apply Nat.add_le_add_left
      calc ∑ j ∈ Finset.univ.erase i, (D i ∩ D j).card
          ≤ ∑ _j ∈ Finset.univ.erase i, d := Finset.sum_le_sum fun j hj =>
            (Finset.card_le_card (Finset.inter_subset_inter (hDsub i) (hDsub j))).trans
              (hd i j (Finset.ne_of_mem_erase hj).symm)
        _ = (p - 1) * d := by simp [Finset.card_erase_of_mem]
    calc ∑ i : Fin p, ∑ j : Fin p, (D i ∩ D j).card
        ≤ ∑ _i : Fin p, (c + (p - 1) * d) := Finset.sum_le_sum fun i _ => hinner i
      _ = p * c + p * (p - 1) * d := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  · intro S
    rw [hS S]
    exact Finset.sum_le_sum fun i _ =>
      Finset.card_le_card (Finset.inter_subset_inter_left (hDsub i))

end Ownership

/-! ## Conditioned mixed Hasse surfaces -/

section Conditioned

open SecondPrimeQuarticInterpolation HalfSuccessorJetInterpolation

/-- Number of scalar-coefficient equations of one mixed Hasse jet of order `r`. -/
def rows (s r : ℕ) : ℕ := ∑ j ∈ range r, (r - j) * (s + 1 - j)

/-- Number of monomials of value degree at most `v`, total scalar/value degree at most `s` and
strict coordinate weight `w`. -/
def cols (s v d w : ℕ) : ℕ := ∑ j ∈ range (v + 1), (s + 1 - j) * (w - j * d)

theorem card_rows (s r : ℕ) : Fintype.card (JetRows s r) = rows s r := by
  simp only [JetRows, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, rows]
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ => (r - j) * (s + 1 - j)) r

theorem card_cols (s v d w : ℕ) : Fintype.card (Monomials s v d w) = cols s v d w := by
  simp only [Monomials, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, cols]
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ => (s + 1 - j) * (w - j * d)) (v + 1)

/-- A mixed Hasse surface with site orders `r - u own(x)` and strict coordinate weight `w`. It
contains every section whose agreement set `S` has at least `t` sites and ownership sum at most
`p d`. The row inequality `hlocal` is the per-site estimate; `hcount` is the global count after
the single and squared ownership sums. -/
theorem conditioned_surface {K : Type} [Field K] {ι : Type*} [Fintype ι] (dom : ι ↪ K)
    (u v : ι → K) {r b s drop d t w p c : ℕ} (own : ι → ℕ) (hown : ∀ x, own x ≤ p)
    (hsum : ∑ x, own x = p * c) (hsq : ∑ x, own x ^ 2 ≤ p * c + p * (p - 1) * d)
    (hw : 0 < w) (hdrop : drop * p ≤ r) (hrs : r ≤ s + 1) (hwt : w ≤ r * t - p * drop * d)
    (hlocal : ∀ m ≤ p, 2 * rows s (r - drop * m) + 2 * m * (rows s r - rows s (r - drop)) +
      m * (drop ^ 2 * (s + 1)) ≤ 2 * rows s r + m ^ 2 * (drop ^ 2 * (s + 1)))
    (hcount : 2 * Fintype.card ι * rows s r + p * (p - 1) * d * (drop ^ 2 * (s + 1)) <
      2 * cols s b d w + 2 * (p * c) * (rows s r - rows s (r - drop))) :
    ∃ Q : K[X][X][X], Q ≠ 0 ∧
      (∀ j i x, ((Q.coeff j).coeff i).coeff x ≠ 0 → j ≤ b ∧ i + j ≤ s ∧ x + j * d < w) ∧
      ∀ z : K, ∀ q : K[X], q.natDegree ≤ d → ∀ S : Finset ι, t ≤ S.card →
        ∑ x ∈ S, own x ≤ p * d →
        (∀ x ∈ S, q.eval (dom x) = u x + z * v x) → Q.eval₂ (evalRingHom (C z)) q = 0 := by
  classical
  set saving := rows s r - rows s (r - drop)
  set pair := drop ^ 2 * (s + 1)
  have hm (x : ι) : drop * own x ≤ r := (Nat.mul_le_mul_left _ (hown x)).trans hdrop
  have hroom : Fintype.card ((x : ι) × JetRows s (r - drop * own x)) <
      Fintype.card (Monomials s b d w) := by
    rw [Fintype.card_sigma, card_cols]
    simp_rw [card_rows]
    have total := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hlocal (own x) (hown x))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at total
    rw [hsum] at total
    have hsq' : (∑ x, own x ^ 2) * pair ≤ (p * c + p * (p - 1) * d) * pair :=
      Nat.mul_le_mul_right _ hsq
    have hconst : ∑ _x : ι, 2 * rows s r = 2 * Fintype.card ι * rows s r := by
      simp [Finset.sum_const, Finset.card_univ]; ring
    have hsum2 : ∑ x : ι, 2 * own x * saving = 2 * (p * c) * saving := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum]
    have hsum3 : ∑ x : ι, own x * pair = p * c * pair := by
      rw [← Finset.sum_mul, hsum]
    have hsum4 : ∑ x : ι, own x ^ 2 * pair = (∑ x, own x ^ 2) * pair := by
      rw [← Finset.sum_mul]
    have hsum1 : ∑ x : ι, 2 * rows s (r - drop * own x) = 2 * ∑ x, rows s (r - drop * own x) := by
      rw [Finset.mul_sum]
    have hbig : ∑ x : ι, (2 * rows s (r - drop * own x) + 2 * own x * saving + own x * pair) ≤
        ∑ x : ι, (2 * rows s r + own x ^ 2 * pair) :=
      Finset.sum_le_sum (fun x _ => hlocal (own x) (hown x))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum1, hsum2,
      hsum3, hconst, hsum4] at hbig
    have hexp : (p * c + p * (p - 1) * d) * pair = p * c * pair + p * (p - 1) * d * pair := by
      ring
    have hcount' : 2 * Fintype.card ι * rows s r + p * (p - 1) * d * pair <
        2 * cols s b d w + 2 * (p * c) * saving := hcount
    nlinarith only [hbig, hsq', hexp, hcount']
  obtain ⟨a, ha, _, hf⟩ := exists_order_surface dom u v (fun x => r - drop * own x) hw
    (fun x => (Nat.sub_le _ _).trans hrs) hroom
  refine ⟨surface a, surface_ne_zero ha, fun _ _ _ hq => surface_support a hq, ?_⟩
  intro z q hq S hS hov ag
  rw [surface_eval]
  apply hf z q hq S _ ag
  have add := Finset.sum_congr (s₁ := S) rfl (fun x _ => Nat.sub_add_cancel (hm x))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at add
  simp only [Finset.sum_const, smul_eq_mul] at add
  have low := Nat.mul_le_mul_left r hS
  have high := Nat.mul_le_mul_left drop hov
  rw [Nat.mul_comm S.card r] at add
  have rearrange : drop * (p * d) = p * drop * d := by ring
  omega

end Conditioned

/-! ## Removed heads -/

section Heads

variable {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
variable [Field F] [Fintype F] [DecidableEq F]

/-- Labels on `j` heads: `j (e + 1)`, and for `j ≥ 3` (collinear heads) also the core-union charge
`j n - (j - 1) U` with `U` the larger of the Cauchy–Schwarz and Bonferroni union bounds. -/
def headMass (n e d c j : ℕ) : ℕ :=
  if j < 3 then j * (e + 1)
  else
    let den := c + (j - 1) * d
    let U := max ((j * c ^ 2 + den - 1) / den) (j * c - j.choose 2 * d)
    min (j * (e + 1)) (j * n - (j - 1) * U)

/-- Arithmetic of the union charge: a larger union lower bound gives a smaller charge. -/
theorem union_charge_le {j n U V : ℕ} (hj : 1 ≤ j) (hU : U ≤ n) (hV : V ≤ U) :
    U + (n - U) * j ≤ j * n - (j - 1) * V := by
  have h1 : (n - U) * j + U * j = n * j := by rw [← Nat.add_mul, Nat.sub_add_cancel hU]
  have h2 : (j - 1) * U + U = U * j := by
    rw [Nat.mul_comm U j]
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp [Nat.add_mul, Nat.add_comm]
  have h3 : (j - 1) * V ≤ (j - 1) * U := Nat.mul_le_mul_left _ hV
  rw [Nat.mul_comm j n]
  omega

/-- The labels on any set of heads with joint cores of size at least `c` are bounded by
`headMass`, when three such cores overflow the domain. -/
theorem head_mass_le {dom : I ↪ F} {d : ℕ} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom (d + 1) δ u) {n t e c : ℕ}
    (hn : Fintype.card I = n) (ht : t ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊) (hte : t + e = n)
    (H : Finset (LineParameter F)) (hH : H ⊆ lineParameters fam)
    (hcore : ∀ h ∈ H, c ≤ (jointCore dom (u 0) (u 1) h.1 h.2).card)
    (hover : n + 2 * d < 3 * c) :
    (H.biUnion (pointsOn fam)).card ≤ headMass n e d c H.card := by
  classical
  have hsep : (H.biUnion (pointsOn fam)).card ≤ H.card * (e + 1) :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun h hh =>
      line_occupancy_le_e_add_one fam hn ht hte (hH hh)).trans_eq (by simp))
  unfold headMass
  by_cases hlt : H.card < 3
  · simp only [hlt, ↓reduceIte]; exact hsep
  simp only [hlt, ↓reduceIte]
  refine le_min hsep ?_
  obtain ⟨a, b, hab, hcoll⟩ := collinear_of_three_core_overflow fam hn H hH (by omega) hcore
    (by simpa using hover)
  have hcol := _root_.ProximityGap.TerminalCollinearHeadCount.collinear_card fam H hH a b hab hcoll
  let Cr (h : LineParameter F) := jointCore dom (u 0) (u 1) h.1 h.2
  let Uset := H.biUnion Cr
  change (H.biUnion (pointsOn fam)).card ≤ Uset.card + (Fintype.card I - Uset.card) * H.card at hcol
  rw [hn] at hcol
  have hUn : Uset.card ≤ n := hn ▸ Finset.card_le_univ Uset
  have hpair : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ ≠ h₂ → (Cr h₁ ∩ Cr h₂).card ≤ d := fun h₁ hh₁ h₂ hh₂ hne =>
    by simpa using pairwise_core_inter_le fam (by omega) (hH hh₁) (hH hh₂) hne
  have hcs := cauchy_core_union H Cr hcore hpair
  have hbf := bonferroni_core_union H Cr hcore hpair
  change _ ≤ Uset.card at hcs
  change _ ≤ Uset.card at hbf
  exact hcol.trans (union_charge_le (by omega) hUn (max_le hcs hbf))

/-- No set of more than `J - 1` heads with cores of size at least `c` exists when the
Cauchy–Schwarz union bound for `J` such cores exceeds the domain. -/
theorem card_lt_of_union_overflow {dom : I ↪ F} {d : ℕ} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom (d + 1) δ u) {n c J : ℕ} (hn : Fintype.card I = n)
    (H : Finset (LineParameter F)) (hH : H ⊆ lineParameters fam)
    (hcore : ∀ h ∈ H, c ≤ (jointCore dom (u 0) (u 1) h.1 h.2).card)
    (hJ : n < (J * c ^ 2 + (c + (J - 1) * d) - 1) / (c + (J - 1) * d)) :
    H.card < J := by
  classical
  by_contra hge
  push Not at hge
  obtain ⟨H₀, hsub, hcard⟩ := Finset.exists_subset_card_eq hge
  let Cr (h : LineParameter F) := jointCore dom (u 0) (u 1) h.1 h.2
  have hcs := cauchy_core_union H₀ Cr (fun h hh => hcore h (hsub hh))
    (fun h₁ hh₁ h₂ hh₂ hne => by
      simpa using pairwise_core_inter_le fam (by omega) (hH (hsub hh₁)) (hH (hsub hh₂)) hne)
  rw [hcard] at hcs
  have hUn : (H₀.biUnion Cr).card ≤ n := hn ▸ Finset.card_le_univ _
  omega

/-- The heads carrying more than `H` labels: cores of size at least `t - e / H`, and every subset
of the remaining labels that lies on one head has at most `H` elements. -/
theorem removed_heads {dom : I ↪ F} {d : ℕ} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom (d + 1) δ u) {n t e H : ℕ}
    (hn : Fintype.card I = n) (ht : t ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊) (hte : t + e = n)
    (hH : 0 < H) :
    (∀ h ∈ (lineParameters fam).filter (fun h => H < (pointsOn fam h).card),
      t - e / H ≤ (jointCore dom (u 0) (u 1) h.1 h.2).card) ∧
    (∀ h ∈ lineParameters fam, ∀ G ⊆ fam.G \
      ((lineParameters fam).filter (fun h => H < (pointsOn fam h).card)).biUnion (pointsOn fam),
      G ⊆ pointsOn fam h → G.card ≤ H) := by
  classical
  refine ⟨fun h hh => ?_, fun h hh G hG hGh => ?_⟩
  · obtain ⟨hmem, hrich⟩ := Finset.mem_filter.mp hh
    exact rich_head_core_ge fam hn ht hte hH hmem hrich
  · by_cases hrich : H < (pointsOn fam h).card
    · have hempty : G = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro z hz
        have h1 := hG hz
        have h2 : z ∈ ((lineParameters fam).filter (fun h => H < (pointsOn fam h).card)).biUnion
            (pointsOn fam) :=
          Finset.mem_biUnion.mpr ⟨h, Finset.mem_filter.mpr ⟨hh, hrich⟩, hGh hz⟩
        exact (Finset.mem_sdiff.mp h1).2 h2
      simp [hempty]
    · push Not at hrich
      exact (Finset.card_le_card hGh).trans hrich

end Heads

/-! ## Companion divisibility on a subset -/

section Companion

variable {I F K : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F] [Field K]

/-- `TwoSurfaceFactorAccounting.companion_dvd_of_resultant` for a companion that vanishes only on
a subset `G0` of the bad scalars. -/
theorem companion_dvd_on {dom : I ↪ F} {d : ℕ} {δ : ℝ≥0} [Fintype F]
    {u : WordStack F (Fin 2) I} (φ : F →+* K)
    (fam : BadScalarRichPointFamily dom (d + 1) δ u) (G0 : Finset F)
    {b₁ s₁ b₂ s₂ L : ℕ}
    (Q₁ Q₂ : K[X][X][X]) (hQ₁ : Q₁ ≠ 0)
    (hQ₁Deg : Q₁.natDegree ≤ b₁) (hQ₁Tot : TotalDegreeLe Q₁ s₁)
    (hQ₂Deg : Q₂.natDegree ≤ b₂) (hQ₂Tot : TotalDegreeLe Q₂ s₂)
    (hQ₂Root : ∀ z ∈ G0, Q₂.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0)
    (hL : b₁ * s₂ + b₂ * s₁ ≤ L) :
    ∀ (f : K[X][X][X]) (G : Finset F), Irreducible f → 0 < f.natDegree → f ∣ Q₁ →
      G ⊆ G0 → L < G.card →
      (∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0) → f ∣ Q₂ := by
  intro f G hIrr hPos hfQ₁ hGsub hGL hroot
  have hfDeg : f.natDegree ≤ b₁ := (natDegree_le_of_dvd hfQ₁ hQ₁).trans hQ₁Deg
  have hfTot : TotalDegreeLe f s₁ := by
    have hQ₁t := totalDegree_le_of_totalDegreeLe hQ₁Tot
    obtain ⟨R, hR⟩ := hfQ₁
    have hft : Bivariate.totalDegree f ≤ s₁ := by
      rw [hR, Bivariate.totalDegree_mul hIrr.ne_zero (right_ne_zero_of_mul (hR ▸ hQ₁))] at hQ₁t
      omega
    exact fun j hj => (totalDegreeLe_self f j hj).trans hft
  apply divides_of_many_sections φ f Q₂ hIrr hPos hfTot hQ₂Tot G (fun z => (fam.q z).map φ)
    (fun z hz => ⟨hroot z hz, hQ₂Root z (hGsub hz)⟩)
  have h1 : f.natDegree * s₂ ≤ b₁ * s₂ := Nat.mul_le_mul_right s₂ hfDeg
  have h2 : Q₂.natDegree * s₁ ≤ b₂ * s₁ := Nat.mul_le_mul_right s₁ hQ₂Deg
  exact (Nat.sub_le _ _).trans_lt (by omega)

end Companion

#print axioms agreement_core_inter_le
#print axioms ownership
#print axioms conditioned_surface
#print axioms union_charge_le
#print axioms head_mass_le
#print axioms card_lt_of_union_overflow
#print axioms removed_heads
#print axioms companion_dvd_on

end ArkLib.ProximityGap.Frontier.SecondPrimeResidualAccounting
