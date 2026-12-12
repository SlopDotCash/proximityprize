/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Thomas Coratger

Adapted from Verified-zkEVM/ArkLib at 370f108738ec0cbf06ec4c561ce8e840f16d52dc.
-/
module

public import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Theorem
public import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Affine combiner bounds with the Johnson factor rounded down

The intermediate quantity counts labels. Taking its floor before multiplying by
the fiber bound strengthens the persistent count in CWYZ26 Lemma 4.5 and the
interpolation estimate in Theorem 4.10. The pinned real-valued API stays available.

The rational-pair argument and the threshold comparison use private helpers
from the source proof. The public definitions are the pinned ones.
-/

@[expose] public section

namespace Finset

/-- A Johnson count for a family whose members are grouped by a label, with the floor of the
Johnson factor.

Let `n` be the size of the ambient type and assume `n D < A²`.
Each member `c ∈ C` has a set `S c` of at least `A` elements.
Members with distinct labels have sets meeting in at most `D` elements.
Each label is shared by at most `M` members.
Then `C` has at most `⌊n (A - D) / (A² - n D)⌋ · M` members.
The division and the subtractions are in `ℕ`, so the quotient is the floor.
If `A < D`, no set of `A` elements exists in the ambient type and `C` is empty. -/
theorem card_le_div_mul_of_fiber_card_le_of_inter_card_le {α β ι : Type*} [DecidableEq β]
    [Fintype ι] [DecidableEq ι] (C : Finset α) (π : α → β) (S : α → Finset ι) {A D M : ℕ}
    (hden : Fintype.card ι * D < A * A) (hclose : ∀ c ∈ C, A ≤ (S c).card)
    (hpair : ∀ c ∈ C, ∀ c' ∈ C, π c ≠ π c' → (S c ∩ S c').card ≤ D)
    (hfiber : ∀ c ∈ C, (C.filter fun c' ↦ π c' = π c).card ≤ M) :
    C.card ≤ Fintype.card ι * (A - D) / (A * A - Fintype.card ι * D) * M := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, -⟩
  · simp
  have : Nonempty α := ⟨c₀⟩
  -- Each label class has at most `M` members.
  set T := C.image π
  have hCT : C.card ≤ M * T.card := card_le_mul_card_image C M fun p hp ↦ by
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hp
    exact hfiber c hc
  -- One representative per label gives a family with small pairwise intersections.
  have hrep : ∀ p ∈ T, ∃ c ∈ C, π c = p := fun p hp ↦ mem_image.mp hp
  choose! rep hrepC hrepπ using hrep
  have hJ := card_mul_sq_sub_card_mul_le_of_inter_card_le T (S ∘ rep) A D
    (fun p hp ↦ hclose _ (hrepC p hp)) fun p hp p' hp' hne ↦
      hpair _ (hrepC p hp) _ (hrepC p' hp') (by rwa [hrepπ p hp, hrepπ p' hp'])
  -- The number of labels is a natural number, so it is at most the floor.
  have hT : T.card ≤ Fintype.card ι * (A - D) / (A * A - Fintype.card ι * D) :=
    (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hden)).mpr hJ
  calc C.card ≤ M * T.card := hCT
    _ ≤ M * (Fintype.card ι * (A - D) / (A * A - Fintype.card ι * D)) :=
        Nat.mul_le_mul_left M hT
    _ = _ := Nat.mul_comm _ _

end Finset

namespace ReedSolomon

open Polynomial Finset

variable {F : Type*} [Field F] [DecidableEq F] {ι : Type*} [Fintype ι]

/-- The rational pair `(P - (α + β X) H / L, H / L)`. -/
private noncomputable def floorPair (α β : F) (P H L : F[X]) : RatFunc F × RatFunc F :=
  (algebraMap F[X] (RatFunc F) P - algebraMap F[X] (RatFunc F) (affineMultiplier α β) *
      (algebraMap F[X] (RatFunc F) H / algebraMap F[X] (RatFunc F) L),
    algebraMap F[X] (RatFunc F) H / algebraMap F[X] (RatFunc F) L)

open Classical in
/-- Persistence sets for candidates of degree at most `d` with distinct rational pairs
have at most `d + 1` common points. -/
private theorem floorPair_inter_le {domain : ι ↪ F} {f g : ι → F} {d : ℕ}
    {α₀ β₀ α₁ β₁ : F} {P₀ H₀ L₀ P₁ H₁ L₁ : F[X]} (hP₀ : P₀.degree ≤ d) (hP₁ : P₁.degree ≤ d)
    (hL₀ : L₀ ≠ 0) (hL₁ : L₁ ≠ 0) (hL₀d : L₀.degree ≤ 1) (hL₁d : L₁.degree ≤ 1)
    (hH₀ : H₀.degree ≤ d) (hH₁ : H₁.degree ≤ d)
    (hne : floorPair α₀ β₀ P₀ H₀ L₀ ≠ floorPair α₁ β₁ P₁ H₁ L₁) :
    #(affinePersistenceSet domain f g α₀ β₀ P₀ H₀ L₀ ∩
      affinePersistenceSet domain f g α₁ β₁ P₁ H₁ L₁) ≤
      d + 1 := by
  set s := affinePersistenceSet domain f g α₀ β₀ P₀ H₀ L₀ ∩
      affinePersistenceSet domain f g α₁ β₁ P₁ H₁ L₁
  have hmem : ∀ i ∈ s, (P₀.eval (domain i) = f i + (α₀ + β₀ * domain i) * g i ∧
      H₀.eval (domain i) = L₀.eval (domain i) * g i) ∧
      (P₁.eval (domain i) = f i + (α₁ + β₁ * domain i) * g i ∧
      H₁.eval (domain i) = L₁.eval (domain i) * g i) := by
    intro i hi
    simp only [s, mem_inter, mem_affinePersistenceSet] at hi
    exact ⟨⟨hi.1.1, hi.1.2.2⟩, ⟨hi.2.1, hi.2.2.2⟩⟩
  have hinj : Set.InjOn domain (s : Set ι) := domain.injective.injOn
  have hL₀' : algebraMap F[X] (RatFunc F) L₀ ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr hL₀
  have hL₁' : algebraMap F[X] (RatFunc F) L₁ ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr hL₁
  have nP₀ := natDegree_le_of_degree_le hP₀
  have nP₁ := natDegree_le_of_degree_le hP₁
  have nH₀ := natDegree_le_of_degree_le hH₀
  have nH₁ := natDegree_le_of_degree_le hH₁
  have nL₀ : L₀.natDegree ≤ 1 := natDegree_le_of_degree_le hL₀d
  have nL₁ : L₁.natDegree ≤ 1 := natDegree_le_of_degree_le hL₁d
  have nA₀ : (affineMultiplier α₀ β₀).natDegree ≤ 1 :=
    natDegree_le_of_degree_le (degree_affineMultiplier_le α₀ β₀)
  have nA₁ : (affineMultiplier α₁ β₁).natDegree ≤ 1 :=
    natDegree_le_of_degree_le (degree_affineMultiplier_le α₁ β₁)
  by_cases hG : algebraMap F[X] (RatFunc F) H₀ / algebraMap F[X] (RatFunc F) L₀ =
      algebraMap F[X] (RatFunc F) H₁ / algebraMap F[X] (RatFunc F) L₁
  · -- Equal second components: the first components differ.
    set R := (P₀ - P₁) * L₀ - (affineMultiplier α₀ β₀ - affineMultiplier α₁ β₁) * H₀
    have hR : R ≠ 0 := by
      intro hR
      refine hne (Prod.ext ?_ hG)
      have hR' := congrArg (algebraMap F[X] (RatFunc F)) hR
      simp only [R, map_sub, map_mul, map_zero] at hR'
      simp only [floorPair, ← hG]
      field_simp
      linear_combination hR'
    refine (card_le_natDegree_of_injOn_of_eval_eq_zero hR hinj fun i hi ↦ ?_).trans ?_
    · obtain ⟨⟨h0, h0'⟩, ⟨h1, -⟩⟩ := hmem i hi
      simp only [R, eval_sub, eval_mul, eval_affineMultiplier, h0, h1, h0']
      ring
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_mul_le).trans (by have := natDegree_sub_le P₀ P₁; omega)
      · exact (natDegree_mul_le).trans (by
          have := natDegree_sub_le (affineMultiplier α₀ β₀) (affineMultiplier α₁ β₁); omega)
  · -- Distinct second components.
    set R := H₀ * L₁ - H₁ * L₀
    have hR : R ≠ 0 := by
      intro hR
      refine hG ?_
      have hR' := congrArg (algebraMap F[X] (RatFunc F)) hR
      simp only [R, map_sub, map_mul, map_zero] at hR'
      rw [div_eq_div_iff hL₀' hL₁']
      linear_combination hR'
    refine (card_le_natDegree_of_injOn_of_eval_eq_zero hR hinj fun i hi ↦ ?_).trans ?_
    · obtain ⟨⟨-, h0⟩, ⟨-, h1⟩⟩ := hmem i hi
      simp only [R, eval_sub, eval_mul, h0, h1]
      ring
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_mul_le).trans (by omega)
      · exact (natDegree_mul_le).trans (by omega)

open Classical in
/-- Let `φ : K ↪ E` be an injective map from a finite type, such as a subfield.
Let `n = |ι|` and `q = |K|`.
Assume `n (d + 1) < B²`, and set `ℓ = ⌊n (B - d - 1) / (B² - n (d + 1))⌋`.
Count the challenges `(α, β) ∈ K²` for which `(φ α, φ β)` has a persistent exceptional candidate.
The agreement loss is one.
There are at most `ℓ · max q (n choose 2)` such challenges.
The division and the subtractions are in `ℕ`, so `ℓ` is the floor of the real Johnson factor. -/
theorem card_isAffineExceptional_persistent_map_le_floor {K E : Type*} [Fintype K] [Field E]
    [DecidableEq E] (domain : ι ↪ E) (f g : ι → E) (φ : K ↪ E) {d A B : ℕ}
    (hJ : Fintype.card ι * (d + 1) < B ^ 2) :
    #{c : K × K | ∃ P, IsAffineExceptional domain f g d A 1 (φ c.1) (φ c.2) P ∧
        IsAffinePersistent domain f g d B (φ c.1) (φ c.2) P} ≤
      Fintype.card ι * (B - (d + 1)) / (B ^ 2 - Fintype.card ι * (d + 1)) *
        max (Fintype.card K) ((Fintype.card ι).choose 2) := by
  set C : Finset (K × K) := {c : K × K | ∃ P,
    IsAffineExceptional domain f g d A 1 (φ c.1) (φ c.2) P ∧
      IsAffinePersistent domain f g d B (φ c.1) (φ c.2) P}
  set M := max (Fintype.card K) ((Fintype.card ι).choose 2)
  have hdata : ∀ c : K × K, ∃ P H L : E[X], c ∈ C →
      IsAffineExceptional domain f g d A 1 (φ c.1) (φ c.2) P ∧ L ≠ 0 ∧ L.degree ≤ 1 ∧
        H.degree ≤ d ∧ B ≤ #(affinePersistenceSet domain f g (φ c.1) (φ c.2) P H L) := by
    intro c
    by_cases hc : c ∈ C
    · obtain ⟨P, hex, H, L, hL, hLd, hH, hB⟩ := (mem_filter.mp hc).2
      exact ⟨P, H, L, fun _ ↦ ⟨hex, hL, hLd, hH, hB⟩⟩
    · exact ⟨0, 0, 0, fun h ↦ absurd h hc⟩
  choose P H L hdata using hdata
  set π : K × K → RatFunc E × RatFunc E := fun c ↦
    floorPair (φ c.1) (φ c.2) (P c) (H c) (L c)
  rw [sq] at hJ ⊢
  exact card_le_div_mul_of_fiber_card_le_of_inter_card_le C π
    (fun c ↦ affinePersistenceSet domain f g (φ c.1) (φ c.2) (P c) (H c) (L c)) (M := M) hJ
    (fun c hc ↦ (hdata c hc).2.2.2.2) (fun c hc c' hc' hne ↦
      floorPair_inter_le (hdata c hc).1.1 (hdata c' hc').1.1 (hdata c hc).2.1
        (hdata c' hc').2.1 (hdata c hc).2.2.1 (hdata c' hc').2.2.1 (hdata c hc).2.2.2.1
        (hdata c' hc').2.2.2.1 hne) fun c hc ↦ by
    -- Each rational pair accounts for at most `M` challenges.
    refine (card_le_card fun c' hc' ↦ ?_).trans
      (card_isAffineExceptional_ratFunc_map_le domain f g φ (d := d) (A := A) (π c).1 (π c).2)
    rw [mem_filter] at hc' ⊢
    refine ⟨mem_univ _, P c', ?_, (hdata c' hc'.1).1⟩
    rw [← hc'.2]
    simp only [π, floorPair]
    ring

end ReedSolomon

namespace ReedSolomon

open Polynomial.SymbolicInterpolation
open scoped Finset

/-- The thresholds satisfy `B < A ≤ n`. -/
private theorem floor_threshold_facts {d n : ℕ} {η : ℝ} (hn : 0 < n) (hη : 0 < η)
    (hη1 : η < 1 - √((d : ℝ) / n)) :
    affinePersistenceThreshold d n 1 η < affineThreshold d n η ∧ affineThreshold d n η ≤ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := Real.sqrt_nonneg ((d : ℝ) / n)
  refine ⟨?_, Nat.ceil_le.mpr (by nlinarith)⟩
  have hmono : ⌈(√((d : ℝ) / n) + η / 2) * n⌉₊ ≤ affineThreshold d n η :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right (by linarith) hn'.le)
  have hpos : 0 < affineThreshold d n η := Nat.ceil_pos.mpr (by positivity)
  unfold affinePersistenceThreshold
  omega

variable {F : Type*} [Field F] [DecidableEq F] {ι : Type*} [Fintype ι]

/-- At loss one and threshold `A = ⌈(√ρ + η)n⌉`, few challenges from `K` are exceptional.

Let `E` be a finite field and `φ : K ↪ E` an injective map from a finite type.
Challenges come from any finite subset of `E`. A subfield is the main example.
A challenge `(α, β) ∈ K²` is exceptional if `(φ α, φ β)` has an exceptional candidate over `E`.
A finite set `Ex` contains every exceptional challenge.
Here `n` is the domain size, `q = |K|`, `1 ≤ d < n`, `ρ = d/n`, and `0 < η < 1 - √ρ`.
The interpolation multiplicity is `m`, the `(Y, Z)`-degree budget is `D`, and the `Z`-degree
budget is `M`.
Set `B = ⌈(√ρ + η/2)n⌉ - 1` and assume `n(d + 1) < B²`.
The Johnson factor is the floor `J = ⌊n(B - d - 1)/(B² - n(d + 1))⌋`, computed in `ℕ`.
Set `N = D² + 4d²M²D³(n/(A - B))²`.
The bound is `#Ex ≤ J max q (n choose 2) + N`.

The sufficient interpolation condition is
`n ∑_{s < m} (m - s)(D + 1 - s) < ∑_{j ≤ M} (mA - D - dj)(D + 1 - j)`,
with subtractions in `ℕ`.
The left sum counts constraints for every `s < m`.
`AffineParams.surplus` supplies this condition from `AffineParams d n 1 η` for the budgets
`affineMultiplicity η`, `affineYZBudget d n η`, and `affineRootBudget d n 1 η`. -/
theorem exists_affineExceptional_finset_card_map_le_of_interpolation_floor {K E : Type*}
    [Fintype K] [Field E] [Finite E] [DecidableEq E] (domain : ι ↪ E) (f g : ι → E)
    (φ : K ↪ E) {d m D M : ℕ} {η : ℝ} (hd : 1 ≤ d) (hdn : d < Fintype.card ι) (hη : 0 < η)
    (hη1 : η < 1 - √((d : ℝ) / Fintype.card ι))
    (hsurplus : Fintype.card ι * (constraintSupport m (D + 1)).card <
      (monomialSupport d (m * affineThreshold d (Fintype.card ι) η - D) (M + 1) (D + 1)).card)
    (hJ : Fintype.card ι * (d + 1) < affinePersistenceThreshold d (Fintype.card ι) 1 η ^ 2) :
    ∃ Ex : Finset (K × K), (#Ex : ℝ) ≤
        ((Fintype.card ι * (affinePersistenceThreshold d (Fintype.card ι) 1 η - (d + 1)) /
            (affinePersistenceThreshold d (Fintype.card ι) 1 η ^ 2 - Fintype.card ι * (d + 1)) *
          max (Fintype.card K) ((Fintype.card ι).choose 2) : ℕ) : ℝ) +
        (D ^ 2 + 4 * d ^ 2 * M ^ 2 * D ^ 3 * ((Fintype.card ι : ℝ) /
          (affineThreshold d (Fintype.card ι) η -
            affinePersistenceThreshold d (Fintype.card ι) 1 η : ℕ)) ^ 2) ∧
      ∀ c ∉ Ex, ∀ P, ¬ IsAffineExceptional domain f g d (affineThreshold d (Fintype.card ι) η) 1
        (φ c.1) (φ c.2) P := by
  classical
  set n := Fintype.card ι
  set A := affineThreshold d n η
  set B := affinePersistenceThreshold d n 1 η
  obtain ⟨hBA, hAn⟩ := floor_threshold_facts (Nat.zero_lt_of_lt hdn) hη hη1
  have hdB : d + 1 < B := by
    by_contra h
    have h1 : B ^ 2 ≤ (d + 1) ^ 2 := Nat.pow_le_pow_left (not_lt.mp h) 2
    have h2 : (d + 1) ^ 2 ≤ n * (d + 1) := by rw [sq]; exact Nat.mul_le_mul_right _ hdn
    omega
  obtain ⟨Q, hQ, -⟩ := exists_isAffineInterpolant domain f g hsurplus
  -- The nonpersistent challenges are counted in `E²`. Their preimage in `K²` is no larger.
  obtain ⟨Ex₀, hcard, hgood⟩ := exists_finset_card_le_forall_isAffinePersistent_of_interpolant
    domain f g hQ hd (by omega) hBA hAn
  set Ex₁ : Finset (K × K) := {c | (φ c.1, φ c.2) ∈ Ex₀}
  have h₁ : (#Ex₁ : ℝ) ≤ #Ex₀ := by
    refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun c ↦ (φ c.1, φ c.2))
      (fun c hc ↦ (Finset.mem_filter.mp hc).2) fun c _ c' _ h ↦ ?_)
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (φ.injective h.1) (φ.injective h.2)
  -- The persistent challenges are counted directly in `K²`.
  set Pset : Finset (K × K) := {c | ∃ P, IsAffineExceptional domain f g d A 1 (φ c.1) (φ c.2) P ∧
    IsAffinePersistent domain f g d B (φ c.1) (φ c.2) P}
  have hpers : (#Pset : ℝ) ≤ ((n * (B - (d + 1)) / (B ^ 2 - n * (d + 1)) *
      max (Fintype.card K) (n.choose 2) : ℕ) : ℝ) := by
    exact_mod_cast card_isAffineExceptional_persistent_map_le_floor domain f g φ (A := A) hJ
  refine ⟨Pset ∪ Ex₁, ?_, fun c hc P hP ↦ ?_⟩
  · calc (#(Pset ∪ Ex₁) : ℝ) ≤ #Pset + #Ex₁ := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ _ := by linarith
  · have hc₁ : (φ c.1, φ c.2) ∉ Ex₀ := fun h ↦
      hc (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    exact hc (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, P, hP, hgood _ hc₁ P hP⟩))

/-- At loss one and threshold `A = ⌈(√ρ + η)n⌉`, a finite set contains every exceptional challenge.

Here `n` is the domain size, `q` is the field size, `1 ≤ d < n`, `ρ = d/n`, and
`0 < η < 1 - √ρ`.
The interpolation multiplicity is `m`, the `(Y, Z)`-degree budget is `D`, and the `Z`-degree
budget is `M`.
Set `B = ⌈(√ρ + η/2)n⌉ - 1` and assume `n(d + 1) < B²`.
The Johnson factor is the floor `J = ⌊n(B - d - 1)/(B² - n(d + 1))⌋`, computed in `ℕ`.
The bound is `#Ex ≤ J max q (n choose 2) + N`, where
`N = D² + 4d²M²D³(n/(A - B))²`.

The sufficient interpolation condition is
`n ∑_{s < m} (m - s)(D + 1 - s) < ∑_{j ≤ M} (mA - D - dj)(D + 1 - j)`,
with subtractions in `ℕ`.
The left sum counts constraints for every `s < m`.
`AffineParams.surplus` supplies this condition from `AffineParams d n 1 η` for the budgets
`affineMultiplicity η`, `affineYZBudget d n η`, and `affineRootBudget d n 1 η`. -/
theorem exists_affineExceptional_finset_card_le_of_interpolation_floor [Fintype F] (domain : ι ↪ F)
    (f g : ι → F) {d m D M : ℕ} {η : ℝ} (hd : 1 ≤ d) (hdn : d < Fintype.card ι) (hη : 0 < η)
    (hη1 : η < 1 - √((d : ℝ) / Fintype.card ι))
    (hsurplus : Fintype.card ι * (constraintSupport m (D + 1)).card <
      (monomialSupport d (m * affineThreshold d (Fintype.card ι) η - D) (M + 1) (D + 1)).card)
    (hJ : Fintype.card ι * (d + 1) < affinePersistenceThreshold d (Fintype.card ι) 1 η ^ 2) :
    ∃ Ex : Finset (F × F), (#Ex : ℝ) ≤
        ((Fintype.card ι * (affinePersistenceThreshold d (Fintype.card ι) 1 η - (d + 1)) /
            (affinePersistenceThreshold d (Fintype.card ι) 1 η ^ 2 - Fintype.card ι * (d + 1)) *
          max (Fintype.card F) ((Fintype.card ι).choose 2) : ℕ) : ℝ) +
        (D ^ 2 + 4 * d ^ 2 * M ^ 2 * D ^ 3 * ((Fintype.card ι : ℝ) /
          (affineThreshold d (Fintype.card ι) η -
            affinePersistenceThreshold d (Fintype.card ι) 1 η : ℕ)) ^ 2) ∧
      ∀ c ∉ Ex, ∀ P, ¬ IsAffineExceptional domain f g d (affineThreshold d (Fintype.card ι) η) 1
        c.1 c.2 P :=
  exists_affineExceptional_finset_card_map_le_of_interpolation_floor domain f g (.refl F) hd hdn hη
    hη1 hsurplus hJ

/-- The affine error at loss one and threshold `A = ⌈(√ρ + η)n⌉` is at most
`ENNReal.ofReal ((J max q (n choose 2) + N)/q²)`.

Here `n` is the domain size, `q` is the field size, `1 ≤ d < n`, `ρ = d/n`, and
`0 < η < 1 - √ρ`.
The interpolation multiplicity is `m`, the `(Y, Z)`-degree budget is `D`, and the `Z`-degree
budget is `M`.
Set `B = ⌈(√ρ + η/2)n⌉ - 1` and assume `n(d + 1) < B²`.
The Johnson factor is the floor `J = ⌊n(B - d - 1)/(B² - n(d + 1))⌋`, computed in `ℕ`, and
`N = D² + 4d²M²D³(n/(A - B))²`.

The sufficient interpolation condition is
`n ∑_{s < m} (m - s)(D + 1 - s) < ∑_{j ≤ M} (mA - D - dj)(D + 1 - j)`,
with subtractions in `ℕ`.
The left sum counts constraints for every `s < m`.
`AffineParams.surplus` proves the condition for the chosen parameters at `e = 1`. -/
theorem affineMcaError_le_of_interpolation_floor [Fintype F] (domain : ι ↪ F) {d m D M : ℕ} {η : ℝ}
    (hd : 1 ≤ d) (hdn : d < Fintype.card ι) (hη : 0 < η)
    (hη1 : η < 1 - √((d : ℝ) / Fintype.card ι))
    (hsurplus : Fintype.card ι * (constraintSupport m (D + 1)).card <
      (monomialSupport d (m * affineThreshold d (Fintype.card ι) η - D) (M + 1) (D + 1)).card)
    (hJ : Fintype.card ι * (d + 1) < affinePersistenceThreshold d (Fintype.card ι) 1 η ^ 2) :
    affineMcaError domain d (affineThreshold d (Fintype.card ι) η) 1 ≤
      ENNReal.ofReal
        (((Fintype.card ι * (affinePersistenceThreshold d (Fintype.card ι) 1 η - (d + 1)) /
            (affinePersistenceThreshold d (Fintype.card ι) 1 η ^ 2 - Fintype.card ι * (d + 1)) *
          max (Fintype.card F) ((Fintype.card ι).choose 2) : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ 2 +
        (D ^ 2 + 4 * d ^ 2 * M ^ 2 * D ^ 3 * ((Fintype.card ι : ℝ) /
          (affineThreshold d (Fintype.card ι) η -
            affinePersistenceThreshold d (Fintype.card ι) 1 η : ℕ)) ^ 2) /
          (Fintype.card F : ℝ) ^ 2) := by
  rw [← add_div]
  exact affineMcaError_le_of_forall_exists domain fun f g ↦
    exists_affineExceptional_finset_card_le_of_interpolation_floor domain f g hd hdn hη hη1
      hsurplus hJ

end ReedSolomon
