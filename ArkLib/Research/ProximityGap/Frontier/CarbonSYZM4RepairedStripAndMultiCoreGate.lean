/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Data.CodingTheory.ProximityGap.MCABadCount
import ArkLib.Extensions.Data.CodingTheory.ReedSolomon
import ArkLib.Research.ProximityGap.Frontier.FirstPrimeSepticCores
import ArkLib.Research.ProximityGap.Frontier._F1RegionSyzygyInterface
import ArkLib.Research.ProximityGap.Frontier._SYZ21ShorteningAndCoverage
import ArkLib.Research.ProximityGap.Frontier._SYZ43AutoInstantiation

/-!
# Repaired Proper-Union Strip Interface, Multi-Core / Peeled G87 Gates, and `q`-Fiber Dual Barrier

This module records Milestone 4 of the SYZ rate-`1/2` proximity strip and `P₁` 4-head threshold
investigation:

1. **Non-Vacuous Proper-Union `RepairedRealizabilityHypothesis` (`Ucard ∈ [k, n - 1]`) and
   Concrete Stack-Anchored Proper-Union Theorem (`repairedRealizabilityHypothesis_of_dim_eq`,
   `stack_proper_union_of_hrank`, `bad_card_le_pred_of_coord_pinning`).**
   Whereas `SYZ40–SYZ42` quantify `RealizabilityCore` over `Ucard ∈ [k, n]` and become `False` at
   `Ucard = n`, restricting `RealizabilityCore` to the proper interval `Ucard ∈ [k, n - 1]` is
   **unconditionally inhabited** whenever `k < n` and `finrank K V = 2 * (n - k)`. For an actual
   non-codeword stack `(u₀, u₁)` on `C ≤ F^ι` (`|ι| = n`, `finrank F C = k ≤ n`), any support union
   `U` realizing `hrank` (`finrank F (span (range φ)) = 2 * (|U| - k)`) constructs an explicit
   `RealizabilityCore` and proves `|U| ≤ n - 1` (`U ≠ univ`) without assuming `|U| < n` beforehand.
2. **General `(D + 1)`-Core Tree Cocycle Gate (`D ≥ 0`, incl. `≥ 4` Cores) and Universal
   Non-Pair-Degenerate G87 Peeled `mcaEvent` Cap (`finrank_multiCoreGlued_quotient_le`,
   `multiCore_multiScalar_requires_slack_two`, `nonPairDegenerate_peeled_mcaEvent_cap`).**
   - For any `D + 1` cores `cores : Fin (D + 1) → Finset F` (`|cores i| ≥ k`) on `Ω ⊆ F` and any
     tree parent map `par : Fin D → Fin (D + 1)` (`(par j).val ≤ j.val`), locally degree-`< k`
     glued words modulo `RS[Ω, k]` have `F`-dimension at most
     `∑ j : Fin D, (k - |cores j.succ ∩ cores (par j)|) + |Ω \ ⋃ i, cores i|`.
     Hence `mcaBadCount ≥ 2` on a `(D + 1)`-core pair-degenerate stack requires total tree-overlap
     deficit plus uncovered off-core sites `≥ 2` (explaining why `FirstPrimeSepticCores` requires
     its `22,369,621` uncovered `special` sites).
   - Without *any* pair-degeneracy or core-count assumption, any `r ≥ 1` distinct `mcaEvent` bad
     scalars on `RS[α, k]` whose witness supports `(S_0, ..., S_{r-1})` form a multiplicity-3
     peeled family satisfy `(∑ i, (|S_i| - k)) + 1 ≤ 2 * (n - k)`. This caps peeled `mcaEvent`
     families at `r ≤ 4` on `(n = 20, k = 10, t_w = 14)` and `r ≤ 5` at the `n = 2^30` strip
     predecessor (`t_w = 715,827,884`).
3. **Universal `q`-Fiber (`N = 2 r s`, `k = r s`) 4-Head Dual-Price Theorem and `313,174,699`
   Optimality / Overdetermination Barrier (`qFiber_dual_price_bound`,
   `septic_sixteen_fiber_sharp`, `qFiber_beat_septic_barrier`).**
   Evaluating the sitewise dual potential `Θ(x) = 3 * core(x) + 2 * label(x) - 4 * root(x)` across
   any `2 * r`-fiber 4-head quotient `CoreAllocation` proves
   `3 * ∑ h, |core h| + 2 * count ≤ 4 * R + s * (16 * r + 4 * C_4 + 3 * T)`, with
   `6 * C_4 + 3 * T ≤ 6 * d` for pairwise-distinct degree-`≤ d` quotient polynomials and
   `4 * C_4 + 3 * T ≤ 6 * d - 2` whenever `Odd d`. Consequently:
   - `FirstPrimeSepticCores` (`q = 16, d = 7, 4 C_4 + 3 T ≤ 36`) is integer-exact optimal at core
     sum `3,042,268,498`, `min_h |core h| ≤ 760,567,124`, and `δ ≥ 313,174,699 / 2^30`.
   - Over *every* finite field `F`, no `q ∈ {2, 4, 8}` (`r ∈ {1, 2, 4}`) 4-head quotient family can
     lower the error count below `313,174,699` at any degree `d ≤ r - 1`.
   - At `q = 32` (`r = 16, s = 2^25`), beating `313,174,699` forces `9 ≤ d` and forces the
     homogeneous linear coincidence count `3 * C_4 + 2 * T` on `(F[Y]_{≤ d})^3` (modulo `f_0 = 0`,
     dimension `3 * (d + 1)`) to satisfy `3 * C_4 + 2 * T ≥ 3 * (d + 1) + 4` (`≥ +4` equations
     above ambient dimension across all `0 ≤ d ≤ 15`, growing with `r`).

**Scope (merge review, 2026-11-28).** Section 1 concerns the hypothesis interface of the SYZ strip
route, which the campaign record treats as closed (the literal F1 hypothesis is refuted in
`_SW1_F1_UniformSylvesterRefuted`, the master hypotheses are vacuous by
`_SW1_F3_MasterHypothesisVacuous`, and for the bridge family of an MCA witness configuration inside
`U` the `hrank` condition is false by `_SW1_F3_UnionRankExact.hrank_false_of_mcaEvent_witness`).
`repairedRealizabilityHypothesis_of_dim_eq` inhabits the repaired interface by a coordinate
construction and says nothing about MCA. Section 2 contains statements about
`mcaBadCount` and `mcaEvent` on Reed–Solomon codes under explicit structural hypotheses (pair
degeneracy over a core tree; a peeled support family). Section 3 bounds the specific four-head
quotient construction family `CoreAllocation`; `septic_sixteen_fiber_sharp` takes the coincidence
bound `4 * C_4 + 3 * T ≤ 36` as a hypothesis (checked by the Python probe, not in Lean), and
`qFiber_beat_septic_barrier` (including the `q = 32` count, its third conjunct) and
`strip_and_middleSlot_peeled_caps` are natural-number arithmetic. No benchmark MCA or list interval
changes.
-/

set_option autoImplicit false
set_option linter.style.longFile 1600

namespace ArkLib.ProximityGap.Frontier.CarbonSYZM4

open Finset Polynomial Module Submodule
open scoped NNReal
open ArkLib.ProximityGap.Frontier.G87McaEventSyndromeBridge
open ArkLib.ProximityGap.SYZ42
open ArkLib.ProximityGap.SYZ43

/-! ## 1. Non-vacuous proper-union `RepairedRealizabilityHypothesis` and stack union bound -/

section RepairedStripMaster

/-- **Repaired proper-union realizability hypothesis (`Ucard ∈ [k, n - 1]`).**
Removes the impossible `Ucard = n` endpoint that made `SYZ40–SYZ42`'s master hypotheses `False`. -/
def RepairedRealizabilityHypothesis (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (n k : ℕ) : Prop :=
  ∀ Ucard, k ≤ Ucard → Ucard ≤ n - 1 →
    Nonempty (RealizabilityCore (K := K) (V := V) n k Ucard)

/-- **Unconditional non-vacuity of `RepairedRealizabilityHypothesis`.**
Whenever `k < n` and `finrank K V = 2 * (n - k)`, `RepairedRealizabilityHypothesis K V n k` holds:
every proper union size `Ucard ∈ [k, n - 1]` admits an explicit `RealizabilityCore` whose
`2 * (Ucard - k)` dual basis coordinates annihilate the last basis vector of `V`. -/
theorem repairedRealizabilityHypothesis_of_dim_eq {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {n k : ℕ} (hk : k < n)
    (hdim : Module.finrank K V = 2 * (n - k)) :
    RepairedRealizabilityHypothesis K V n k := by
  intro Ucard hkU hUn1
  set m : ℕ := 2 * (Ucard - k)
  have hm_lt : m + 2 ≤ Module.finrank K V := by omega
  let b := Module.finBasis K V
  let idxLast : Fin (Module.finrank K V) := ⟨Module.finrank K V - 1, by omega⟩
  let syn : V := b idxLast
  have hsyn_coord : (b.coord idxLast) syn = 1 := by
    simp only [syn, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]
  have hsyn_ne : syn ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hsyn_coord
    exact zero_ne_one hsyn_coord
  let φ : Fin m → Module.Dual K V := fun j => b.coord ⟨j.val, by omega⟩
  have hann : ∀ f ∈ Set.range φ, f syn = 0 := by
    rintro _ ⟨j, rfl⟩
    simp only [φ, syn, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    split_ifs with heq
    · exfalso
      have hval : idxLast.val = j.val := congrArg Fin.val heq
      have hj_lt : j.val < m := j.2
      have hlast : idxLast.val = Module.finrank K V - 1 := rfl
      omega
    · rfl
  have hφ_li : LinearIndependent K φ := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have hj := congrArg (fun f : Module.Dual K V => f (b ⟨j.val, by omega⟩)) ha
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, φ,
      Basis.coord_apply, Basis.repr_self, smul_eq_mul] at hj
    rw [Finset.sum_eq_single j] at hj
    · simp only [Finsupp.single_eq_same, mul_one] at hj
      exact hj
    · intro j' _ hj'j
      rw [Finsupp.single_apply]
      split_ifs with heq
      · exfalso
        apply hj'j
        exact Fin.ext (congrArg Fin.val heq).symm
      · rw [mul_zero]
    · intro hju
      exact False.elim (hju (Finset.mem_univ j))
  have hW_dim : Module.finrank K (Submodule.span K (Set.range φ)) = 2 * (Ucard - k) := by
    rw [finrank_span_eq_card hφ_li, Fintype.card_fin]
  exact ⟨{
    synFunctionals := Set.range φ
    syndrome := syn
    syndrome_ne := hsyn_ne
    annihilated := hann
    ceiling := Submodule.span K (Set.range φ)
    generates := rfl
    ceiling_dim := hW_dim
    dim_syndromePair := hdim
  }⟩

/-- **Concrete Stack-Anchored Proper-Union Theorem (`|U| ≤ n - 1` from `hrank`).**
For any non-codeword stack `(u₀, u₁)` on `C ≤ F^ι` (`|ι| = n`, `finrank F C = k ≤ n`) and any
support union `U : Finset ι` whose `syndromePair`-annihilating functionals satisfy `hrank`
(`finrank F (span (range φ)) = 2 * (|U| - k)`), an explicit `RealizabilityCore` is constructed and
`U.card ≤ n - 1` (hence `U ≠ Finset.univ` when `1 ≤ n`) is derived *without* assuming `|U| < n`. -/
theorem stack_proper_union_of_hrank {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule F (ι → F)) {n k : ℕ} (hn : Fintype.card ι = n) (hkC : Module.finrank F C = k)
    (hkn : k ≤ n) {u₀ u₁ : ι → F} (hstack : u₀ ∉ C ∨ u₁ ∉ C)
    (U : Finset ι) {D : Type*} (φ : D → Module.Dual F (SyndromePair C))
    (hann : ∀ p, φ p (syndromePair C u₀ u₁) = 0)
    (hrank : Module.finrank F (Submodule.span F (Set.range φ)) = 2 * (U.card - k)) :
    Nonempty (RealizabilityCore (K := F) (V := SyndromePair C) n k U.card) ∧
      U.card ≤ n - 1 ∧ (1 ≤ n → U ≠ Finset.univ) := by
  let core := realizabilityCore_of_overBudget_stack C hn hkC hstack φ hann hrank
  have hcap := ArkLib.ProximityGap.Frontier.SYZ20JointRankSuperadditive.union_card_lt_length
    core.toSuperadditiveUnion
  have hle : U.card ≤ n - 1 := by omega
  refine ⟨⟨core⟩, hle, fun hn1 hU => ?_⟩
  rw [hU, Finset.card_univ, hn] at hle
  omega

/-- **Coordinate-Pinned Bad-Scalar Budget (`|B| ≤ n - |U_core| ≤ n - 1`).**
Whenever a bad-scalar set `B : Finset F` is coordinate-pinned outside a nonempty core `U_core`
(`∀ γ ∈ B, ∃ x ∉ U_core, d₁ x ≠ 0 ∧ d₀ x + γ * d₁ x = 0`), at most one scalar in `B` is solved at
each coordinate outside `U_core`, forcing `B.card ≤ n - U_core.card ≤ n - 1`. -/
theorem bad_card_le_pred_of_coord_pinning {F : Type*} [Field F] [DecidableEq F]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : Fintype.card ι = n)
    (B : Finset F) (U_core : Finset ι) (hne : U_core.Nonempty) (d₀ d₁ : ι → F)
    (hpin : ∀ γ ∈ B, ∃ x : ι, x ∉ U_core ∧ d₁ x ≠ 0 ∧ d₀ x + γ * d₁ x = 0) :
    B.card ≤ n - U_core.card ∧ B.card ≤ n - 1 := by
  set S_out : Finset ι := (Finset.univ \ U_core).filter (fun x => d₁ x ≠ 0)
  have hsub : B ⊆ S_out.image (fun x => -(d₀ x) * (d₁ x)⁻¹) := by
    intro γ hγ
    obtain ⟨x, hxU, hx1, heq⟩ := hpin γ hγ
    refine Finset.mem_image.mpr ⟨x, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩, hx1⟩
    · apply mul_right_cancel₀ hx1
      rw [inv_mul_cancel_right₀ hx1]
      linear_combination -heq
  have hcardB : B.card ≤ n - U_core.card := by
    calc B.card
        ≤ (S_out.image (fun x => -(d₀ x) * (d₁ x)⁻¹)).card := Finset.card_le_card hsub
      _ ≤ S_out.card := Finset.card_image_le
      _ ≤ (Finset.univ \ U_core).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = n - U_core.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ U_core), Finset.card_univ, hn]
  have hpos : 1 ≤ U_core.card := Finset.card_pos.mpr hne
  exact ⟨hcardB, by omega⟩

end RepairedStripMaster

/-! ## 2. General `(D + 1)`-core tree cocycle gate & non-pair-degenerate G87 peeled cap -/

section MultiCoreAndPeeledGate

/-- Canonical coordinate embedding of `Ω : Finset F` into `F`. -/
def domΩ {F : Type} (Ω : Finset F) : (↥Ω) ↪ F := Function.Embedding.subtype (· ∈ Ω)

/-- Subfinset of `↥Ω` cut out by `S : Finset F`. -/
def coreSubfinset {F : Type} [DecidableEq F] (Ω S : Finset F) : Finset (↥Ω) :=
  Ω.attach.filter (fun x => (x : F) ∈ S)

@[simp]
theorem mem_coreSubfinset {F : Type} [DecidableEq F] {Ω S : Finset F} {x : ↥Ω} :
    x ∈ coreSubfinset Ω S ↔ (x : F) ∈ S := by
  simp only [coreSubfinset, Finset.mem_filter, Finset.mem_attach, true_and]

theorem card_coreSubfinset_of_subset {F : Type} [DecidableEq F] {Ω S : Finset F} (hS : S ⊆ Ω) :
    (coreSubfinset Ω S).card = S.card := by
  have himg : (coreSubfinset Ω S).image Subtype.val = S := by
    ext a
    simp only [Finset.mem_image, mem_coreSubfinset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro ha
      exact ⟨⟨a, hS ha⟩, ha, rfl⟩
  exact (Finset.card_image_of_injective _ Subtype.val_injective).symm.trans
    (congrArg Finset.card himg)

private theorem vanishing_dvd_of_eval_zero {F : Type} [Field F] [DecidableEq F]
    (S : Finset F) {p : F[X]} (hp : ∀ s ∈ S, p.eval s = 0) :
    ArkLib.ProximityGap.F1RegionSyzygy.vanishing S ∣ p := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [ArkLib.ProximityGap.F1RegionSyzygy.vanishing, Finset.prod_empty]
    exact one_dvd p
  | @insert a s ha ih =>
    have hroot : Polynomial.X - Polynomial.C a ∣ p :=
      Polynomial.dvd_iff_isRoot.mpr (hp a (Finset.mem_insert_self a s))
    have hrest : ArkLib.ProximityGap.F1RegionSyzygy.vanishing s ∣ p :=
      ih (fun x hx => hp x (Finset.mem_insert_of_mem hx))
    have hcop : IsCoprime (Polynomial.X - Polynomial.C a)
        (ArkLib.ProximityGap.F1RegionSyzygy.vanishing s) := by
      have hsing : ArkLib.ProximityGap.F1RegionSyzygy.vanishing ({a} : Finset F) =
          Polynomial.X - Polynomial.C a := by
        simp only [ArkLib.ProximityGap.F1RegionSyzygy.vanishing, Finset.prod_singleton]
      rw [← hsing]
      exact ArkLib.ProximityGap.F1RegionSyzygy.vanishing_isCoprime
        (Finset.disjoint_singleton_left.mpr ha)
    unfold ArkLib.ProximityGap.F1RegionSyzygy.vanishing at hrest ⊢
    rw [Finset.prod_insert ha]
    exact hcop.mul_dvd hroot hrest

private theorem degreeLT_eq_of_agree {F : Type} [Field F] {S : Finset F} {k : ℕ}
    (hcard : k ≤ S.card) {p₁ p₂ : Polynomial.degreeLT F k}
    (hagree : ∀ s ∈ S, (p₁ : F[X]).eval s = (p₂ : F[X]).eval s) :
    p₁ = p₂ := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero
    (f := (p₁ : F[X]) - (p₂ : F[X])) (s := S) ?_ ?_
  · have hmem : (p₁ - p₂ : Polynomial.degreeLT F k).1 ∈ Polynomial.degreeLT F k := (p₁ - p₂).2
    rw [Polynomial.mem_degreeLT] at hmem
    exact lt_of_lt_of_le hmem (by exact_mod_cast hcard)
  · intro s hs
    rw [Polynomial.eval_sub, hagree s hs, sub_self]

private noncomputable def exactQuot {F : Type} [Field F] (M : F[X]) {q : F[X]} (hdvd : M ∣ q) :
    F[X] :=
  Classical.choose hdvd

private theorem exactQuot_spec {F : Type} [Field F] (M : F[X]) {q : F[X]} (hdvd : M ∣ q) :
    M * exactQuot M hdvd = q :=
  (Classical.choose_spec hdvd).symm

private theorem mul_smul_poly {F : Type} [Field F] (r : F) (M u : F[X]) :
    M * (r • u) = r • (M * u) := by
  rw [← algebraMap_smul F[X] r u, ← algebraMap_smul F[X] r (M * u), smul_eq_mul, smul_eq_mul]
  ring

/-- Submodule of words `w : ↥Ω → F` agreeing on each of `D + 1` cores `cores i` with a degree-`< k`
polynomial. -/
def MultiCoreGluedSubmodule {F : Type} [Field F] [DecidableEq F] (Ω : Finset F) {D : ℕ}
    (cores : Fin (D + 1) → Finset F) (k : ℕ) : Submodule F (↥Ω → F) where
  carrier :=
    {w | ∀ i : Fin (D + 1), ∃ p : Polynomial.degreeLT F k,
      ∀ x ∈ coreSubfinset Ω (cores i), (p : F[X]).eval (x : F) = w x}
  zero_mem' := fun _ => ⟨0, fun _ _ => by simp⟩
  add_mem' := by
    intro w₁ w₂ hw₁ hw₂ i
    obtain ⟨p₁, hp₁⟩ := hw₁ i
    obtain ⟨p₂, hp₂⟩ := hw₂ i
    refine ⟨p₁ + p₂, fun x hx => ?_⟩
    simp only [Submodule.coe_add, Polynomial.eval_add, Pi.add_apply, hp₁ x hx, hp₂ x hx]
  smul_mem' := by
    intro c w hw i
    obtain ⟨p, hp⟩ := hw i
    refine ⟨c • p, fun x hx => ?_⟩
    simp only [Submodule.coe_smul, Polynomial.eval_smul, Pi.smul_apply, hp x hx]

/-- `(D + 1)`-core pair-degeneracy: on each `cores i`, `(u₀, u₁)` agrees jointly with a codeword
pair of `RS[Ω, k]`. -/
def MultiCorePairDegenerate {F : Type} [Field F] [DecidableEq F] (Ω : Finset F) {D : ℕ}
    (cores : Fin (D + 1) → Finset F) (k : ℕ) (u₀ u₁ : ↥Ω → F) : Prop :=
  ∀ i : Fin (D + 1),
    _root_.ProximityGap.pairJointAgreesOn
      (ReedSolomon.code (domΩ Ω) k : Set (↥Ω → F)) (coreSubfinset Ω (cores i)) u₀ u₁

theorem mem_multiCoreGlued_of_pairDegenerate {F : Type} [Field F] [DecidableEq F]
    {Ω : Finset F} {D : ℕ} {cores : Fin (D + 1) → Finset F} {k : ℕ} {u₀ u₁ : ↥Ω → F}
    (hdeg : MultiCorePairDegenerate Ω cores k u₀ u₁) :
    u₀ ∈ MultiCoreGluedSubmodule Ω cores k ∧ u₁ ∈ MultiCoreGluedSubmodule Ω cores k := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · obtain ⟨v₀, hv₀, _v₁, _hv₁, hagree⟩ := hdeg i
    rw [SetLike.mem_coe, ReedSolomon.code, Submodule.mem_map] at hv₀
    obtain ⟨p₀, hp₀, rfl⟩ := hv₀
    exact ⟨⟨p₀, hp₀⟩, fun x hx => (hagree x hx).1⟩
  · obtain ⟨_v₀, _hv₀, v₁, hv₁, hagree⟩ := hdeg i
    rw [SetLike.mem_coe, ReedSolomon.code, Submodule.mem_map] at hv₁
    obtain ⟨p₁, hp₁, rfl⟩ := hv₁
    exact ⟨⟨p₁, hp₁⟩, fun x hx => (hagree x hx).2⟩

/-- **General `(D + 1)`-Core Tree Cocycle & Partial-Cover Dimension Bound.**
For any `D + 1` cores `cores : Fin (D + 1) → Finset F` (`cores i ⊆ Ω`, `k ≤ |cores i|`) and any
tree parent map `par : Fin D → Fin (D + 1)` (`(par j).val ≤ j.val`), the syndrome quotient image of
`MultiCoreGluedSubmodule Ω cores k` modulo `RS[Ω, k]` has `F`-dimension at most
`(∑ j : Fin D, (k - |cores j.succ ∩ cores (par j)|)) + |Ω \ ⋃ i, cores i|`. -/
theorem finrank_multiCoreGlued_quotient_le {F : Type} [Field F] [DecidableEq F]
    (Ω : Finset F) {D k : ℕ} (cores : Fin (D + 1) → Finset F)
    (hsub : ∀ i, cores i ⊆ Ω) (hcard : ∀ i, k ≤ (cores i).card)
    (par : Fin D → Fin (D + 1)) (hpar : ∀ j : Fin D, (par j).val ≤ j.val) :
    Module.finrank F
        ((MultiCoreGluedSubmodule Ω cores k).map (ReedSolomon.code (domΩ Ω) k).mkQ) ≤
      (∑ j : Fin D, (k - (cores j.succ ∩ cores (par j)).card)) +
        (Ω \ Finset.univ.biUnion cores).card := by
  classical
  set G := MultiCoreGluedSubmodule Ω cores k
  set C := ReedSolomon.code (domΩ Ω) k
  set U := Finset.univ.biUnion cores
  set R_off := coreSubfinset Ω (Ω \ U)
  let p_of (w : G) (i : Fin (D + 1)) : Polynomial.degreeLT F k := Classical.choose (w.2 i)
  have hp_spec : ∀ (w : G) (i : Fin (D + 1)) (s : F) (hs : s ∈ cores i),
      (p_of w i : F[X]).eval s = (w : ↥Ω → F) ⟨s, hsub i hs⟩ :=
    fun w i s hs => Classical.choose_spec (w.2 i) ⟨s, hsub i hs⟩ (mem_coreSubfinset.mpr hs)
  have hp_add : ∀ (w₁ w₂ : G) (i : Fin (D + 1)), p_of (w₁ + w₂) i = p_of w₁ i + p_of w₂ i :=
    fun w₁ w₂ i => degreeLT_eq_of_agree (hcard i) fun s hs => by
      simp only [Submodule.coe_add, Polynomial.eval_add, hp_spec _ i s hs, Pi.add_apply]
  have hp_smul : ∀ (r : F) (w : G) (i : Fin (D + 1)), p_of (r • w) i = r • p_of w i :=
    fun r w i => degreeLT_eq_of_agree (hcard i) fun s hs => by
      simp only [Submodule.coe_smul, Polynomial.eval_smul, hp_spec _ i s hs, Pi.smul_apply]
  let I_edge (j : Fin D) : Finset F := cores j.succ ∩ cores (par j)
  let V_edge (j : Fin D) : F[X] := ArkLib.ProximityGap.F1RegionSyzygy.vanishing (I_edge j)
  have hV0 : ∀ j : Fin D, V_edge j ≠ 0 :=
    fun j => ArkLib.ProximityGap.F1RegionSyzygy.vanishing_ne_zero (I_edge j)
  have hVdeg : ∀ j : Fin D, (V_edge j).natDegree = (I_edge j).card :=
    fun j => ArkLib.ProximityGap.F1RegionSyzygy.vanishing_natDegree (I_edge j)
  have hdvd : ∀ (w : G) (j : Fin D),
      V_edge j ∣ ((p_of w j.succ : F[X]) - (p_of w (par j) : F[X])) := by
    intro w j
    refine vanishing_dvd_of_eval_zero (I_edge j) fun s hs => ?_
    obtain ⟨hs1, hs2⟩ := Finset.mem_inter.mp hs
    rw [Polynomial.eval_sub, hp_spec w j.succ s hs1, hp_spec w (par j) s hs2, sub_self]
  let q_of (w : G) (j : Fin D) : F[X] := exactQuot (V_edge j) (hdvd w j)
  have hq_add : ∀ (w₁ w₂ : G) (j : Fin D), q_of (w₁ + w₂) j = q_of w₁ j + q_of w₂ j := by
    intro w₁ w₂ j
    apply mul_left_cancel₀ (hV0 j)
    change V_edge j * exactQuot (V_edge j) (hdvd (w₁ + w₂) j) =
      V_edge j * (exactQuot (V_edge j) (hdvd w₁ j) + exactQuot (V_edge j) (hdvd w₂ j))
    rw [mul_add, exactQuot_spec, exactQuot_spec, exactQuot_spec, hp_add, hp_add,
      Submodule.coe_add, Submodule.coe_add]
    ring
  have hq_smul : ∀ (r : F) (w : G) (j : Fin D), q_of (r • w) j = r • q_of w j := by
    intro r w j
    apply mul_left_cancel₀ (hV0 j)
    change V_edge j * exactQuot (V_edge j) (hdvd (r • w) j) =
      V_edge j * (r • exactQuot (V_edge j) (hdvd w j))
    rw [mul_smul_poly, exactQuot_spec, exactQuot_spec, hp_smul, hp_smul,
      Submodule.coe_smul, Submodule.coe_smul, smul_sub]
  have hq_deg : ∀ (w : G) (j : Fin D),
      (q_of w j).degree < ((k - (I_edge j).card : ℕ) : WithBot ℕ) := by
    intro w j
    rcases eq_or_ne (q_of w j) 0 with h0 | hq0
    · rw [h0, degree_zero]
      exact WithBot.bot_lt_coe _
    · have hmul := exactQuot_spec (V_edge j) (hdvd w j)
      have hdiff0 : ((p_of w j.succ : F[X]) - (p_of w (par j) : F[X])) ≠ 0 := by
        rw [← hmul]
        exact mul_ne_zero (hV0 j) hq0
      have hmem : ((p_of w j.succ - p_of w (par j) : Polynomial.degreeLT F k) : F[X]) ∈
          Polynomial.degreeLT F k := (p_of w j.succ - p_of w (par j)).2
      rw [Submodule.coe_sub, Polynomial.mem_degreeLT, degree_eq_natDegree hdiff0,
        Nat.cast_lt] at hmem
      have hnd : ((p_of w j.succ : F[X]) - (p_of w (par j) : F[X])).natDegree =
          (I_edge j).card + (q_of w j).natDegree := by
        rw [← hmul, natDegree_mul (hV0 j) hq0, hVdeg j]
      rw [degree_eq_natDegree hq0, Nat.cast_lt]
      omega
  let Idx := (Σ j : Fin D, Fin (k - (I_edge j).card)) ⊕ ↥R_off
  let Φ : G →ₗ[F] (Idx → F) :=
    { toFun := fun w s => match s with
        | Sum.inl ⟨j, m⟩ => (q_of w j).coeff m.val
        | Sum.inr x => (w : ↥Ω → F) x.1 - (p_of w 0 : F[X]).eval (x.1 : F)
      map_add' := fun w₁ w₂ => by
        funext s
        cases s with
        | inl jm =>
          simp only [Pi.add_apply, hq_add, Polynomial.coeff_add]
        | inr x =>
          simp only [Pi.add_apply, Submodule.coe_add, hp_add, Polynomial.eval_add]
          ring
      map_smul' := fun r w => by
        funext s
        cases s with
        | inl jm =>
          simp only [Pi.smul_apply, RingHom.id_apply, hq_smul, Polynomial.coeff_smul]
        | inr x =>
          simp only [Pi.smul_apply, RingHom.id_apply, Submodule.coe_smul, hp_smul,
            Polynomial.eval_smul, smul_eq_mul]
          ring }
  let πG : G →ₗ[F] G.map C.mkQ := (C.mkQ.comp G.subtype).codRestrict (G.map C.mkQ) fun w =>
    Submodule.mem_map_of_mem w.2
  have hπG_surj : Function.Surjective πG := by
    rintro ⟨_, ⟨w, hwG, rfl⟩⟩
    exact ⟨⟨w, hwG⟩, rfl⟩
  have hker_le : LinearMap.ker Φ ≤ LinearMap.ker πG := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    have hq_zero : ∀ j : Fin D, q_of w j = 0 := by
      intro j
      ext m
      rw [Polynomial.coeff_zero]
      by_cases hm : m < k - (I_edge j).card
      · exact congrFun hw (Sum.inl ⟨j, ⟨m, hm⟩⟩)
      · have hdeg0 := hq_deg w j
        rw [Polynomial.degree_lt_iff_coeff_zero] at hdeg0
        exact hdeg0 m (by omega)
    have hp_step : ∀ j : Fin D, p_of w j.succ = p_of w (par j) := by
      intro j
      apply Subtype.ext
      have heq := exactQuot_spec (V_edge j) (hdvd w j)
      change V_edge j * q_of w j = _ at heq
      rw [hq_zero j, mul_zero] at heq
      exact sub_eq_zero.mp heq.symm
    have hp_all : ∀ (n : ℕ) (hn : n < D + 1), p_of w ⟨n, hn⟩ = p_of w 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn
        rcases n with _ | j'
        · rfl
        · let j : Fin D := ⟨j', by omega⟩
          have hsucc : (⟨j' + 1, hn⟩ : Fin (D + 1)) = j.succ := rfl
          have hlt : (par j).val < j' + 1 := Nat.lt_succ_of_le (hpar j)
          rw [hsucc, hp_step j]
          exact ih (par j).val hlt (par j).2
    have hwC : (w : ↥Ω → F) ∈ C := by
      dsimp only [C]
      rw [ReedSolomon.code, Submodule.mem_map]
      refine ⟨(p_of w 0 : F[X]), (p_of w 0).2, ?_⟩
      funext x
      change (p_of w 0 : F[X]).eval (x : F) = (w : ↥Ω → F) x
      by_cases hxU : (x : F) ∈ U
      · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxU
        have hp_i : p_of w i = p_of w 0 := hp_all i.val i.2
        rw [← hp_i]
        exact hp_spec w i (x : F) hxi
      · have hxR : x ∈ R_off :=
          mem_coreSubfinset.mpr (Finset.mem_sdiff.mpr ⟨x.2, hxU⟩)
        have hoff0 : (w : ↥Ω → F) x - (p_of w 0 : F[X]).eval (x : F) = 0 :=
          congrFun hw (Sum.inr ⟨x, hxR⟩)
        exact (sub_eq_zero.mp hoff0).symm
    apply Subtype.ext
    exact (Submodule.Quotient.mk_eq_zero C).mpr hwC
  have : FiniteDimensional F (↥Ω → F) := Module.Finite.pi
  have : FiniteDimensional F G := FiniteDimensional.of_injective G.subtype Subtype.val_injective
  have hrn_π := LinearMap.finrank_range_add_finrank_ker πG
  rw [LinearMap.range_eq_top.mpr hπG_surj, finrank_top] at hrn_π
  have hrn_Φ := LinearMap.finrank_range_add_finrank_ker Φ
  have hker_fr : Module.finrank F (LinearMap.ker Φ) ≤ Module.finrank F (LinearMap.ker πG) :=
    Submodule.finrank_mono hker_le
  have hrange_le : Module.finrank F (LinearMap.range Φ) ≤ Module.finrank F (Idx → F) :=
    Submodule.finrank_le (LinearMap.range Φ)
  have hcod_fr : Module.finrank F (Idx → F) =
      (∑ j : Fin D, (k - (I_edge j).card)) + (Ω \ U).card := by
    rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_sigma, Fintype.card_coe,
      card_coreSubfinset_of_subset Finset.sdiff_subset]
    simp only [Fintype.card_fin]
  have hedge : (∑ j : Fin D, (k - (I_edge j).card)) =
      ∑ j : Fin D, (k - (cores j.succ ∩ cores (par j)).card) := rfl
  omega

private theorem mcaBadCount_le_one_of_quotient_le_one {ι F : Type} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F] (C : Submodule F (ι → F)) (δ : ℝ≥0)
    {u₀ u₁ : ι → F} (M : Submodule F ((ι → F) ⧸ C))
    (hfin : Module.finrank F M ≤ 1) (hu₀ : C.mkQ u₀ ∈ M) (hu₁ : C.mkQ u₁ ∈ M) :
    _root_.ProximityGap.mcaBadCount (F := F) (C : Set (ι → F)) δ u₀ u₁ ≤ 1 := by
  classical
  have hnot_snd : u₁ ∈ C → ∀ γ : F, ¬ _root_.ProximityGap.mcaEvent (C : Set (ι → F)) δ u₀ u₁ γ := by
    intro hu₁C γ ⟨S, _hS, ⟨w, hw, hline⟩, hno⟩
    exact hno ⟨w - γ • u₁, C.sub_mem hw (C.smul_mem γ hu₁C), u₁, hu₁C, fun i hi => by
      simp only [Pi.sub_apply, Pi.smul_apply, hline i hi, add_sub_cancel_right, and_self]⟩
  by_cases hq₁ : C.mkQ u₁ = 0
  · have hu₁C : u₁ ∈ C := (Submodule.Quotient.mk_eq_zero C).mp hq₁
    rw [_root_.ProximityGap.mcaBadCount_eq_zero_of_forall_not_mcaEvent (C : Set (ι → F)) δ u₀ u₁
      (hnot_snd hu₁C)]
    omega
  · set m₁ : M := ⟨C.mkQ u₁, hu₁⟩
    have hm₁_ne : m₁ ≠ 0 := fun h => hq₁ (congrArg Subtype.val h)
    have hspan_fr : Module.finrank F (F ∙ m₁) = 1 := finrank_span_singleton hm₁_ne
    have hM_fr : Module.finrank F M = 1 := by
      have hle := Submodule.finrank_le (F ∙ m₁)
      omega
    have htop : (F ∙ m₁) = ⊤ := Submodule.eq_top_of_finrank_eq (hspan_fr.trans hM_fr.symm)
    have hm₀ : (⟨C.mkQ u₀, hu₀⟩ : M) ∈ (F ∙ m₁) := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨a₀, ha₀⟩ := Submodule.mem_span_singleton.mp hm₀
    set γ₀ : F := -a₀
    have hcombo : u₀ + γ₀ • u₁ ∈ C := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change C.mkQ (u₀ + γ₀ • u₁) = 0
      have ha₀' : a₀ • C.mkQ u₁ = C.mkQ u₀ := congrArg Subtype.val ha₀
      rw [map_add, map_smul, ← ha₀', ← add_smul]
      simp only [γ₀, add_neg_cancel, zero_smul]
    have hsub : Finset.univ.filter (fun γ : F =>
        _root_.ProximityGap.mcaEvent (C : Set (ι → F)) δ u₀ u₁ γ) ⊆ {γ₀} := by
      intro γ hmem
      rw [Finset.mem_singleton]
      by_contra hne
      obtain ⟨S, _hS, ⟨w, hw, hline⟩, hno⟩ := (Finset.mem_filter.mp hmem).2
      have hsub_ne : γ - γ₀ ≠ 0 := sub_ne_zero.mpr hne
      set c₀ : ι → F := u₀ + γ₀ • u₁
      set v₁ : ι → F := (γ - γ₀)⁻¹ • (w - c₀)
      set v₀ : ι → F := c₀ - γ₀ • v₁
      have hv₁C : v₁ ∈ C := C.smul_mem _ (C.sub_mem hw hcombo)
      have hv₀C : v₀ ∈ C := C.sub_mem hcombo (C.smul_mem _ hv₁C)
      apply hno
      refine ⟨v₀, hv₀C, v₁, hv₁C, fun i hi => ?_⟩
      have hdiff : w i - c₀ i = (γ - γ₀) * u₁ i := by
        simp only [c₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hline i hi]
        ring
      have hv₁i : v₁ i = u₁ i := by
        simp only [v₁, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hdiff]
        exact inv_mul_cancel_left₀ hsub_ne (u₁ i)
      refine ⟨?_, hv₁i⟩
      simp only [v₀, c₀, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hv₁i, add_sub_cancel_right]
    calc _root_.ProximityGap.mcaBadCount (F := F) (C : Set (ι → F)) δ u₀ u₁
        = (Finset.univ.filter (fun γ : F =>
            _root_.ProximityGap.mcaEvent (C : Set (ι → F)) δ u₀ u₁ γ)).card := rfl
      _ ≤ ({γ₀} : Finset F).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton γ₀

/-- **Necessary Slack Gate for Multi-Scalar `(D + 1)`-Core Lifts (`D ≥ 0`, incl. `≥ 4` Cores).**
If any `(D + 1)`-core pair-degenerate stack achieves `2 ≤ mcaBadCount`, its tree-overlap deficit
plus uncovered off-core coordinates must be at least `2`. In particular, a full-domain cover with
every tree-edge overlap `≥ k` (`SYZ56` regime) has `mcaBadCount ≤ 1` (in fact `0`). -/
theorem multiCore_multiScalar_requires_slack_two {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (Ω : Finset F) [Nonempty ↥Ω] {D k : ℕ} (cores : Fin (D + 1) → Finset F)
    (hsub : ∀ i, cores i ⊆ Ω) (hcard : ∀ i, k ≤ (cores i).card)
    (par : Fin D → Fin (D + 1)) (hpar : ∀ j : Fin D, (par j).val ≤ j.val)
    (δ : ℝ≥0) {u₀ u₁ : ↥Ω → F} (hdeg : MultiCorePairDegenerate Ω cores k u₀ u₁)
    (hbad : 2 ≤ _root_.ProximityGap.mcaBadCount (F := F)
        (ReedSolomon.code (domΩ Ω) k : Set (↥Ω → F)) δ u₀ u₁) :
    2 ≤ (∑ j : Fin D, (k - (cores j.succ ∩ cores (par j)).card)) +
      (Ω \ Finset.univ.biUnion cores).card := by
  by_contra hlt
  set C := ReedSolomon.code (domΩ Ω) k
  set M := (MultiCoreGluedSubmodule Ω cores k).map C.mkQ
  have hfr : Module.finrank F M ≤ 1 :=
    (finrank_multiCoreGlued_quotient_le Ω cores hsub hcard par hpar).trans (by omega)
  obtain ⟨hu₀G, hu₁G⟩ := mem_multiCoreGlued_of_pairDegenerate hdeg
  have hle1 := mcaBadCount_le_one_of_quotient_le_one C δ M hfr
    (Submodule.mem_map_of_mem hu₀G) (Submodule.mem_map_of_mem hu₁G)
  omega

/-- Multiplicity-`≥ 3` coordinate locus of a support family `S : Fin r → Finset ι`. -/
def multThreeLocus {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (S : Fin r → Finset ι) :
    Finset ι :=
  Finset.univ.filter (fun x : ι => 3 ≤ (Finset.univ.filter (fun i : Fin r => x ∈ S i)).card)

/-- Recursive multiplicity-3 leaf-peeling predicate on `S : Fin r → Finset ι`. -/
def PeeledSupportFamily {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    ∀ {r : ℕ}, (Fin r → Finset ι) → Prop
  | 0, _ => True
  | r + 1, S =>
    (S (Fin.last r) ∩ multThreeLocus S).card ≤ k ∧
      PeeledSupportFamily k (fun i : Fin r => S i.castSucc)

theorem peeledSupportFamily_of_multThree_le {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} :
    ∀ {r : ℕ} (S : Fin r → Finset ι), (multThreeLocus S).card ≤ k → PeeledSupportFamily k S
  | 0, _, _ => trivial
  | r + 1, S, hcard => by
    refine ⟨(Finset.card_le_card Finset.inter_subset_right).trans hcard, ?_⟩
    refine peeledSupportFamily_of_multThree_le (fun i : Fin r => S i.castSucc) ?_
    refine (Finset.card_le_card fun x hx => ?_).trans hcard
    rw [multThreeLocus, Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ x, hx.2.trans ?_⟩
    calc (Finset.univ.filter (fun i : Fin r => x ∈ S i.castSucc)).card
        = ((Finset.univ.filter (fun i : Fin r => x ∈ S i.castSucc)).map
            ⟨Fin.castSucc, Fin.castSucc_injective r⟩).card := (Finset.card_map _).symm
      _ ≤ (Finset.univ.filter (fun j : Fin (r + 1) => x ∈ S j)).card :=
          Finset.card_le_card fun j hj => by
            rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩

private theorem twisted_syzygy_leaf_zero {F : Type*} [Field F] [DecidableEq F]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι ↪ F) (k : ℕ) :
    ∀ {r : ℕ} {S : Fin r → Finset ι} (_hpeel : PeeledSupportFamily k S)
      {γ : Fin r → F} (_hγ : Function.Injective γ)
      {L : Fin r → Module.Dual F (ι → F)}
      (_hanch : ∀ i, ∀ x : ι, x ∉ S i → L i (Pi.single x 1) = 0)
      (_hannC : ∀ i, ∀ c ∈ ReedSolomon.code α k, L i c = 0)
      (_hsum0 : ∑ i : Fin r, L i = 0) (_hsum1 : ∑ i : Fin r, γ i • L i = 0)
      (i : Fin r), L i = 0
  | 0, _, _, _, _, _, _, _, _, _, i => Fin.elim0 i
  | r + 1, S, ⟨hlast, hrest⟩, γ, hγ, L, hanch, hannC, hsum0, hsum1, i => by
    have hlast0 : L (Fin.last r) = 0 := by
      set a := Fin.last r
      set Ka := S a ∩ multThreeLocus S
      have hsupp : ∀ x : ι, x ∉ Ka → L a (Pi.single x 1) = 0 := by
        intro x hxKa
        by_cases hxa : x ∈ S a
        · have hxm3 : x ∉ multThreeLocus S := fun hm => hxKa (Finset.mem_inter.mpr ⟨hxa, hm⟩)
          set fib := Finset.univ.filter (fun j : Fin (r + 1) => x ∈ S j)
          have hlt3 : fib.card < 3 := by
            by_contra hge
            exact hxm3 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, Nat.le_of_not_lt hge⟩)
          have ha_fib : a ∈ fib := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hxa⟩
          by_cases hemp : fib.erase a = ∅
          · have h0 := congrArg (fun f : Module.Dual F (ι → F) => f (Pi.single x 1)) hsum0
            rw [LinearMap.zero_apply, LinearMap.sum_apply, Finset.sum_eq_single a] at h0
            · exact h0
            · intro j _ hja
              exact hanch j x fun hxj => by
                have hm : j ∈ fib.erase a :=
                  Finset.mem_erase.mpr ⟨hja, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩⟩
                rw [hemp] at hm
                simp at hm
            · intro hau
              exact False.elim (hau (Finset.mem_univ a))
          · obtain ⟨b, hb_er⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
            have hba : b ≠ a := (Finset.mem_erase.mp hb_er).1
            have her_le : (fib.erase a).card ≤ 1 := by
              have hc := Finset.card_erase_of_mem ha_fib
              omega
            have hother : ∀ j : Fin (r + 1), j ≠ a → j ≠ b → L j (Pi.single x 1) = 0 := by
              intro j hja hjb
              exact hanch j x fun hxj => by
                have hj_er : j ∈ fib.erase a :=
                  Finset.mem_erase.mpr ⟨hja, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩⟩
                have hsub2 : ({b, j} : Finset (Fin (r + 1))) ⊆ fib.erase a := by
                  intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hzj
                  · exact hb_er
                  · rw [Finset.mem_singleton.mp hzj]; exact hj_er
                have hc2 := Finset.card_le_card hsub2
                rw [Finset.card_pair hjb.symm] at hc2
                omega
            have helim : (∑ j : Fin (r + 1), (γ j - γ b) * L j (Pi.single x 1)) = 0 := by
              have h0 := congrArg (fun f : Module.Dual F (ι → F) => f (Pi.single x 1)) hsum0
              have h1 := congrArg (fun f : Module.Dual F (ι → F) => f (Pi.single x 1)) hsum1
              simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
                smul_eq_mul] at h0 h1
              have hlin : (∑ j : Fin (r + 1), (γ j - γ b) * L j (Pi.single x 1)) =
                  (∑ j : Fin (r + 1), γ j * L j (Pi.single x 1)) -
                    γ b * (∑ j : Fin (r + 1), L j (Pi.single x 1)) := by
                simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
              rw [hlin, h1, h0, mul_zero, sub_zero]
            rw [Finset.sum_eq_single a] at helim
            · exact (mul_eq_zero.mp helim).resolve_left
                (sub_ne_zero.mpr fun hab => hba (hγ hab).symm)
            · intro j _ hja
              by_cases hjb : j = b
              · subst hjb; rw [sub_self, zero_mul]
              · rw [hother j hja hjb, mul_zero]
            · intro hau
              exact False.elim (hau (Finset.mem_univ a))
        · exact hanch a x hxa
      apply LinearMap.ext
      intro v
      obtain ⟨p, hp⟩ := ArkLib.CS25.evalOnS_surjective α k Ka hlast (fun s : ↥Ka => v (s : ι))
      set c : ι → F := ReedSolomon.evalOnPoints α (p : F[X])
      have hcC : c ∈ ReedSolomon.code α k := Submodule.mem_map.mpr ⟨(p : F[X]), p.2, rfl⟩
      have hv_sum : v - c = ∑ x : ι, (v - c) x • (Pi.single x (1 : F) : ι → F) := by
        funext y
        rw [Finset.sum_apply, Finset.sum_eq_single y]
        · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        · intro x _ hxy
          rw [Pi.smul_apply, Pi.single_apply]
          split_ifs with h
          · exact False.elim (hxy h.symm)
          · simp only [smul_eq_mul, mul_zero]
        · intro hy
          exact False.elim (hy (Finset.mem_univ y))
      have hvc0 : L a (v - c) = 0 := by
        rw [hv_sum, map_sum]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : x ∈ Ka
        · have hpx : (p : F[X]).eval (α x) = v x := congrFun hp ⟨x, hx⟩
          have hd0 : (v - c) x = 0 := by
            change v x - (p : F[X]).eval (α x) = 0
            rw [hpx, sub_self]
          rw [map_smul, hd0, zero_smul]
        · rw [map_smul, hsupp x hx, smul_zero]
      have hsplit : v = (v - c) + c := (sub_add_cancel v c).symm
      rw [hsplit, map_add, hvc0, hannC a c hcC, add_zero, LinearMap.zero_apply]
    have hsum0' : ∑ j : Fin r, L j.castSucc = 0 := by
      rw [Fin.sum_univ_castSucc, hlast0, add_zero] at hsum0
      exact hsum0
    have hsum1' : ∑ j : Fin r, γ j.castSucc • L j.castSucc = 0 := by
      rw [Fin.sum_univ_castSucc, hlast0, smul_zero, add_zero] at hsum1
      exact hsum1
    exact Fin.lastCases hlast0
      (twisted_syzygy_leaf_zero α k hrest (hγ.comp (Fin.castSucc_injective r))
        (fun j => hanch j.castSucc) (fun j => hannC j.castSucc) hsum0' hsum1') i

/-- **Universal Non-Pair-Degenerate G87 Peeled `mcaEvent` Cap.**
Without *any* pair-degeneracy or core-count assumption on `(u₀, u₁)`, if `1 ≤ r` distinct scalars
`γ : Fin r → F` admit line-agreement witnesses `(S_0, ..., S_{r-1})` satisfying `mcaEvent` at at
least one index (`u₁ ∉ RS[α, k]`) and `PeeledSupportFamily k S`, then
`(∑ i, ((S i).card - k)) + 1 ≤ 2 * (n - k)`. -/
theorem nonPairDegenerate_peeled_mcaEvent_cap {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] (α : ι ↪ F) {n k r : ℕ}
    (hn : Fintype.card ι = n) (hkn : k ≤ n) (hr : 1 ≤ r)
    {δ : ℝ≥0} {u₀ u₁ : ι → F} {γ : Fin r → F} (hγ : Function.Injective γ)
    (hmca0 : _root_.ProximityGap.mcaEvent (ReedSolomon.code α k : Set (ι → F)) δ u₀ u₁
      (γ ⟨0, hr⟩))
    {S : Fin r → Finset ι} (hS : ∀ i, k ≤ (S i).card) (hpeel : PeeledSupportFamily k S)
    (hline : ∀ i, ∃ c ∈ ReedSolomon.code α k, ∀ x ∈ S i, c x = u₀ x + γ i * u₁ x) :
    (∑ i : Fin r, ((S i).card - k)) + 1 ≤ 2 * (n - k) := by
  classical
  set C := ReedSolomon.code α k
  have hu₁_not : u₁ ∉ C := by
    intro hu₁C
    obtain ⟨S₀, _hS₀, ⟨w, hw, hl₀⟩, hno⟩ := hmca0
    exact hno ⟨w - γ ⟨0, hr⟩ • u₁, C.sub_mem hw (C.smul_mem _ hu₁C), u₁, hu₁C, fun x hx => by
      simp only [Pi.sub_apply, Pi.smul_apply, hl₀ x hx, add_sub_cancel_right, and_self]⟩
  have hex_row : ∀ i : Fin r,
      ∃ ℓ : Fin ((S i).card - k) → Module.Dual F (ι → F),
        LinearIndependent F ℓ ∧
        (∀ j x, x ∉ S i → ℓ j (Pi.single x 1) = 0) ∧
        (∀ j, C ≤ LinearMap.ker (ℓ j)) ∧
        (∀ j, ℓ j (u₀ + γ i • u₁) = 0) := by
    intro i
    set res : (ι → F) →ₗ[F] ((↥(S i) : Type _) → F) :=
      LinearMap.funLeft F F (fun s : ↥(S i) => (s : ι))
    set M : Submodule F ((↥(S i) : Type _) → F) := C.map res
    set π : (ι → F) →ₗ[F] (((↥(S i) : Type _) → F) ⧸ M) := M.mkQ.comp res
    have hπsurj : Function.Surjective π :=
      (Submodule.mkQ_surjective M).comp
        (LinearMap.funLeft_surjective_of_injective F F _ Subtype.val_injective)
    have hM_eq : M = LinearMap.range (ArkLib.CS25.evalOnS α k (S i)) := by
      ext w
      simp only [M, C, ReedSolomon.code, Submodule.mem_map, LinearMap.mem_range]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨⟨p, hp⟩, rfl⟩
      · rintro ⟨⟨p, hp⟩, rfl⟩
        exact ⟨ReedSolomon.evalOnPoints α p, ⟨p, hp, rfl⟩, rfl⟩
    have hM_fr : Module.finrank F M = k := by
      rw [hM_eq]
      exact ArkLib.ProximityGap.Frontier.SYZ21.punctureDim_of_le_card α k (S i) (hS i)
    have hdimS : Module.finrank F ((↥(S i) : Type _) → F) = (S i).card := by
      rw [Module.finrank_pi, Fintype.card_coe]
    have hqM := Submodule.finrank_quotient_add_finrank M
    have hdual : Module.finrank F (Module.Dual F (((↥(S i) : Type _) → F) ⧸ M)) =
        (S i).card - k := by
      rw [Subspace.dual_finrank_eq]
      omega
    let b := Module.finBasis F (Module.Dual F (((↥(S i) : Type _) → F) ⧸ M))
    let eIdx : Fin ((S i).card - k) ≃
        Fin (Module.finrank F (Module.Dual F (((↥(S i) : Type _) → F) ⧸ M))) :=
      finCongr hdual.symm
    let lam : Fin ((S i).card - k) → Module.Dual F (((↥(S i) : Type _) → F) ⧸ M) :=
      fun j => b (eIdx j)
    have hlam_li : LinearIndependent F lam := b.linearIndependent.comp _ eIdx.injective
    refine ⟨fun j => (lam j).comp π, ?_, ?_, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro a ha
      have hlam0 : ∑ j, a j • lam j = 0 := by
        apply LinearMap.ext
        intro q
        obtain ⟨v, rfl⟩ := hπsurj q
        simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          LinearMap.zero_apply] using congrArg (fun f => f v) ha
      exact Fintype.linearIndependent_iff.mp hlam_li a hlam0
    · intro j x hx
      have hres0 : res (Pi.single x (1 : F) : ι → F) = 0 := by
        funext s
        rw [LinearMap.funLeft_apply, Pi.zero_apply, Pi.single_apply]
        split_ifs with hsx
        · exact False.elim (hx (hsx ▸ s.2))
        · rfl
      simp only [π, LinearMap.comp_apply, hres0, map_zero]
    · intro j c hc
      rw [LinearMap.mem_ker]
      have hπc : π c = 0 := by
        simp only [π, LinearMap.comp_apply, Submodule.mkQ_apply]
        exact (Submodule.Quotient.mk_eq_zero M).mpr (Submodule.mem_map_of_mem hc)
      simp only [LinearMap.comp_apply, hπc, map_zero]
    · intro j
      obtain ⟨c, hcC, hc_eq⟩ := hline i
      have hres_eq : res (u₀ + γ i • u₁) = res c := by
        funext s
        simpa only [res, LinearMap.funLeft_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          using (hc_eq (s : ι) s.2).symm
      have hπ0 : π (u₀ + γ i • u₁) = 0 := by
        simp only [π, LinearMap.comp_apply, hres_eq, Submodule.mkQ_apply]
        exact (Submodule.Quotient.mk_eq_zero M).mpr (Submodule.mem_map_of_mem hcC)
      simp only [LinearMap.comp_apply, hπ0, map_zero]
  choose ℓ hli hanch hker hval using hex_row
  let φ : (Σ i : Fin r, Fin ((S i).card - k)) → Module.Dual F (SyndromePair C) :=
    fun p =>
      (C.liftQ (ℓ p.1 p.2) (hker p.1 p.2)).comp (LinearMap.fst F _ _) +
        γ p.1 • (C.liftQ (ℓ p.1 p.2) (hker p.1 p.2)).comp (LinearMap.snd F _ _)
  have hφ_li : LinearIndependent F φ := by
    rw [Fintype.linearIndependent_iff]
    intro cc hcc
    set L : Fin r → Module.Dual F (ι → F) := fun i => ∑ j : Fin ((S i).card - k), cc ⟨i, j⟩ • ℓ i j
    have hLa : ∀ i x, x ∉ S i → L i (Pi.single x 1) = 0 := fun i x hx => by
      simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, hanch i _ x hx, smul_zero,
        Finset.sum_const_zero]
    have hLc : ∀ i c, c ∈ C → L i c = 0 := fun i c hc => by
      simp only [L, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.mem_ker.mp (hker i _ hc), smul_zero, Finset.sum_const_zero]
    have hs0 : ∑ i : Fin r, L i = 0 := by
      apply LinearMap.ext
      intro v
      have hv := congrArg (fun f => f ((C.mkQ v, 0) : SyndromePair C)) hcc
      simp only [φ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.zero_apply,
        Submodule.mkQ_apply, Submodule.liftQ_apply, map_zero, smul_zero, add_zero] at hv
      rw [Fintype.sum_sigma] at hv
      simpa only [L, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] using hv
    have hs1 : ∑ i : Fin r, γ i • L i = 0 := by
      apply LinearMap.ext
      intro v
      have hv := congrArg (fun f => f ((0, C.mkQ v) : SyndromePair C)) hcc
      simp only [φ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.zero_apply,
        Submodule.mkQ_apply, Submodule.liftQ_apply, map_zero, zero_add] at hv
      rw [Fintype.sum_sigma] at hv
      have hswap : (∑ i : Fin r, ∑ j, cc ⟨i, j⟩ • (γ i • (ℓ i j) v)) =
          (∑ i : Fin r, γ i • ∑ j, cc ⟨i, j⟩ • (ℓ i j) v) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [smul_eq_mul]
        ring
      rw [hswap] at hv
      simpa only [L, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] using hv
    have hL0 := twisted_syzygy_leaf_zero α k hpeel hγ hLa hLc hs0 hs1
    rintro ⟨i, j⟩
    exact Fintype.linearIndependent_iff.mp (hli i) (fun j' => cc ⟨i, j'⟩) (hL0 i) j
  have hφ_ann : ∀ p, φ p (syndromePair C u₀ u₁) = 0 := by
    intro p
    have hl := hval p.1 p.2
    rw [map_add, map_smul] at hl
    simpa only [φ, syndromePair, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, Submodule.mkQ_apply,
      Submodule.liftQ_apply] using hl
  have hne : syndromePair C u₀ u₁ ≠ 0 := by
    rw [Ne, syndromePair_eq_zero_iff]
    exact fun hc => hu₁_not hc.2
  have hk_code : Module.finrank F C = k := by
    have hU := ArkLib.ProximityGap.Frontier.SYZ21.punctureDim_of_le_card α k Finset.univ
      (by rw [Finset.card_univ, hn]; exact hkn)
    let resU : (ι → F) →ₗ[F] (↥(Finset.univ : Finset ι) → F) :=
      LinearMap.funLeft F F (fun s : ↥(Finset.univ : Finset ι) => (s : ι))
    let fU : C →ₗ[F] (↥(Finset.univ : Finset ι) → F) := resU.comp C.subtype
    have hrange : LinearMap.range fU = LinearMap.range (ArkLib.CS25.evalOnS α k Finset.univ) := by
      ext w
      simp only [fU, resU, C, ReedSolomon.code, LinearMap.mem_range, LinearMap.comp_apply,
        Submodule.coe_subtype]
      constructor
      · rintro ⟨⟨_, ⟨p, hp, rfl⟩⟩, rfl⟩
        exact ⟨⟨p, hp⟩, rfl⟩
      · rintro ⟨⟨p, hp⟩, rfl⟩
        exact ⟨⟨ReedSolomon.evalOnPoints α p, ⟨p, hp, rfl⟩⟩, rfl⟩
    have hkerU : LinearMap.ker fU = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker] at hc
      exact Subtype.ext (funext fun x => congrFun hc ⟨x, Finset.mem_univ x⟩)
    have : FiniteDimensional F (ι → F) := Module.Finite.pi
    have : FiniteDimensional F C := FiniteDimensional.of_injective C.subtype Subtype.val_injective
    have hrn := LinearMap.finrank_range_add_finrank_ker fU
    rw [hrange, hU, hkerU, finrank_bot, add_zero] at hrn
    exact hrn.symm
  have hcap := ArkLib.ProximityGap.Frontier.SYZ20JointRankSuperadditive.plantable_span_cap hne
    (Set.range φ) (by rintro _ ⟨p, rfl⟩; exact hφ_ann p)
  rw [finrank_span_eq_card hφ_li, Fintype.card_sigma, finrank_syndromePair, hn, hk_code] at hcap
  simpa only [Fintype.card_fin] using hcap

/-- **Concrete Non-Pair-Degenerate Peeled Bad-Scalar Caps (`r ≤ 4` on `μ_20`; `r ≤ 5` at `2^30`).**
1. At `(n = 20, k = 10, t_w = 14)` (`SYZ70–SYZ72`), any peeled `mcaEvent` family has `r ≤ 4`.
2. At `(n = 2^30, k = 2^29, t_w = 715,827,884)` (strip predecessor), any peeled `mcaEvent` family
   has `r ≤ 5`; hence **every** 6-subset of bad scalars on an `r ≥ 6` stack forces
   `2^29 + 1 ≤ (multThreeLocus S).card`. -/
theorem strip_and_middleSlot_peeled_caps :
    (∀ r : ℕ, r * (14 - 10) + 1 ≤ 2 * (20 - 10) → r ≤ 4) ∧
    (∀ r : ℕ, r * (715827884 - 2 ^ 29) + 1 ≤ 2 * (2 ^ 30 - 2 ^ 29) → r ≤ 5) :=
  ⟨fun _ h => by omega, fun _ h => by omega⟩

end MultiCoreAndPeeledGate

/-! ## 3. Universal `q`-fiber 4-head dual-price theorem & `313,174,699` barrier -/

section QFiberDualPriceBarrier

/-- Number of unordered pairs `{i, j} ⊂ Fin 4` (`i < j`) where `g i = g j` (`∈ {0, 1, 2, 3, 6}`). -/
def pairCoincidences {F : Type*} [DecidableEq F] (g : Fin 4 → F) : ℕ :=
  (if g 0 = g 1 then 1 else 0) + (if g 0 = g 2 then 1 else 0) +
    (if g 0 = g 3 then 1 else 0) + (if g 1 = g 2 then 1 else 0) +
    (if g 1 = g 3 then 1 else 0) + (if g 2 = g 3 then 1 else 0)

/-- Dual-price fiber bonus above `8` (`4` on `C_4`, `3` on `T`, `0` on `B, P, D`). -/
def fiberBonus {F : Type*} [DecidableEq F] (g : Fin 4 → F) : ℕ :=
  if g 0 = g 1 ∧ g 0 = g 2 ∧ g 0 = g 3 then 4
  else if pairCoincidences g = 3 then 3
  else 0

theorem six_c4_add_three_triple_le_pairCoincidences {F : Type*} [DecidableEq F] (g : Fin 4 → F) :
    (if g 0 = g 1 ∧ g 0 = g 2 ∧ g 0 = g 3 then 6 else 0) +
      (if ¬(g 0 = g 1 ∧ g 0 = g 2 ∧ g 0 = g 3) ∧ pairCoincidences g = 3 then 3 else 0) ≤
    pairCoincidences g := by
  by_cases h4 : g 0 = g 1 ∧ g 0 = g 2 ∧ g 0 = g 3
  · obtain ⟨h01, h02, h03⟩ := h4
    have h12 : g 1 = g 2 := h01.symm.trans h02
    have h13 : g 1 = g 3 := h01.symm.trans h03
    have h23 : g 2 = g 3 := h02.symm.trans h03
    simp only [pairCoincidences, h01, h12, h23, and_self, not_true_eq_false,
      false_and, ↓reduceIte, add_zero, le_refl]
  · simp only [h4, ↓reduceIte, not_false_eq_true, true_and, zero_add]
    split_ifs with h3 <;> omega

private theorem pairCoincidences_eq_of {F : Type*} [DecidableEq F] (g : Fin 4 → F)
    {a b c d e f : ℕ}
    (h01 : (if g 0 = g 1 then 1 else 0 : ℕ) = a) (h02 : (if g 0 = g 2 then 1 else 0 : ℕ) = b)
    (h03 : (if g 0 = g 3 then 1 else 0 : ℕ) = c) (h12 : (if g 1 = g 2 then 1 else 0 : ℕ) = d)
    (h13 : (if g 1 = g 3 then 1 else 0 : ℕ) = e) (h23 : (if g 2 = g 3 then 1 else 0 : ℕ) = f) :
    pairCoincidences g = a + b + c + d + e + f := by
  unfold pairCoincidences
  rw [h01, h02, h03, h12, h13, h23]

private theorem three_le_fiberBonus_of {F : Type*} [DecidableEq F] (g : Fin 4 → F)
    (h : (g 0 = g 1 ∧ g 0 = g 2 ∧ g 0 = g 3) ∨ pairCoincidences g = 3) : 3 ≤ fiberBonus g := by
  unfold fiberBonus
  split_ifs with h4 h3
  · decide
  · exact le_rfl
  · rcases h with h | h
    · exact absurd h h4
    · exact absurd h h3

theorem site_nonroot_theta_le {F : Type*} [DecidableEq F] (g : Fin 4 → F)
    (S_core : Finset (Fin 4)) (hconst : ∀ h₁ ∈ S_core, ∀ h₂ ∈ S_core, g h₁ = g h₂)
    {ℓ : ℕ} (hℓ : ℓ ≤ 1) (hfull : S_core.card = 4 → ℓ = 0) :
    3 * S_core.card + 2 * ℓ ≤ 8 + fiberBonus g := by
  have hle4 : S_core.card ≤ 4 :=
    (Finset.card_le_card (Finset.subset_univ S_core)).trans (by simp)
  by_cases hc2 : S_core.card ≤ 2
  · omega
  · by_cases hc4 : S_core.card = 4
    · have huniv : S_core = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ S_core) (by simp [hc4])
      have h01 : g 0 = g 1 := hconst 0 (by simp [huniv]) 1 (by simp [huniv])
      have h02 : g 0 = g 2 := hconst 0 (by simp [huniv]) 2 (by simp [huniv])
      have h03 : g 0 = g 3 := hconst 0 (by simp [huniv]) 3 (by simp [huniv])
      have hℓ0 := hfull hc4
      have hb : fiberBonus g = 4 := ite_eq_left ⟨h01, h02, h03⟩
      omega
    · have hc3 : S_core.card = 3 := by omega
      have hne_u : S_core ≠ Finset.univ := fun hu => by simp [hu] at hc3
      have hsd_ne : (Finset.univ \ S_core).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        apply hne_u
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ S_core)
        have hsub : Finset.univ ⊆ S_core := Finset.sdiff_eq_empty_iff_subset.mp hemp
        exact Finset.card_le_card hsub
      obtain ⟨m, hm_sdiff⟩ := hsd_ne
      have hm_not : m ∉ S_core := (Finset.mem_sdiff.mp hm_sdiff).2
      have hsub_er : S_core ⊆ Finset.univ.erase m := fun x hx =>
        Finset.mem_erase.mpr ⟨fun hxm => hm_not (hxm ▸ hx), Finset.mem_univ x⟩
      have heq_er : S_core = Finset.univ.erase m :=
        Finset.eq_of_subset_of_card_le hsub_er (by simp [hc3])
      have hmem_of_ne : ∀ i : Fin 4, i ≠ m → i ∈ S_core := fun i him => by
        rw [heq_er]
        exact Finset.mem_erase.mpr ⟨him, Finset.mem_univ i⟩
      have hbonus_ge : ∀ m' : Fin 4, (∀ i : Fin 4, i ≠ m' → i ∈ S_core) → 3 ≤ fiberBonus g := by
        intro m' hmem
        apply three_le_fiberBonus_of
        fin_cases m'
        · have h12 : g 1 = g 2 := hconst 1 (hmem 1 (by decide)) 2 (hmem 2 (by decide))
          have h13 : g 1 = g 3 := hconst 1 (hmem 1 (by decide)) 3 (hmem 3 (by decide))
          by_cases h01 : g 0 = g 1
          · exact Or.inl ⟨h01, h01.trans h12, h01.trans h13⟩
          · exact Or.inr (pairCoincidences_eq_of g (ite_eq_right h01)
              (ite_eq_right fun h => h01 (h.trans h12.symm))
              (ite_eq_right fun h => h01 (h.trans h13.symm))
              (ite_eq_left h12) (ite_eq_left h13) (ite_eq_left (h12.symm.trans h13)))
        · have h02 : g 0 = g 2 := hconst 0 (hmem 0 (by decide)) 2 (hmem 2 (by decide))
          have h03 : g 0 = g 3 := hconst 0 (hmem 0 (by decide)) 3 (hmem 3 (by decide))
          by_cases h01 : g 0 = g 1
          · exact Or.inl ⟨h01, h02, h03⟩
          · exact Or.inr (pairCoincidences_eq_of g (ite_eq_right h01) (ite_eq_left h02)
              (ite_eq_left h03)
              (ite_eq_right fun h => h01 (h02.trans h.symm))
              (ite_eq_right fun h => h01 (h03.trans h.symm))
              (ite_eq_left (h02.symm.trans h03)))
        · have h01 : g 0 = g 1 := hconst 0 (hmem 0 (by decide)) 1 (hmem 1 (by decide))
          have h03 : g 0 = g 3 := hconst 0 (hmem 0 (by decide)) 3 (hmem 3 (by decide))
          by_cases h02 : g 0 = g 2
          · exact Or.inl ⟨h01, h02, h03⟩
          · exact Or.inr (pairCoincidences_eq_of g (ite_eq_left h01) (ite_eq_right h02)
              (ite_eq_left h03)
              (ite_eq_right fun h => h02 (h01.trans h))
              (ite_eq_left (h01.symm.trans h03))
              (ite_eq_right fun h => h02 (h03.trans h.symm)))
        · have h01 : g 0 = g 1 := hconst 0 (hmem 0 (by decide)) 1 (hmem 1 (by decide))
          have h02 : g 0 = g 2 := hconst 0 (hmem 0 (by decide)) 2 (hmem 2 (by decide))
          by_cases h03 : g 0 = g 3
          · exact Or.inl ⟨h01, h02, h03⟩
          · exact Or.inr (pairCoincidences_eq_of g (ite_eq_left h01) (ite_eq_left h02)
              (ite_eq_right h03)
              (ite_eq_left (h01.symm.trans h02))
              (ite_eq_right fun h => h03 (h01.trans h))
              (ite_eq_right fun h => h03 (h02.trans h)))
      have hb3 := hbonus_ge m hmem_of_ne
      omega

private theorem card_eval_eq_le {F : Type} [Field F] [DecidableEq F] (Q : Finset F)
    {p q : F[X]} {d : ℕ} (hpq : p ≠ q) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (Q.filter (fun y => p.eval y = q.eval y)).card ≤ d := by
  set S := Q.filter (fun y => p.eval y = q.eval y)
  have hdvd : ArkLib.ProximityGap.F1RegionSyzygy.vanishing S ∣ (p - q) :=
    vanishing_dvd_of_eval_zero S fun y hy => by
      rw [Polynomial.eval_sub, (Finset.mem_filter.mp hy).2, sub_self]
  have hdiff0 : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hmul := exactQuot_spec (ArkLib.ProximityGap.F1RegionSyzygy.vanishing S) hdvd
  have hV0 := ArkLib.ProximityGap.F1RegionSyzygy.vanishing_ne_zero S
  have hquot0 : exactQuot (ArkLib.ProximityGap.F1RegionSyzygy.vanishing S) hdvd ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hmul
    exact hdiff0 hmul.symm
  have hnd : (p - q).natDegree =
      S.card + (exactQuot (ArkLib.ProximityGap.F1RegionSyzygy.vanishing S) hdvd).natDegree := by
    have h := congrArg Polynomial.natDegree hmul
    rw [natDegree_mul hV0 hquot0,
      ArkLib.ProximityGap.F1RegionSyzygy.vanishing_natDegree S] at h
    exact h.symm
  have hsub_le : (p - q).natDegree ≤ d :=
    (Polynomial.natDegree_sub_le p q).trans (max_le hp hq)
  omega

/-- **Pairwise-Root Degree Bound (`6 C_4 + 3 T ≤ 6 d`) and Odd-Degree Tightening
(`4 C_4 + 3 T ≤ 6 d - 2`).**
For any 4 pairwise-distinct polynomials `f : Fin 4 → F[X]` of degree `≤ d` and finite fiber set
`Q : Finset F`, let `C4_set` be the 4-way coincidence fibers and `T_set` the 3-way coincidence
fibers in `Q`. Then `6 * |C4_set| + 3 * |T_set| ≤ 6 * d`, and whenever `Odd d`,
`4 * |C4_set| + 3 * |T_set| ≤ 6 * d - 2` (with `|T_set| ≤ 2 * d - 1` if `C4_set = ∅`). -/
theorem quotient_coincidence_degree_bounds {F : Type} [Field F] [DecidableEq F]
    (Q : Finset F) (f : Fin 4 → F[X]) {d : ℕ}
    (hdist : ∀ i j : Fin 4, i ≠ j → f i ≠ f j)
    (hdeg : ∀ i : Fin 4, (f i).natDegree ≤ d) :
    let g := fun (y : F) (h : Fin 4) => (f h).eval y
    let C4_set := Q.filter (fun y => g y 0 = g y 1 ∧ g y 0 = g y 2 ∧ g y 0 = g y 3)
    let T_set := Q.filter (fun y =>
      ¬(g y 0 = g y 1 ∧ g y 0 = g y 2 ∧ g y 0 = g y 3) ∧ pairCoincidences (g y) = 3)
    6 * C4_set.card + 3 * T_set.card ≤ 6 * d ∧
      (Odd d → 4 * C4_set.card + 3 * T_set.card ≤ 6 * d - 2 ∧
        (C4_set.card = 0 → T_set.card ≤ 2 * d - 1)) := by
  intro g C4_set T_set
  have hpair_le : ∀ i j : Fin 4, i ≠ j → (Q.filter (fun y => g y i = g y j)).card ≤ d :=
    fun i j hij => card_eval_eq_le Q (hdist i j hij) (hdeg i) (hdeg j)
  have hsum_pair : (∑ y ∈ Q, pairCoincidences (g y)) ≤ 6 * d := by
    simp only [pairCoincidences, Finset.sum_add_distrib, ← Finset.card_filter]
    have h01 := hpair_le 0 1 (by decide)
    have h02 := hpair_le 0 2 (by decide)
    have h03 := hpair_le 0 3 (by decide)
    have h12 := hpair_le 1 2 (by decide)
    have h13 := hpair_le 1 3 (by decide)
    have h23 := hpair_le 2 3 (by decide)
    omega
  have h63 : 6 * C4_set.card + 3 * T_set.card ≤ 6 * d := by
    have hpt : (∑ y ∈ Q,
        ((if g y 0 = g y 1 ∧ g y 0 = g y 2 ∧ g y 0 = g y 3 then 6 else 0) +
          (if ¬(g y 0 = g y 1 ∧ g y 0 = g y 2 ∧ g y 0 = g y 3) ∧ pairCoincidences (g y) = 3
            then 3 else 0))) ≤ ∑ y ∈ Q, pairCoincidences (g y) :=
      Finset.sum_le_sum fun y _ => six_c4_add_three_triple_le_pairCoincidences (g y)
    have hlhs : (∑ y ∈ Q,
        ((if g y 0 = g y 1 ∧ g y 0 = g y 2 ∧ g y 0 = g y 3 then 6 else 0) +
          (if ¬(g y 0 = g y 1 ∧ g y 0 = g y 2 ∧ g y 0 = g y 3) ∧ pairCoincidences (g y) = 3
            then 3 else 0))) = 6 * C4_set.card + 3 * T_set.card := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      simp only [C4_set, T_set, Finset.sum_const, smul_eq_mul]
      ring
    omega
  refine ⟨h63, fun ⟨u, hdu⟩ => ?_⟩
  set T0 := Q.filter (fun y => g y 1 = g y 2 ∧ g y 1 = g y 3 ∧ g y 0 ≠ g y 1)
  set T1 := Q.filter (fun y => g y 0 = g y 2 ∧ g y 0 = g y 3 ∧ g y 1 ≠ g y 0)
  set T2 := Q.filter (fun y => g y 0 = g y 1 ∧ g y 0 = g y 3 ∧ g y 2 ≠ g y 0)
  set T3 := Q.filter (fun y => g y 0 = g y 1 ∧ g y 0 = g y 2 ∧ g y 3 ≠ g y 0)
  have hT_sub : T_set ⊆ T0 ∪ T1 ∪ T2 ∪ T3 := by
    intro y hy
    obtain ⟨hyQ, hnot4, hp3⟩ := Finset.mem_filter.mp hy
    have hnot4' : ¬(g y 0 = g y 1 ∧ g y 0 = g y 2 ∧ g y 0 = g y 3) := hnot4
    have hp3' : pairCoincidences (g y) = 3 := hp3
    have key : (((g y 1 = g y 2 ∧ g y 1 = g y 3 ∧ g y 0 ≠ g y 1) ∨
        (g y 0 = g y 2 ∧ g y 0 = g y 3 ∧ g y 1 ≠ g y 0)) ∨
        (g y 0 = g y 1 ∧ g y 0 = g y 3 ∧ g y 2 ≠ g y 0)) ∨
        (g y 0 = g y 1 ∧ g y 0 = g y 2 ∧ g y 3 ≠ g y 0) := by
      unfold pairCoincidences at hp3'
      by_cases e01 : g y 0 = g y 1 <;> by_cases e02 : g y 0 = g y 2 <;>
        by_cases e03 : g y 0 = g y 3 <;> by_cases e12 : g y 1 = g y 2 <;>
        by_cases e13 : g y 1 = g y 3 <;> by_cases e23 : g y 2 = g y 3
      all_goals first | rw [ite_eq_left e01] at hp3' | rw [ite_eq_right e01] at hp3'
      all_goals first | rw [ite_eq_left e02] at hp3' | rw [ite_eq_right e02] at hp3'
      all_goals first | rw [ite_eq_left e03] at hp3' | rw [ite_eq_right e03] at hp3'
      all_goals first | rw [ite_eq_left e12] at hp3' | rw [ite_eq_right e12] at hp3'
      all_goals first | rw [ite_eq_left e13] at hp3' | rw [ite_eq_right e13] at hp3'
      all_goals first | rw [ite_eq_left e23] at hp3' | rw [ite_eq_right e23] at hp3'
      all_goals first
        | omega
        | exact False.elim (hnot4' ⟨e01, e02, e03⟩)
        | exact False.elim (e12 (e01.symm.trans e02))
        | exact False.elim (e13 (e01.symm.trans e03))
        | exact False.elim (e23 (e02.symm.trans e03))
        | exact False.elim (e02 (e01.trans e12))
        | exact False.elim (e03 (e01.trans e13))
        | exact False.elim (e03 (e02.trans e23))
        | exact False.elim (e01 (e02.trans e12.symm))
        | exact False.elim (e01 (e03.trans e13.symm))
        | exact False.elim (e02 (e03.trans e23.symm))
        | exact Or.inl (Or.inl (Or.inl ⟨e12, e13, e01⟩))
        | exact Or.inl (Or.inl (Or.inr ⟨e02, e03, Ne.symm e01⟩))
        | exact Or.inl (Or.inr ⟨e01, e03, Ne.symm e02⟩)
        | exact Or.inr ⟨e01, e02, Ne.symm e03⟩
    rcases key with ((h0 | h1) | h2) | h3
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyQ, h0⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyQ, h1⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hyQ, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyQ, h3⟩)
  have hT_le : T_set.card ≤ T0.card + T1.card + T2.card + T3.card := by
    calc T_set.card
        ≤ (T0 ∪ T1 ∪ T2 ∪ T3).card := Finset.card_le_card hT_sub
      _ ≤ (T0 ∪ T1 ∪ T2).card + T3.card := Finset.card_union_le _ _
      _ ≤ (T0 ∪ T1).card + T2.card + T3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ T0.card + T1.card + T2.card + T3.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
  have disj3_le : ∀ (A B : Finset F) (i j : Fin 4), i ≠ j →
      Disjoint C4_set A → Disjoint C4_set B → Disjoint A B →
      C4_set ∪ A ∪ B ⊆ Q.filter (fun y => g y i = g y j) →
      C4_set.card + A.card + B.card ≤ d := by
    intro A B i j hij hdCA hdCB hdAB hsub_ij
    have hc := (Finset.card_le_card hsub_ij).trans (hpair_le i j hij)
    have hdCAB : Disjoint (C4_set ∪ A) B := Finset.disjoint_union_left.mpr ⟨hdCB, hdAB⟩
    rwa [Finset.card_union_of_disjoint hdCAB, Finset.card_union_of_disjoint hdCA] at hc
  have hdC0 : Disjoint C4_set T0 := Finset.disjoint_left.mpr fun y hc ht =>
    (Finset.mem_filter.mp ht).2.2.2 (Finset.mem_filter.mp hc).2.1
  have hdC1 : Disjoint C4_set T1 := Finset.disjoint_left.mpr fun y hc ht =>
    (Finset.mem_filter.mp ht).2.2.2 (Finset.mem_filter.mp hc).2.1.symm
  have hdC2 : Disjoint C4_set T2 := Finset.disjoint_left.mpr fun y hc ht =>
    (Finset.mem_filter.mp ht).2.2.2 (Finset.mem_filter.mp hc).2.2.1.symm
  have hdC3 : Disjoint C4_set T3 := Finset.disjoint_left.mpr fun y hc ht =>
    (Finset.mem_filter.mp ht).2.2.2 (Finset.mem_filter.mp hc).2.2.2.symm
  have hd01 : Disjoint T0 T1 := Finset.disjoint_left.mpr fun y h0 h1 =>
    (Finset.mem_filter.mp h0).2.2.2
      ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h0).2.1.symm)
  have hd02 : Disjoint T0 T2 := Finset.disjoint_left.mpr fun y h0 h2 =>
    (Finset.mem_filter.mp h0).2.2.2 (Finset.mem_filter.mp h2).2.1
  have hd03 : Disjoint T0 T3 := Finset.disjoint_left.mpr fun y h0 h3 =>
    (Finset.mem_filter.mp h0).2.2.2 (Finset.mem_filter.mp h3).2.1
  have hd12 : Disjoint T1 T2 := Finset.disjoint_left.mpr fun y h1 h2 =>
    (Finset.mem_filter.mp h1).2.2.2 (Finset.mem_filter.mp h2).2.1.symm
  have hd13 : Disjoint T1 T3 := Finset.disjoint_left.mpr fun y h1 h3 =>
    (Finset.mem_filter.mp h1).2.2.2 (Finset.mem_filter.mp h3).2.1.symm
  have hd23 : Disjoint T2 T3 := Finset.disjoint_left.mpr fun y h2 h3 =>
    (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h3).2.2.1.symm
  have hb23 := disj3_le T0 T1 2 3 (by decide) hdC0 hdC1 hd01 fun y hy => by
    rcases Finset.mem_union.mp hy with hCA | h1
    · rcases Finset.mem_union.mp hCA with hC | h0
      · obtain ⟨hyQ, _, e02, e03⟩ := Finset.mem_filter.mp hC
        exact Finset.mem_filter.mpr ⟨hyQ, e02.symm.trans e03⟩
      · obtain ⟨hyQ, e12, e13, _⟩ := Finset.mem_filter.mp h0
        exact Finset.mem_filter.mpr ⟨hyQ, e12.symm.trans e13⟩
    · obtain ⟨hyQ, e02, e03, _⟩ := Finset.mem_filter.mp h1
      exact Finset.mem_filter.mpr ⟨hyQ, e02.symm.trans e03⟩
  have hb13 := disj3_le T0 T2 1 3 (by decide) hdC0 hdC2 hd02 fun y hy => by
    rcases Finset.mem_union.mp hy with hCA | h2
    · rcases Finset.mem_union.mp hCA with hC | h0
      · obtain ⟨hyQ, e01, _, e03⟩ := Finset.mem_filter.mp hC
        exact Finset.mem_filter.mpr ⟨hyQ, e01.symm.trans e03⟩
      · obtain ⟨hyQ, _, e13, _⟩ := Finset.mem_filter.mp h0
        exact Finset.mem_filter.mpr ⟨hyQ, e13⟩
    · obtain ⟨hyQ, e01, e03, _⟩ := Finset.mem_filter.mp h2
      exact Finset.mem_filter.mpr ⟨hyQ, e01.symm.trans e03⟩
  have hb12 := disj3_le T0 T3 1 2 (by decide) hdC0 hdC3 hd03 fun y hy => by
    rcases Finset.mem_union.mp hy with hCA | h3
    · rcases Finset.mem_union.mp hCA with hC | h0
      · obtain ⟨hyQ, e01, e02, _⟩ := Finset.mem_filter.mp hC
        exact Finset.mem_filter.mpr ⟨hyQ, e01.symm.trans e02⟩
      · obtain ⟨hyQ, e12, _, _⟩ := Finset.mem_filter.mp h0
        exact Finset.mem_filter.mpr ⟨hyQ, e12⟩
    · obtain ⟨hyQ, e01, e02, _⟩ := Finset.mem_filter.mp h3
      exact Finset.mem_filter.mpr ⟨hyQ, e01.symm.trans e02⟩
  have hb03 := disj3_le T1 T2 0 3 (by decide) hdC1 hdC2 hd12 fun y hy => by
    rcases Finset.mem_union.mp hy with hCA | h2
    · rcases Finset.mem_union.mp hCA with hC | h1
      · obtain ⟨hyQ, _, _, e03⟩ := Finset.mem_filter.mp hC
        exact Finset.mem_filter.mpr ⟨hyQ, e03⟩
      · obtain ⟨hyQ, _, e03, _⟩ := Finset.mem_filter.mp h1
        exact Finset.mem_filter.mpr ⟨hyQ, e03⟩
    · obtain ⟨hyQ, _, e03, _⟩ := Finset.mem_filter.mp h2
      exact Finset.mem_filter.mpr ⟨hyQ, e03⟩
  have hb02 := disj3_le T1 T3 0 2 (by decide) hdC1 hdC3 hd13 fun y hy => by
    rcases Finset.mem_union.mp hy with hCA | h3
    · rcases Finset.mem_union.mp hCA with hC | h1
      · obtain ⟨hyQ, _, e02, _⟩ := Finset.mem_filter.mp hC
        exact Finset.mem_filter.mpr ⟨hyQ, e02⟩
      · obtain ⟨hyQ, e02, _, _⟩ := Finset.mem_filter.mp h1
        exact Finset.mem_filter.mpr ⟨hyQ, e02⟩
    · obtain ⟨hyQ, _, e02, _⟩ := Finset.mem_filter.mp h3
      exact Finset.mem_filter.mpr ⟨hyQ, e02⟩
  have hb01 := disj3_le T2 T3 0 1 (by decide) hdC2 hdC3 hd23 fun y hy => by
    rcases Finset.mem_union.mp hy with hCA | h3
    · rcases Finset.mem_union.mp hCA with hC | h2
      · obtain ⟨hyQ, e01, _, _⟩ := Finset.mem_filter.mp hC
        exact Finset.mem_filter.mpr ⟨hyQ, e01⟩
      · obtain ⟨hyQ, e01, _, _⟩ := Finset.mem_filter.mp h2
        exact Finset.mem_filter.mpr ⟨hyQ, e01⟩
    · obtain ⟨hyQ, e01, _, _⟩ := Finset.mem_filter.mp h3
      exact Finset.mem_filter.mpr ⟨hyQ, e01⟩
  omega

/-- **Universal `q`-Fiber (`N = 2 r s`, `k = r s`) 4-Head Dual-Price Theorem.**
For any `FourHeadWitness.CoreAllocation` over `I` partitioned into `Q.card = 2 * r` uniform fibers
of size `s` (`π : I → F`), with common locator root set `roots` disjoint from `ordinary` and
`special` and head evaluations `(A.head h).eval (dom x) = H_val x * (f h).eval (π x)` (`H_val x ≠ 0`
off `roots`), the core-size sum and scalar count satisfy
`3 * ∑ h, (A.core h).card + 2 * A.count ≤ 4 * roots.card + s * (16 * r + 4 * C_4 + 3 * T)`. -/
theorem qFiber_dual_price_bound {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Field F] [Fintype F] [DecidableEq F] {dom : I ↪ F} {r s : ℕ} {δ : ℝ≥0}
    (A : _root_.ProximityGap.FourHeadWitness.CoreAllocation dom (r * s) δ)
    (Q : Finset F) (hQ : Q.card = 2 * r)
    (π : I → F) (hπQ : ∀ x : I, π x ∈ Q)
    (hfib : ∀ y ∈ Q, (Finset.univ.filter (fun x : I => π x = y)).card = s)
    (roots : Finset I) (hd_ord : Disjoint roots A.ordinary) (hd_spec : Disjoint roots A.special)
    (H_val : I → F) (hH_nz : ∀ x : I, x ∉ roots → H_val x ≠ 0)
    (f : Fin 4 → F[X])
    (heval : ∀ (h : Fin 4) (x : I), (A.head h).eval (dom x) = H_val x * (f h).eval (π x)) :
    let g := fun (y : F) (h : Fin 4) => (f h).eval y
    let C4_set := Q.filter (fun y => g y 0 = g y 1 ∧ g y 0 = g y 2 ∧ g y 0 = g y 3)
    let T_set := Q.filter (fun y =>
      ¬(g y 0 = g y 1 ∧ g y 0 = g y 2 ∧ g y 0 = g y 3) ∧ pairCoincidences (g y) = 3)
    3 * (∑ h : Fin 4, (A.core h).card) + 2 * A.count ≤
      4 * roots.card + s * (16 * r + 4 * C4_set.card + 3 * T_set.card) := by
  set g := fun (y : F) (h : Fin 4) => (f h).eval y
  set C4_set := Q.filter (fun y => g y 0 = g y 1 ∧ g y 0 = g y 2 ∧ g y 0 = g y 3)
  set T_set := Q.filter (fun y =>
    ¬(g y 0 = g y 1 ∧ g y 0 = g y 2 ∧ g y 0 = g y 3) ∧ pairCoincidences (g y) = 3)
  let c_at (x : I) : ℕ := (Finset.univ.filter (fun h : Fin 4 => x ∈ A.core h)).card
  let l_at (x : I) : ℕ :=
    (if x ∈ A.ordinary then 1 else 0) +
      (if x ∈ A.special then (Finset.univ.image (fun h : Fin 4 => (A.head h).eval (dom x))).card
        else 0)
  let r_at (x : I) : ℕ := if x ∈ roots then 1 else 0
  have hsite : ∀ x : I, 3 * c_at x + 2 * l_at x ≤ 4 * r_at x + (8 + fiberBonus (g (π x))) := by
    intro x
    by_cases hxr : x ∈ roots
    · have hno : x ∉ A.ordinary := Finset.disjoint_left.mp hd_ord hxr
      have hns : x ∉ A.special := Finset.disjoint_left.mp hd_spec hxr
      have hc4 : c_at x ≤ 4 :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
      simp only [l_at, r_at, hxr, hno, hns, ↓reduceIte]
      omega
    · by_cases hxs : x ∈ A.special
      · have hno : x ∉ A.ordinary := Finset.disjoint_right.mp A.disjoint hxs
        have hc0 : c_at x = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro h _
          exact Finset.disjoint_right.mp (A.core_disjoint h) hxs
        have himg4 : (Finset.univ.image (fun h : Fin 4 => (A.head h).eval (dom x))).card ≤ 4 :=
          Finset.card_image_le.trans (by simp)
        simp only [l_at, r_at, hxr, hxs, hno, hc0, ↓reduceIte]
        omega
      · set S_core := Finset.univ.filter (fun h : Fin 4 => x ∈ A.core h)
        have hconst : ∀ h₁ ∈ S_core, ∀ h₂ ∈ S_core, g (π x) h₁ = g (π x) h₂ := by
          intro h₁ hh₁ h₂ hh₂
          have he₁ := A.core_agrees h₁ x (Finset.mem_filter.mp hh₁).2
          have he₂ := A.core_agrees h₂ x (Finset.mem_filter.mp hh₂).2
          rw [heval h₁ x] at he₁
          rw [heval h₂ x] at he₂
          exact mul_left_cancel₀ (hH_nz x hxr) (he₁.trans he₂.symm)
        have hl_le1 : l_at x ≤ 1 := by
          simp only [l_at, hxs, ↓reduceIte, add_zero]
          split_ifs <;> omega
        have hfull : S_core.card = 4 → l_at x = 0 := by
          intro hc4
          have huniv : S_core = Finset.univ :=
            Finset.eq_of_subset_of_card_le (Finset.subset_univ S_core) (by simp [hc4])
          have hnot_ord : x ∉ A.ordinary := by
            intro hxo
            obtain ⟨h, hh_ne⟩ := A.ordinary_mismatch x hxo
            have hh_mem : h ∈ S_core := by simp [huniv]
            exact hh_ne (A.core_agrees h x (Finset.mem_filter.mp hh_mem).2)
          simp only [l_at, hxs, hnot_ord, ↓reduceIte]
        have htheta := site_nonroot_theta_le (g (π x)) S_core hconst hl_le1 hfull
        simp only [r_at, hxr, ↓reduceIte, mul_zero, zero_add]
        exact htheta
  have hsum_c : (∑ x : I, c_at x) = ∑ h : Fin 4, (A.core h).card := by
    have hc_eq : ∀ x : I, c_at x = ∑ h : Fin 4, if x ∈ A.core h then 1 else 0 := by
      intro x
      dsimp only [c_at]
      rw [Finset.card_filter]
    simp only [hc_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hsum_l : (∑ x : I, l_at x) = A.count := by
    simp only [l_at, Finset.sum_add_distrib]
    have hord : (∑ x : I, if x ∈ A.ordinary then 1 else 0) = A.ordinary.card := by
      rw [← Finset.card_filter]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hspec : (∑ x : I, if x ∈ A.special then
        (Finset.univ.image (fun h : Fin 4 => (A.head h).eval (dom x))).card else 0) =
        ∑ x : A.special,
          (Finset.univ.image (fun h : Fin 4 => (A.head h).eval (dom x.val))).card := by
      have hf : Finset.univ.filter (fun x : I => x ∈ A.special) = A.special := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← Finset.sum_filter, hf, ← Finset.sum_attach]
      rfl
    rw [hord, hspec]
    rfl
  have hsum_r : (∑ x : I, r_at x) = roots.card := by
    dsimp only [r_at]
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hsum_fib : (∑ x : I, (8 + fiberBonus (g (π x)))) =
      s * (16 * r + 4 * C4_set.card + 3 * T_set.card) := by
    have hpart : (∑ x : I, (8 + fiberBonus (g (π x)))) =
        ∑ y ∈ Q, ∑ x ∈ Finset.univ.filter (fun x : I => π x = y), (8 + fiberBonus (g (π x))) :=
      (Finset.sum_fiberwise_of_maps_to (fun x _ => hπQ x) _).symm
    rw [hpart]
    have hinner : (∑ y ∈ Q, ∑ x ∈ Finset.univ.filter (fun x : I => π x = y),
        (8 + fiberBonus (g (π x)))) = ∑ y ∈ Q, s * (8 + fiberBonus (g y)) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hc : ∀ x ∈ Finset.univ.filter (fun x : I => π x = y),
          8 + fiberBonus (g (π x)) = 8 + fiberBonus (g y) :=
        fun x hx => by rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hfib y hy, smul_eq_mul]
    rw [hinner, ← Finset.mul_sum]
    congr 1
    have hbonus_split : ∀ y : F, fiberBonus (g y) =
        (if g y 0 = g y 1 ∧ g y 0 = g y 2 ∧ g y 0 = g y 3 then 4 else 0) +
          (if ¬(g y 0 = g y 1 ∧ g y 0 = g y 2 ∧ g y 0 = g y 3) ∧ pairCoincidences (g y) = 3
            then 3 else 0) := by
      intro y
      unfold fiberBonus
      by_cases h4 : g y 0 = g y 1 ∧ g y 0 = g y 2 ∧ g y 0 = g y 3
      · have hn : ¬(¬(g y 0 = g y 1 ∧ g y 0 = g y 2 ∧ g y 0 = g y 3) ∧
            pairCoincidences (g y) = 3) := fun h => h.1 h4
        rw [ite_eq_left h4, ite_eq_left h4, ite_eq_right hn]
      · rw [ite_eq_right h4, ite_eq_right h4, zero_add]
        by_cases h3 : pairCoincidences (g y) = 3
        · have hc : ¬(g y 0 = g y 1 ∧ g y 0 = g y 2 ∧ g y 0 = g y 3) ∧
              pairCoincidences (g y) = 3 := ⟨h4, h3⟩
          rw [ite_eq_left h3, ite_eq_left hc]
        · have hn : ¬(¬(g y 0 = g y 1 ∧ g y 0 = g y 2 ∧ g y 0 = g y 3) ∧
              pairCoincidences (g y) = 3) := fun h => h3 h.2
          rw [ite_eq_right h3, ite_eq_right hn]
    have h8 : (∑ y ∈ Q, (8 + fiberBonus (g y))) =
        8 * Q.card + 4 * C4_set.card + 3 * T_set.card := by
      simp only [hbonus_split, ← add_assoc, Finset.sum_add_distrib, ← Finset.sum_filter]
      simp only [C4_set, T_set, Finset.sum_const, smul_eq_mul]
      ring
    rw [h8, hQ]
    ring
  have htot := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hsite x
  have hL : (∑ x : I, (3 * c_at x + 2 * l_at x)) = 3 * ∑ x : I, c_at x + 2 * ∑ x : I, l_at x := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hR : (∑ x : I, (4 * r_at x + (8 + fiberBonus (g (π x))))) =
      4 * ∑ x : I, r_at x + ∑ x : I, (8 + fiberBonus (g (π x))) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hL, hR, hsum_c, hsum_l, hsum_r, hsum_fib] at htot
  exact htot

/-- **Exact Optimality of `313,174,699` on `q = 16` (`r = 8, s = 2^26`, `4 C_4 + 3 T ≤ 36`).**
Every 16-fiber 4-head quotient `CoreAllocation` at `N = 2^30, k = 2^29` with
`roots.card ≤ 2^26 - 2`, `2^30 + 1 ≤ A.count`, and `4 * C_4 + 3 * T ≤ 36` (matching
`FirstPrimeSepticCores`) has core sum `≤ 3,042,268,498`, minimum core size `≤ 760,567,124`, and
`313,174,699 / 2^30 ≤ δ`. -/
theorem septic_sixteen_fiber_sharp {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Field F] [Fintype F] [DecidableEq F] {dom : I ↪ F} {δ : ℝ≥0}
    (hn : Fintype.card I = 2 ^ 30)
    (A : _root_.ProximityGap.FourHeadWitness.CoreAllocation dom (8 * 2 ^ 26) δ)
    (Q : Finset F) (hQ : Q.card = 2 * 8)
    (π : I → F) (hπQ : ∀ x : I, π x ∈ Q)
    (hfib : ∀ y ∈ Q, (Finset.univ.filter (fun x : I => π x = y)).card = 2 ^ 26)
    (roots : Finset I) (hR : roots.card ≤ 2 ^ 26 - 2)
    (hd_ord : Disjoint roots A.ordinary) (hd_spec : Disjoint roots A.special)
    (H_val : I → F) (hH_nz : ∀ x : I, x ∉ roots → H_val x ≠ 0)
    (f : Fin 4 → F[X])
    (heval : ∀ (h : Fin 4) (x : I), (A.head h).eval (dom x) = H_val x * (f h).eval (π x))
    (hcount : 2 ^ 30 + 1 ≤ A.count)
    (htable :
      let g := fun (y : F) (h : Fin 4) => (f h).eval y
      4 * (Q.filter (fun y => g y 0 = g y 1 ∧ g y 0 = g y 2 ∧ g y 0 = g y 3)).card +
        3 * (Q.filter (fun y =>
          ¬(g y 0 = g y 1 ∧ g y 0 = g y 2 ∧ g y 0 = g y 3) ∧ pairCoincidences (g y) = 3)).card ≤
        36) :
    (∑ h : Fin 4, (A.core h).card) ≤ 3042268498 ∧
      (∃ h : Fin 4, (A.core h).card ≤ 760567124) ∧
      ((313174699 : ℝ≥0) / 2 ^ 30) ≤ δ := by
  have hdual := qFiber_dual_price_bound A Q hQ π hπQ hfib roots hd_ord hd_spec H_val hH_nz f heval
  dsimp only at hdual htable
  have hsum_le : (∑ h : Fin 4, (A.core h).card) ≤ 3042268498 := by omega
  have hex_min : ∃ h : Fin 4, (A.core h).card ≤ 760567124 := by
    by_contra hall
    push Not at hall
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    have h3 := hall 3
    have hsum4 : (∑ h : Fin 4, (A.core h).card) =
        (A.core 0).card + (A.core 1).card + (A.core 2).card + (A.core 3).card := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_three]
      rfl
    omega
  obtain ⟨h₀, hh₀⟩ := hex_min
  refine ⟨hsum_le, ⟨h₀, hh₀⟩, ?_⟩
  have hsize := A.core_size h₀
  rw [hn] at hsize
  rw [← NNReal.coe_le_coe] at hsize ⊢
  by_cases hδ1 : (1 : ℝ≥0) ≤ δ
  · have h1 : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ1
    push_cast
    linarith
  · have hδ_le1 : δ ≤ 1 := le_of_not_ge hδ1
    rw [NNReal.coe_mul, NNReal.coe_sub hδ_le1] at hsize
    have hc_le : (((A.core h₀).card + 1 : ℕ) : ℝ) ≤ (760567125 : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hh₀ 1
    push_cast at hsize hc_le ⊢
    linarith

/-- **Universal `q`-Fiber Barrier Against Lowering `313,174,699` (`q ∈ {2, 4, 8}` Excluded Over
All Fields; `q = 32` Strictly Overdetermined).**
For any `2 * r * s = 2 ^ 30` (`1 ≤ s`), degree `d ≤ r - 1`, locator cap `R ≤ (r - d) * s - 2`,
over-budget label count `2 ^ 30 + 1 ≤ L`, and core sizes `∀ h, 760,567,125 ≤ core_h`:
1. `r + 4 * d + 1 ≤ 4 * C_4 + 3 * T` and `r + 1 ≤ 2 * d` (excluding `r ∈ {1, 2}` and `d ≤ r / 2`);
2. Whenever `Odd d`, `r + 3 ≤ 2 * d` — **excluding `q = 8` (`r = 4`) across ALL `d ≤ 3` over EVERY
   finite field!**
3. At `q = 32` (`r = 16`), across EVERY `0 ≤ d ≤ 15`, `9 ≤ d` and the homogeneous linear
   coincidence count `3 * C_4 + 2 * T` exceeds `3 * (d + 1)` by at least `+4`! -/
theorem qFiber_beat_septic_barrier :
    (∀ (r s d R L C4 T E : ℕ),
      2 * r * s = 2 ^ 30 → 1 ≤ s → d + 1 ≤ r → R + 2 ≤ (r - d) * s → 2 ^ 30 + 1 ≤ L →
      4 * 760567125 ≤ E →
      3 * E + 2 * L ≤ 4 * R + s * (16 * r + 4 * C4 + 3 * T) →
      6 * C4 + 3 * T ≤ 6 * d →
      r + 4 * d + 1 ≤ 4 * C4 + 3 * T ∧ r + 1 ≤ 2 * d ∧
        (4 * C4 + 3 * T ≤ 6 * d - 2 → r + 3 ≤ 2 * d)) ∧
    (∀ d : ℕ, d ≤ 3 → ¬(4 + 1 ≤ 2 * d ∧ (Odd d → 4 + 3 ≤ 2 * d))) ∧
    (∀ (d C4 T : ℕ), d ≤ 15 → 16 + 4 * d + 1 ≤ 4 * C4 + 3 * T → 6 * C4 + 3 * T ≤ 6 * d →
      9 ≤ d ∧ 3 * (d + 1) + 4 ≤ 3 * C4 + 2 * T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r s d R L C4 T E hn hs1 hdr hR hL hE hdual hdeg
    obtain ⟨u, rfl⟩ : ∃ u, r = d + u := ⟨r - d, by omega⟩
    have hsub : d + u - d = u := by omega
    rw [hsub] at hR
    have hrs : (d + u) * s = 536870912 := by
      rw [mul_assoc] at hn
      omega
    have key : s * (21 * (d + u)) < s * (16 * d + 20 * u + 4 * C4 + 3 * T) := by
      linarith
    have hlt_coeff : 21 * (d + u) < 16 * d + 20 * u + 4 * C4 + 3 * T :=
      Nat.lt_of_mul_lt_mul_left key
    have h1 : d + u + 4 * d + 1 ≤ 4 * C4 + 3 * T := by omega
    refine ⟨h1, by omega, fun hodd => by omega⟩
  · intro d hd3
    rcases d with _ | _ | _ | _ | d'
    · omega
    · omega
    · omega
    · rintro ⟨_, hodd⟩
      have h7 := hodd ⟨1, rfl⟩
      omega
    · omega
  · intro d C4 T hd15 hreq hdeg
    omega

end QFiberDualPriceBarrier

#print axioms repairedRealizabilityHypothesis_of_dim_eq
#print axioms stack_proper_union_of_hrank
#print axioms bad_card_le_pred_of_coord_pinning
#print axioms finrank_multiCoreGlued_quotient_le
#print axioms multiCore_multiScalar_requires_slack_two
#print axioms nonPairDegenerate_peeled_mcaEvent_cap
#print axioms strip_and_middleSlot_peeled_caps
#print axioms quotient_coincidence_degree_bounds
#print axioms qFiber_dual_price_bound
#print axioms septic_sixteen_fiber_sharp
#print axioms qFiber_beat_septic_barrier

end ArkLib.ProximityGap.Frontier.CarbonSYZM4
