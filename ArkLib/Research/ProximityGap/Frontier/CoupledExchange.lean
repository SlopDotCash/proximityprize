/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.NonfullFamily
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Prod

/-!
# Coupled-pair independent subset counting and BLS direct bounds (`coupled-half-fibres.md`)

Formalizes the "Using the coupled pairs" section of
`docs/research/proximity-gap/coupled-half-fibres.md`, stacked on `NonfullFamily.lean`:

1. **`indep_subsets_E1_double_count`:** pure `Finset` double-counting bound for `E = 1`.
   If at most `252` `J`-subsets inside every `(J + 3)`-subset of `S` fail independence,
   then at least `C(|S|, J) * (C(J + 3, J) - 252) / C(J + 3, J)` `J`-subsets survive.
2. **`kernel_common_roots_le`:** over arbitrary `[Field F]`, if `P ≤ F[X]` has
   `finrank F P = J`, every nonzero `f ∈ P` has degree `< J + E`, and a subspace
   `K ≤ P` has `finrank F K = J - j` (`j < J`), then at most `j + E` distinct points
   of `F` vanish identically on `K` (reusing `finrank_mulPolyLT_le` from `NonfullFamily`).
3. **`ordered_indep_count_eq_choose`:** sequential counting identity for `E ≥ 2`:
   `(∏_{j<J-E} (x - j)) * (∏_{J-E≤j<J} (x - j - E)) / J!`
   equals `C(x, J) * C(x - J, E) / C(x - J + E, E)`.
4. **`bases_E1_linear_lower_bound` & `bases_E_ge_two_linear_lower_bound`:** analytic
   monotonicity `bases(x) ≥ (x - a + 1) * bases(a) > 0` for all `x ≥ a` whenever
   `J ≥ E + 3 + extra` (and `10 ≤ J` for `E = 1`), plus `ordinaryQ_bound_sound`.
5. **Exact BLS witnesses:**
   - `columns_linear_lower_bound_46_50`: extends `NonfullFamily.columns_linear_lower_bound`
     to `46 ≤ i ≤ 50`.
   - `full_46_173_le_cap`, `bls_cap_margin`:
     `fullExactQ 46 173 0 ≤ 127087769625448625860633526064761504594 + 1 < B_BLS`
     and `1000 * (127087769625448625860633526064761504594 + 1) < (1000 - 2 * 82) * B_BLS`.
   - `full_50_177_between`: `99 * B_BLS < fullQ 50 < 100 * B_BLS`.

Note: Formalizes the combinatorial subset-counting theorems, linear lower bounds, and
exact BLS `full(46, 173)` / `full(50, 177)` witnesses from `coupled-half-fibres.md`.
Integrating the BLS exchange triple check (`≤ 8` / `≤ 252`), the `direct(i, d)` sums,
the full `coupled(i, s, d)` DP table for `i = 46..50`, and `RankReview.listAnswer`
remains open.
-/

set_option autoImplicit false

namespace ProximityGap.CoupledExchange

open Polynomial Finset ProximityGap.NonfullFamily
open scoped BigOperators

section SubsetIndependence

/-- Binomial identity `C(x, J + 3) * C(J + 3, J) = C(x, J) * C(x - J, 3)`. -/
lemma choose_mul_choose_three {x J : ℕ} (hx : J + 3 ≤ x) :
    Nat.choose x (J + 3) * Nat.choose (J + 3) J =
      Nat.choose x J * Nat.choose (x - J) 3 := by
  have hpos : 0 < J.factorial * (3 : ℕ).factorial * (x - (J + 3)).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 := Nat.choose_mul_factorial_mul_factorial hx
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : J ≤ J + 3)
  have h3 := Nat.choose_mul_factorial_mul_factorial (by omega : J ≤ x)
  have h4 := Nat.choose_mul_factorial_mul_factorial (by omega : 3 ≤ x - J)
  rw [show J + 3 - J = 3 by omega] at h2
  rw [show x - J - 3 = x - (J + 3) by omega] at h4
  calc Nat.choose x (J + 3) * Nat.choose (J + 3) J *
        (J.factorial * (3 : ℕ).factorial * (x - (J + 3)).factorial)
      = Nat.choose x (J + 3) *
          (Nat.choose (J + 3) J * J.factorial * (3 : ℕ).factorial) *
          (x - (J + 3)).factorial := by ring
    _ = Nat.choose x (J + 3) * (J + 3).factorial * (x - (J + 3)).factorial := by rw [h2]
    _ = x.factorial := h1
    _ = Nat.choose x J * J.factorial * (x - J).factorial := h3.symm
    _ = Nat.choose x J * J.factorial *
          (Nat.choose (x - J) 3 * (3 : ℕ).factorial * (x - (J + 3)).factorial) := by
        rw [← h4]
    _ = Nat.choose x J * Nat.choose (x - J) 3 *
          (J.factorial * (3 : ℕ).factorial * (x - (J + 3)).factorial) := by ring

/-- **Double-counting independence bound for `E = 1`:**
if at most `252` `J`-subsets inside every `(J + 3)`-subset of `S` belong to `bad`,
then `bad.card * C(J + 3, J) ≤ 252 * C(|S|, J)`, and the surviving `J`-subsets satisfy
`good.card ≥ C(|S|, J) * (C(J + 3, J) - 252) / C(J + 3, J)`. -/
theorem indep_subsets_E1_double_count {α : Type*} [DecidableEq α]
    (S : Finset α) (J : ℕ) (hsize : J + 3 ≤ S.card)
    (bad : Finset (Finset α)) (hbad : bad ⊆ S.powersetCard J)
    (hcap : ∀ T ∈ S.powersetCard (J + 3), (bad.filter (fun A => A ⊆ T)).card ≤ 252) :
    bad.card * Nat.choose (J + 3) J ≤ 252 * Nat.choose S.card J ∧
    (Nat.choose S.card J : ℚ) *
        (((Nat.choose (J + 3) J : ℚ) - 252) / (Nat.choose (J + 3) J : ℚ)) ≤
      ((S.powersetCard J \ bad).card : ℚ) := by
  let P := (bad.product (S.powersetCard (J + 3))).filter (fun p => p.1 ⊆ p.2)
  have hlhs : P.card = bad.card * Nat.choose (S.card - J) 3 := by
    have hsum : P.card = ∑ A ∈ bad, ((S.powersetCard (J + 3)).filter (fun T => A ⊆ T)).card := by
      rw [show P = bad.biUnion (fun A =>
          ((S.powersetCard (J + 3)).filter (fun T => A ⊆ T)).image (fun T => (A, T))) by
        ext ⟨A, T⟩; simp [P]; tauto]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun A _ => ?_
        exact Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
      · intro A₁ _ A₂ _ hne
        refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
        simp only [Finset.mem_image] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1
        obtain ⟨_, _, heq⟩ := hp2
        exact hne (Prod.mk.inj heq).1.symm
    rw [hsum]
    have hconst : ∀ A ∈ bad,
        ((S.powersetCard (J + 3)).filter (fun T => A ⊆ T)).card = Nat.choose (S.card - J) 3 := by
      intro A hA
      have hAS : A ⊆ S ∧ A.card = J := Finset.mem_powersetCard.mp (hbad hA)
      have hbij : ((S \ A).powersetCard 3).image (fun B => A ∪ B) =
          (S.powersetCard (J + 3)).filter (fun T => A ⊆ T) := by
        ext T; constructor
        · rintro hT
          obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hT
          obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.mp hB
          have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun a ha hb =>
            (Finset.mem_sdiff.mp (hBsub hb)).2 ha
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
            Finset.subset_union_left⟩
          · exact Finset.union_subset hAS.1 (hBsub.trans Finset.sdiff_subset)
          · rw [Finset.card_union_of_disjoint hdisj, hAS.2, hBcard]
        · rintro hT
          obtain ⟨hTS, hAT⟩ := Finset.mem_filter.mp hT
          obtain ⟨hTSsub, hTcard⟩ := Finset.mem_powersetCard.mp hTS
          refine Finset.mem_image.mpr ⟨T \ A, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
            Finset.union_sdiff_of_subset hAT⟩
          · exact Finset.sdiff_subset_sdiff hTSsub Subset.rfl
          · rw [Finset.card_sdiff_of_subset hAT, hTcard, hAS.2]; omega
      rw [← hbij, Finset.card_image_of_injOn]
      · rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hAS.1, hAS.2]
      · intro B₁ hB₁ B₂ hB₂ heq
        dsimp only at heq
        have hd1 : Disjoint A B₁ := Finset.disjoint_left.mpr fun a ha hb =>
          (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hB₁).1 hb)).2 ha
        have hd2 : Disjoint A B₂ := Finset.disjoint_left.mpr fun a ha hb =>
          (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hB₂).1 hb)).2 ha
        calc B₁ = (A ∪ B₁) \ A := (Finset.union_sdiff_cancel_left hd1).symm
          _ = (A ∪ B₂) \ A := by rw [heq]
          _ = B₂ := Finset.union_sdiff_cancel_left hd2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hrhs : P.card ≤ 252 * Nat.choose S.card (J + 3) := by
    have hsum : P.card = ∑ T ∈ S.powersetCard (J + 3), (bad.filter (fun A => A ⊆ T)).card := by
      rw [show P = (S.powersetCard (J + 3)).biUnion (fun T =>
          (bad.filter (fun A => A ⊆ T)).image (fun A => (A, T))) by
        ext ⟨A, T⟩; simp [P]; tauto]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun T _ => ?_
        exact Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
      · intro T₁ _ T₂ _ hne
        refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
        simp only [Finset.mem_image] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1
        obtain ⟨_, _, heq⟩ := hp2
        exact hne (Prod.mk.inj heq).2.symm
    rw [hsum]
    calc ∑ T ∈ S.powersetCard (J + 3), (bad.filter (fun A => A ⊆ T)).card
        ≤ ∑ _ ∈ S.powersetCard (J + 3), 252 := Finset.sum_le_sum hcap
      _ = (S.powersetCard (J + 3)).card * 252 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 252 * Nat.choose S.card (J + 3) := by rw [Finset.card_powersetCard, mul_comm]
  have hmul_pos : 0 < Nat.choose (S.card - J) 3 := Nat.choose_pos (by omega)
  have hbound_nat : bad.card * Nat.choose (J + 3) J ≤ 252 * Nat.choose S.card J := by
    refine Nat.le_of_mul_le_mul_right ?_ hmul_pos
    calc bad.card * Nat.choose (J + 3) J * Nat.choose (S.card - J) 3
        = (bad.card * Nat.choose (S.card - J) 3) * Nat.choose (J + 3) J := by ring
      _ ≤ (252 * Nat.choose S.card (J + 3)) * Nat.choose (J + 3) J :=
          Nat.mul_le_mul_right _ (hlhs ▸ hrhs)
      _ = 252 * (Nat.choose S.card (J + 3) * Nat.choose (J + 3) J) := by ring
      _ = 252 * (Nat.choose S.card J * Nat.choose (S.card - J) 3) := by
          rw [choose_mul_choose_three hsize]
      _ = 252 * Nat.choose S.card J * Nat.choose (S.card - J) 3 := by ring
  refine ⟨hbound_nat, ?_⟩
  have hcard_good : (S.powersetCard J \ bad).card = Nat.choose S.card J - bad.card := by
    rw [Finset.card_sdiff_of_subset hbad, Finset.card_powersetCard]
  have hbad_le : bad.card ≤ Nat.choose S.card J := by
    simpa [Finset.card_powersetCard] using Finset.card_le_card hbad
  have hc_pos : (0 : ℚ) < (Nat.choose (J + 3) J : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : J ≤ J + 3)
  rw [hcard_good, Nat.cast_sub hbad_le]
  have hq : (bad.card : ℚ) * (Nat.choose (J + 3) J : ℚ) ≤ 252 * (Nat.choose S.card J : ℚ) := by
    exact_mod_cast hbound_nat
  have hdiv : (bad.card : ℚ) ≤
      252 * (Nat.choose S.card J : ℚ) / (Nat.choose (J + 3) J : ℚ) :=
    (le_div_iff₀ hc_pos).mpr hq
  have hrew : (Nat.choose S.card J : ℚ) *
      (((Nat.choose (J + 3) J : ℚ) - 252) / (Nat.choose (J + 3) J : ℚ)) =
      (Nat.choose S.card J : ℚ) -
        252 * (Nat.choose S.card J : ℚ) / (Nat.choose (J + 3) J : ℚ) := by
    field_simp [hc_pos.ne']
  linarith

private lemma prod_X_sub_C_dvd_of_eval_zero {F : Type*} [Field F]
    (R : Finset F) (f : F[X]) (hvan : ∀ α ∈ R, f.eval α = 0) :
    (∏ α ∈ R, (X - C α)) ∣ f := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_dvd : (X - C a) ∣ f :=
      Polynomial.dvd_iff_isRoot.mpr (hvan a (Finset.mem_insert_self a s))
    have hs_dvd : (∏ α ∈ s, (X - C α)) ∣ f :=
      ih fun α hα => hvan α (Finset.mem_insert_of_mem hα)
    have hcop : IsCoprime (X - C a) (∏ α ∈ s, (X - C α)) := by
      refine IsCoprime.prod_right fun b hb => ?_
      have hne : b - a ≠ 0 := sub_ne_zero.mpr (fun heq => ha (heq ▸ hb))
      refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
      calc C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b)
          = C (b - a)⁻¹ * (C b - C a) := by ring
        _ = C (b - a)⁻¹ * C (b - a) := by rw [← map_sub]
        _ = C ((b - a)⁻¹ * (b - a)) := (map_mul _ _ _).symm
        _ = C 1 := by rw [inv_mul_cancel₀ hne]
        _ = 1 := map_one C
    exact hcop.mul_dvd ha_dvd hs_dvd

/-- **Kernel common-roots bound** from `coupled-half-fibres.md`:
if `K ≤ P ≤ F[X]` has `finrank F K = J - j` (`j < J`), every `f ∈ P` has degree
`< J + E`, and `R : Finset F` vanishes on all of `K`, then `R.card ≤ j + E`. -/
theorem kernel_common_roots_le {F : Type*} [Field F]
    {J E j : ℕ} (hj : j < J)
    (P K : Submodule F F[X]) [FiniteDimensional F P]
    (hK_le : K ≤ P)
    (hdeg : ∀ f ∈ P, f = 0 ∨ f.natDegree < J + E)
    (hK_dim : Module.finrank F K = J - j)
    (R : Finset F) (hvan : ∀ α ∈ R, ∀ f ∈ K, f.eval α = 0) :
    R.card ≤ j + E := by
  classical
  have hK_fin : FiniteDimensional F K := Submodule.finiteDimensional_of_le hK_le
  have hne : ∃ f ∈ K, f ≠ 0 := by
    by_contra h
    push Not at h
    have hbot : K = ⊥ := (Submodule.eq_bot_iff K).mpr h
    rw [hbot, finrank_bot] at hK_dim
    omega
  obtain ⟨f₀, hf₀K, hf₀ne⟩ := hne
  let G : F[X] := ∏ α ∈ R, (X - C α)
  have hG_ne : G ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun α _ => Polynomial.X_sub_C_ne_zero α
  have hG_deg : G.natDegree = R.card := by
    rw [Polynomial.natDegree_prod _ _ fun α _ => Polynomial.X_sub_C_ne_zero α]
    simp
  have hR_lt : R.card < J + E := by
    obtain ⟨q, hfq⟩ := prod_X_sub_C_dvd_of_eval_zero R f₀ (fun α hα => hvan α hα f₀ hf₀K)
    have hq_ne : q ≠ 0 := fun hq => hf₀ne (by simp [hfq, hq])
    have hdeg_f₀ : f₀.natDegree < J + E := (hdeg f₀ (hK_le hf₀K)).resolve_left hf₀ne
    have hdm : f₀.natDegree = G.natDegree + q.natDegree := by
      rw [hfq, Polynomial.natDegree_mul hG_ne hq_ne]
    omega
  have hK_sub : K ≤ mulPolyLT G (J + E - R.card) := by
    intro f hfK
    obtain ⟨q, hfq⟩ := prod_X_sub_C_dvd_of_eval_zero R f (fun α hα => hvan α hα f hfK)
    refine ⟨q, ?_, hfq⟩
    by_cases hq : q = 0
    · exact Or.inl hq
    right
    have hf_ne : f ≠ 0 := fun hf0 => hq ((mul_eq_zero.mp (hf0 ▸ hfq).symm).resolve_left hG_ne)
    have hdeg_f : f.natDegree < J + E := (hdeg f (hK_le hfK)).resolve_left hf_ne
    have hdm : f.natDegree = G.natDegree + q.natDegree := by
      rw [hfq, Polynomial.natDegree_mul hG_ne hq]
    omega
  have : Module.Finite F ↥(mulPolyLT G (J + E - R.card)) := by
    have : FiniteDimensional F ↥(mulPolyLT G (J + E - R.card)) := by
      let f : polyLT (F := F) (J + E - R.card) →ₗ[F] F[X] :=
        { toFun := fun p => G * p.1
          map_add' := fun p q => mul_add G p.1 q.1
          map_smul' := fun c p => mul_smul_comm c G p.1 }
      have hrange : LinearMap.range f = mulPolyLT G (J + E - R.card) := by
        ext x; constructor
        · rintro ⟨p, rfl⟩; exact ⟨p.1, p.2, rfl⟩
        · rintro ⟨p, hp, rfl⟩; exact ⟨⟨p, hp⟩, rfl⟩
      rw [← hrange]
      have : Module.Finite F ↥(polyLT (F := F) (J + E - R.card)) := by
        have hfin : Module.finrank F ↥(polyLT (F := F) (J + E - R.card)) = J + E - R.card :=
          finrank_polyLT (J + E - R.card)
        by_cases hz : J + E - R.card = 0
        · omega
        · exact Module.finite_of_finrank_pos (by omega)
      exact Module.Finite.range f
    infer_instance
  have hle := (Submodule.finrank_mono hK_sub).trans
    (finrank_mulPolyLT_le hG_ne (J + E - R.card))
  omega

private lemma prod_sub_eq_descFactorial (m k : ℕ) :
    ∏ j ∈ Finset.range k, (m - j) = m.descFactorial k := by
  induction k with
  | zero => simp
  | succ k' ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, mul_comm]

private lemma prod_Ico_sub_eq_descFactorial {m a b : ℕ} (hab : a ≤ b) :
    ∏ j ∈ Finset.Ico a b, (m - j) = (m - a).descFactorial (b - a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hbij : ∏ j ∈ Finset.Ico a (a + k), (m - j) = ∏ r ∈ Finset.range k, (m - a - r) := by
    refine Finset.prod_nbij' (fun j => j - a) (fun r => a + r) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
    · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Ico]; omega
    · intro j hj; rw [Finset.mem_Ico] at hj; omega
    · intro r _; omega
    · intro j hj; rw [Finset.mem_Ico] at hj; omega
  rw [hbij, show a + k - a = k by omega, prod_sub_eq_descFactorial]

private lemma descFact_mul_fact_sub {m k : ℕ} (h : k ≤ m) :
    m.descFactorial k * (m - k).factorial = m.factorial := by
  induction k with
  | zero => simp
  | succ k' ih =>
    rw [Nat.descFactorial_succ]
    have hf : (m - k').factorial = (m - k') * (m - (k' + 1)).factorial := by
      rw [show m - k' = (m - (k' + 1)) + 1 by omega, Nat.factorial_succ,
        show m - (k' + 1) + 1 = m - k' by omega]
    calc (m - k') * m.descFactorial k' * (m - (k' + 1)).factorial
        = m.descFactorial k' * ((m - k') * (m - (k' + 1)).factorial) := by ring
      _ = m.descFactorial k' * (m - k').factorial := by rw [← hf]
      _ = m.factorial := ih (by omega)

/-- Exact algebraic identity for `E ≥ 2` sequential independence counting:
`(∏_{j < J - E} (x - j)) * (∏_{J - E ≤ j < J} (x - j - E)) / J!
 = C(x, J) * C(x - J, E) / C(x - J + E, E)`. -/
theorem ordered_indep_count_eq_choose {x J E : ℕ} (hEJ : E ≤ J) (hJx : J + E ≤ x) :
    (((∏ j ∈ Finset.range (J - E), (x - j)) *
        (∏ j ∈ Finset.Ico (J - E) J, (x - j - E)) : ℕ) : ℚ) / (J.factorial : ℚ) =
      ((Nat.choose x J * Nat.choose (x - J) E : ℕ) : ℚ) /
        (Nat.choose (x - J + E) E : ℚ) := by
  have hp1 : ∏ j ∈ Finset.range (J - E), (x - j) = x.descFactorial (J - E) :=
    prod_sub_eq_descFactorial x (J - E)
  have hp2 : ∏ j ∈ Finset.Ico (J - E) J, (x - j - E) = (x - J).descFactorial E := by
    have hrew : ∀ j ∈ Finset.Ico (J - E) J, x - j - E = (x - E) - j := fun _ _ => by omega
    rw [Finset.prod_congr rfl hrew, prod_Ico_sub_eq_descFactorial (by omega : J - E ≤ J),
      show x - E - (J - E) = x - J by omega, show J - (J - E) = E by omega]
  have hnat : (∏ j ∈ Finset.range (J - E), (x - j)) *
        (∏ j ∈ Finset.Ico (J - E) J, (x - j - E)) * Nat.choose (x - J + E) E =
      Nat.choose x J * Nat.choose (x - J) E * J.factorial := by
    rw [hp1, hp2]
    have hpos : 0 < (x - J).factorial * (x - J - E).factorial * E.factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hd1 : x.descFactorial (J - E) * (x - J + E).factorial = x.factorial := by
      have := descFact_mul_fact_sub (by omega : J - E ≤ x)
      rwa [show x - (J - E) = x - J + E by omega] at this
    have hd2 : (x - J).descFactorial E * (x - J - E).factorial = (x - J).factorial :=
      descFact_mul_fact_sub (by omega : E ≤ x - J)
    have hc1 := Nat.choose_mul_factorial_mul_factorial (by omega : E ≤ x - J + E)
    rw [show x - J + E - E = x - J by omega] at hc1
    have hc2 := Nat.choose_mul_factorial_mul_factorial (by omega : J ≤ x)
    have hc3 := Nat.choose_mul_factorial_mul_factorial (by omega : E ≤ x - J)
    calc x.descFactorial (J - E) * (x - J).descFactorial E * Nat.choose (x - J + E) E *
            ((x - J).factorial * (x - J - E).factorial * E.factorial)
        = x.descFactorial (J - E) *
            (Nat.choose (x - J + E) E * E.factorial * (x - J).factorial) *
            ((x - J).descFactorial E * (x - J - E).factorial) := by ring
      _ = x.descFactorial (J - E) * (x - J + E).factorial * (x - J).factorial := by
          rw [hc1, hd2]
      _ = x.factorial * (x - J).factorial := by rw [hd1]
      _ = (Nat.choose x J * J.factorial * (x - J).factorial) *
            (Nat.choose (x - J) E * E.factorial * (x - J - E).factorial) := by
          rw [hc2, hc3]
      _ = Nat.choose x J * Nat.choose (x - J) E * J.factorial *
            ((x - J).factorial * (x - J - E).factorial * E.factorial) := by ring
  have hd1 : (J.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos J).ne'
  have hd2 : (Nat.choose (x - J + E) E : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : E ≤ x - J + E)).ne'
  rw [div_eq_div_iff hd1 hd2]
  exact_mod_cast hnat

end SubsetIndependence

section LinearLowerBounds

/-- Exact `bases(J, E, x)` denominator count from `coupled-half-fibres.md`. -/
def basesQ (J E x : ℕ) : ℚ :=
  if E = 1 then
    (Nat.choose x J : ℚ) * ((Nat.choose (J + 3) J : ℚ) - 252) /
      (Nat.choose (J + 3) J : ℚ)
  else
    (Nat.choose x J : ℚ) * (Nat.choose (x - J) E : ℚ) /
      (Nat.choose (x - J + E) E : ℚ)

/-- Linear lower bound for `E = 1`: `C(x, J) ≥ (x - a + 1) * C(a, J)` for all `x ≥ a`
whenever `a = J + 3 + extra` and `J ≥ 4 + extra`. -/
theorem choose_linear_lower_bound_E1 {J extra x : ℕ}
    (hJ : 4 + extra ≤ J) (hx : J + 3 + extra ≤ x) :
    (x - (J + 3 + extra) + 1) * Nat.choose (J + 3 + extra) J ≤ Nat.choose x J := by
  set a := J + 3 + extra
  have hstep : Nat.choose a J ≤ Nat.choose a (J - 1) := by
    have hmul := Nat.choose_succ_right_eq a (J - 1)
    rw [show J - 1 + 1 = J by omega] at hmul
    refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < J)
    rw [hmul]
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hx
  induction m with
  | zero => simp
  | succ m' ih =>
    have hadd : Nat.choose (a + m' + 1) J =
        Nat.choose (a + m') (J - 1) + Nat.choose (a + m') J := by
      simpa [Nat.succ_eq_add_one, show J - 1 + 1 = J by omega] using
        Nat.choose_succ_succ (a + m') (J - 1)
    have hmono : Nat.choose a J ≤ Nat.choose (a + m') (J - 1) :=
      hstep.trans (Nat.choose_le_choose (J - 1) (by omega))
    rw [show a + (m' + 1) - a + 1 = (a + m' - a + 1) + 1 by omega, Nat.add_mul, one_mul,
      show a + (m' + 1) = a + m' + 1 by omega, hadd]
    exact Nat.add_le_add (ih (by omega)) hmono |>.trans_eq (add_comm _ _)

/-- Positivity and linear lower bound for `E = 1`: `0 < basesQ J 1 a` and
`(x - a + 1) * basesQ J 1 a ≤ basesQ J 1 x` for all `x ≥ a = J + 3 + extra`,
whenever `10 ≤ J` (so `C(J + 3, J) ≥ C(13, 3) = 286 > 252`) and `4 + extra ≤ J`. -/
theorem bases_E1_linear_lower_bound {J extra x : ℕ}
    (hJ10 : 10 ≤ J) (hJ : 4 + extra ≤ J) (hx : J + 3 + extra ≤ x) :
    0 < basesQ J 1 (J + 3 + extra) ∧
    ((x - (J + 3 + extra) + 1 : ℕ) : ℚ) * basesQ J 1 (J + 3 + extra) ≤ basesQ J 1 x := by
  have hc3 : 252 < Nat.choose (J + 3) J := by
    have hsym : Nat.choose (J + 3) J = Nat.choose (J + 3) 3 := by
      rw [← Nat.choose_symm (by omega : J ≤ J + 3)]; congr 1; omega
    have hge : Nat.choose 13 3 ≤ Nat.choose (J + 3) 3 := Nat.choose_le_choose 3 (by omega)
    have h13 : Nat.choose 13 3 = 286 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
    omega
  have hc_pos : (0 : ℚ) < (Nat.choose (J + 3) J : ℚ) := by
    exact_mod_cast (by omega : 0 < Nat.choose (J + 3) J)
  have hfac_pos : (0 : ℚ) < ((Nat.choose (J + 3) J : ℚ) - 252) / (Nat.choose (J + 3) J : ℚ) :=
    div_pos (sub_pos.mpr (by exact_mod_cast hc3)) hc_pos
  have ha_pos : (0 : ℚ) < (Nat.choose (J + 3 + extra) J : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : J ≤ J + 3 + extra)
  have hpos_b : 0 < basesQ J 1 (J + 3 + extra) := by
    unfold basesQ; rw [ite_eq_left rfl, mul_div_assoc]
    exact mul_pos ha_pos hfac_pos
  have hlin : ((x - (J + 3 + extra) + 1 : ℕ) : ℚ) * (Nat.choose (J + 3 + extra) J : ℚ) ≤
      (Nat.choose x J : ℚ) := by
    exact_mod_cast choose_linear_lower_bound_E1 hJ hx
  refine ⟨hpos_b, ?_⟩
  unfold basesQ; rw [ite_eq_left rfl, ite_eq_left rfl, mul_div_assoc, mul_div_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hlin hfac_pos.le

/-- Analytic step ratio for `E ≥ 2`: for all `x ≥ a = J + E + 2 + extra` and
`J ≥ E + 3 + extra`, `(x + 1) * (x - J + 1) * (x - a + 1) ≥ (x - a + 2) * ((x - J + 1)^2 - E^2)`. -/
lemma bases_E_ge_two_step_ratio {J E extra x : ℕ}
    (hJ : E + 3 + extra ≤ J) (hx : J + E + 2 + extra ≤ x) :
    (x - (J + E + 2 + extra) + 2) * ((x - J + 1) * (x - J + 1) - E * E) ≤
      (x + 1) * (x - J + 1) * (x - (J + E + 2 + extra) + 1) := by
  set u := x - J + 1
  set v := x - (J + E + 2 + extra) + 1
  have hu_eq : u = v + (E + 2 + extra) := by omega
  have hv_ge : 1 ≤ v := by omega
  have hx_eq : x + 1 = u + J := by omega
  have hE_le : E ≤ u := by omega
  zify [show E * E ≤ u * u from Nat.mul_le_mul hE_le hE_le]
  have hvJ : (v : ℤ) * ((J : ℤ) - 1) ≥ (E : ℤ) + 2 + (extra : ℤ) := by
    have h1 : (J : ℤ) - 1 ≥ (E : ℤ) + 2 + (extra : ℤ) := by omega
    have h2 : (1 : ℤ) ≤ (v : ℤ) := by omega
    nlinarith
  have hdiff : ((x : ℤ) + 1) * (u : ℤ) * (v : ℤ) -
      ((v : ℤ) + 1) * ((u : ℤ) * (u : ℤ) - (E : ℤ) * (E : ℤ)) =
      ((v : ℤ) + 1) * ((E : ℤ) * (E : ℤ)) +
        (u : ℤ) * ((v : ℤ) * ((J : ℤ) - 1) - ((E : ℤ) + 2 + (extra : ℤ))) := by
    have hx' : (x : ℤ) + 1 = (u : ℤ) + (J : ℤ) := by omega
    have hu' : (u : ℤ) = (v : ℤ) + ((E : ℤ) + 2 + (extra : ℤ)) := by omega
    rw [hx']; nlinarith
  have hnn : 0 ≤ ((v : ℤ) + 1) * ((E : ℤ) * (E : ℤ)) +
      (u : ℤ) * ((v : ℤ) * ((J : ℤ) - 1) - ((E : ℤ) + 2 + (extra : ℤ))) := by
    have h1 : 0 ≤ ((v : ℤ) + 1) * ((E : ℤ) * (E : ℤ)) := by positivity
    have h2 : 0 ≤ (u : ℤ) * ((v : ℤ) * ((J : ℤ) - 1) - ((E : ℤ) + 2 + (extra : ℤ))) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have hcast_v : ((x - (J + E + 2 + extra) : ℕ) : ℤ) + 2 = (v : ℤ) + 1 := by omega
  rw [hcast_v]; linarith

/-- Exact `basesQ` recurrence for `E ≥ 2`:
`basesQ J E (x + 1) * ((x - J + 1)^2 - E^2) = basesQ J E x * (x + 1) * (x - J + 1)`. -/
lemma bases_E_ge_two_step_eq {J E x : ℕ} (hE : 2 ≤ E) (hJx : J + E ≤ x) :
    basesQ J E (x + 1) * (((x - J + 1) * (x - J + 1) - E * E : ℕ) : ℚ) =
      basesQ J E x * (((x + 1) * (x - J + 1) : ℕ) : ℚ) := by
  unfold basesQ
  have hne : ¬E = 1 := by omega
  rw [ite_eq_right hne, ite_eq_right hne]
  have hc1 : Nat.choose (x + 1) J * (x - J + 1) = Nat.choose x J * (x + 1) := by
    have hpos : 0 < J.factorial * (x - J).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    have ha := Nat.choose_mul_factorial_mul_factorial (by omega : J ≤ x + 1)
    have hb := Nat.choose_mul_factorial_mul_factorial (by omega : J ≤ x)
    have hf : (x + 1 - J).factorial = (x - J + 1) * (x - J).factorial := by
      rw [show x + 1 - J = (x - J) + 1 by omega, Nat.factorial_succ]
    calc Nat.choose (x + 1) J * (x - J + 1) * (J.factorial * (x - J).factorial)
        = Nat.choose (x + 1) J * J.factorial * ((x - J + 1) * (x - J).factorial) := by ring
      _ = Nat.choose (x + 1) J * J.factorial * (x + 1 - J).factorial := by rw [← hf]
      _ = (x + 1).factorial := ha
      _ = (x + 1) * x.factorial := Nat.factorial_succ x
      _ = (x + 1) * (Nat.choose x J * J.factorial * (x - J).factorial) := by rw [← hb]
      _ = Nat.choose x J * (x + 1) * (J.factorial * (x - J).factorial) := by ring
  have hc2 : Nat.choose (x + 1 - J) E * (x - J + 1 - E) =
      Nat.choose (x - J) E * (x - J + 1) := by
    have hpos : 0 < E.factorial * (x - J - E).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    have ha := Nat.choose_mul_factorial_mul_factorial (by omega : E ≤ x + 1 - J)
    have hb := Nat.choose_mul_factorial_mul_factorial (by omega : E ≤ x - J)
    have hf : (x + 1 - J - E).factorial = (x - J + 1 - E) * (x - J - E).factorial := by
      rw [show x + 1 - J - E = (x - J - E) + 1 by omega, Nat.factorial_succ,
        show x - J - E + 1 = x - J + 1 - E by omega]
    calc Nat.choose (x + 1 - J) E * (x - J + 1 - E) * (E.factorial * (x - J - E).factorial)
        = Nat.choose (x + 1 - J) E * E.factorial *
            ((x - J + 1 - E) * (x - J - E).factorial) := by ring
      _ = Nat.choose (x + 1 - J) E * E.factorial * (x + 1 - J - E).factorial := by rw [← hf]
      _ = (x + 1 - J).factorial := ha
      _ = (x - J + 1) * (x - J).factorial := by
          rw [show x + 1 - J = (x - J) + 1 by omega, Nat.factorial_succ]
      _ = (x - J + 1) * (Nat.choose (x - J) E * E.factorial * (x - J - E).factorial) := by
          rw [← hb]
      _ = Nat.choose (x - J) E * (x - J + 1) * (E.factorial * (x - J - E).factorial) := by ring
  have hc3 : Nat.choose (x + 1 - J + E) E * (x - J + 1) =
      Nat.choose (x - J + E) E * (x - J + 1 + E) := by
    have hpos : 0 < E.factorial * (x - J).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    have ha := Nat.choose_mul_factorial_mul_factorial (by omega : E ≤ x + 1 - J + E)
    have hb := Nat.choose_mul_factorial_mul_factorial (by omega : E ≤ x - J + E)
    rw [show x + 1 - J + E - E = x - J + 1 by omega] at ha
    rw [show x - J + E - E = x - J by omega] at hb
    have hf : (x - J + 1).factorial = (x - J + 1) * (x - J).factorial := Nat.factorial_succ _
    calc Nat.choose (x + 1 - J + E) E * (x - J + 1) * (E.factorial * (x - J).factorial)
        = Nat.choose (x + 1 - J + E) E * E.factorial * ((x - J + 1) * (x - J).factorial) := by ring
      _ = Nat.choose (x + 1 - J + E) E * E.factorial * (x - J + 1).factorial := by rw [← hf]
      _ = (x + 1 - J + E).factorial := ha
      _ = (x - J + 1 + E) * (x - J + E).factorial := by
          rw [show x + 1 - J + E = (x - J + E) + 1 by omega, Nat.factorial_succ,
            show x - J + E + 1 = x - J + 1 + E by omega]
      _ = (x - J + 1 + E) * (Nat.choose (x - J + E) E * E.factorial * (x - J).factorial) := by
          rw [← hb]
      _ = Nat.choose (x - J + E) E * (x - J + 1 + E) * (E.factorial * (x - J).factorial) := by ring
  have hsq : (x - J + 1) * (x - J + 1) - E * E = (x - J + 1 - E) * (x - J + 1 + E) := by
    zify [show E * E ≤ (x - J + 1) * (x - J + 1) from
      Nat.mul_le_mul (by omega) (by omega), show E ≤ x - J + 1 by omega]
    ring
  have hd1 : (Nat.choose (x + 1 - J + E) E : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : E ≤ x + 1 - J + E)).ne'
  have hd2 : (Nat.choose (x - J + E) E : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : E ≤ x - J + E)).ne'
  have hu : ((x - J + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [hsq]
  field_simp [hd1, hd2]
  have q1 : (Nat.choose (x + 1) J : ℚ) * ((x - J + 1 : ℕ) : ℚ) =
      (Nat.choose x J : ℚ) * ((x + 1 : ℕ) : ℚ) := by exact_mod_cast hc1
  have q2 : (Nat.choose (x + 1 - J) E : ℚ) * ((x - J + 1 - E : ℕ) : ℚ) =
      (Nat.choose (x - J) E : ℚ) * ((x - J + 1 : ℕ) : ℚ) := by exact_mod_cast hc2
  have q3 : (Nat.choose (x + 1 - J + E) E : ℚ) * ((x - J + 1 : ℕ) : ℚ) =
      (Nat.choose (x - J + E) E : ℚ) * ((x - J + 1 + E : ℕ) : ℚ) := by exact_mod_cast hc3
  apply mul_right_cancel₀ hu
  rw [Nat.cast_mul, Nat.cast_mul]
  calc (Nat.choose (x + 1) J : ℚ) * (Nat.choose (x + 1 - J) E : ℚ) *
          (((x - J + 1 - E : ℕ) : ℚ) * ((x - J + 1 + E : ℕ) : ℚ)) *
          (Nat.choose (x - J + E) E : ℚ) * ((x - J + 1 : ℕ) : ℚ)
      = ((Nat.choose (x + 1) J : ℚ) * ((x - J + 1 : ℕ) : ℚ)) *
          ((Nat.choose (x + 1 - J) E : ℚ) * ((x - J + 1 - E : ℕ) : ℚ)) *
          ((Nat.choose (x - J + E) E : ℚ) * ((x - J + 1 + E : ℕ) : ℚ)) := by ring
    _ = ((Nat.choose x J : ℚ) * ((x + 1 : ℕ) : ℚ)) *
          ((Nat.choose (x - J) E : ℚ) * ((x - J + 1 : ℕ) : ℚ)) *
          ((Nat.choose (x + 1 - J + E) E : ℚ) * ((x - J + 1 : ℕ) : ℚ)) := by
        rw [q1, q2, ← q3]
    _ = (Nat.choose (x + 1 - J + E) E : ℚ) *
          (Nat.choose x J : ℚ) * (Nat.choose (x - J) E : ℚ) *
          (((x + 1 : ℕ) : ℚ) * ((x - J + 1 : ℕ) : ℚ)) * ((x - J + 1 : ℕ) : ℚ) := by ring

/-- Positivity and linear lower bound for `E ≥ 2`:
`0 < basesQ J E a` and `(x - a + 1) * basesQ J E a ≤ basesQ J E x` for all `x ≥ a`. -/
theorem bases_E_ge_two_linear_lower_bound {J E extra x : ℕ}
    (hE : 2 ≤ E) (hJ : E + 3 + extra ≤ J) (hx : J + E + 2 + extra ≤ x) :
    0 < basesQ J E (J + E + 2 + extra) ∧
    ((x - (J + E + 2 + extra) + 1 : ℕ) : ℚ) * basesQ J E (J + E + 2 + extra) ≤
      basesQ J E x := by
  set a := J + E + 2 + extra
  have hpos_a : 0 < basesQ J E a := by
    unfold basesQ; rw [ite_eq_right (by omega : ¬E = 1)]
    refine div_pos (mul_pos ?_ ?_) ?_
    · exact_mod_cast Nat.choose_pos (by omega : J ≤ a)
    · exact_mod_cast Nat.choose_pos (by omega : E ≤ a - J)
    · exact_mod_cast Nat.choose_pos (by omega : E ≤ a - J + E)
  refine ⟨hpos_a, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hx
  induction m with
  | zero => simp
  | succ m' ih =>
    set y := a + m'
    have hstep_eq := bases_E_ge_two_step_eq hE (by omega : J + E ≤ y)
    have hrat := bases_E_ge_two_step_ratio hJ (by omega : a ≤ y)
    have hden_pos : (0 : ℚ) < (((y - J + 1) * (y - J + 1) - E * E : ℕ) : ℚ) := by
      have hlt : E * E < (y - J + 1) * (y - J + 1) :=
        Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
      exact_mod_cast Nat.sub_pos_of_lt hlt
    have hge : ((y - a + 2 : ℕ) : ℚ) * basesQ J E y ≤
        ((y - a + 1 : ℕ) : ℚ) * basesQ J E (y + 1) := by
      refine le_of_mul_le_mul_right ?_ hden_pos
      calc ((y - a + 2 : ℕ) : ℚ) * basesQ J E y *
              (((y - J + 1) * (y - J + 1) - E * E : ℕ) : ℚ)
          = basesQ J E y *
              (((y - a + 2) * ((y - J + 1) * (y - J + 1) - E * E) : ℕ) : ℚ) := by
            push_cast; ring
        _ ≤ basesQ J E y *
              (((y + 1) * (y - J + 1) * (y - a + 1) : ℕ) : ℚ) := by
            refine mul_le_mul_of_nonneg_left (by exact_mod_cast hrat) ?_
            have : 0 < ((y - a + 1 : ℕ) : ℚ) := by positivity
            have h0 : 0 ≤ ((y - a + 1 : ℕ) : ℚ) * basesQ J E a :=
              mul_nonneg this.le hpos_a.le
            exact h0.trans (ih (by omega))
        _ = ((y - a + 1 : ℕ) : ℚ) *
              (basesQ J E y * (((y + 1) * (y - J + 1) : ℕ) : ℚ)) := by
            push_cast; ring
        _ = ((y - a + 1 : ℕ) : ℚ) *
              (basesQ J E (y + 1) * (((y - J + 1) * (y - J + 1) - E * E : ℕ) : ℚ)) := by
            rw [← hstep_eq]
        _ = ((y - a + 1 : ℕ) : ℚ) * basesQ J E (y + 1) *
              (((y - J + 1) * (y - J + 1) - E * E : ℕ) : ℚ) := by ring
    have hv_pos : (0 : ℚ) < ((y - a + 1 : ℕ) : ℚ) := by positivity
    rw [show a + (m' + 1) = y + 1 by omega, show y + 1 - a + 1 = y - a + 2 by omega]
    refine le_of_mul_le_mul_left ?_ hv_pos
    calc ((y - a + 1 : ℕ) : ℚ) * (((y - a + 2 : ℕ) : ℚ) * basesQ J E a)
        = ((y - a + 2 : ℕ) : ℚ) * (((y - a + 1 : ℕ) : ℚ) * basesQ J E a) := by ring
      _ ≤ ((y - a + 2 : ℕ) : ℚ) * basesQ J E y :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
      _ ≤ ((y - a + 1 : ℕ) : ℚ) * basesQ J E (y + 1) := hge

/-- Ordinary quotient bound soundness: whenever `basesQ J E a > 0` and
`(x - a + 1) * basesQ J E a ≤ basesQ J E x`,
`C(n, J) / (basesQ J E x / (x - a + 1)) ≤ C(n, J) / basesQ J E a`. -/
theorem ordinaryQ_bound_sound {J E n a x : ℕ} (_ha : a ≤ x)
    (hpos : 0 < basesQ J E a)
    (hlin : ((x - a + 1 : ℕ) : ℚ) * basesQ J E a ≤ basesQ J E x) :
    (Nat.choose n J : ℚ) / (basesQ J E x / ((x - a + 1 : ℕ) : ℚ)) ≤
      (Nat.choose n J : ℚ) / basesQ J E a := by
  have hx_pos : (0 : ℚ) < ((x - a + 1 : ℕ) : ℚ) := by positivity
  have hge : basesQ J E a ≤ basesQ J E x / ((x - a + 1 : ℕ) : ℚ) := by
    rwa [le_div_iff₀ hx_pos, mul_comm]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hge

end LinearLowerBounds

section ExactBLSBounds

private lemma checkRatioProdLE_sound' (a b B : ℕ) (hb : 0 < b) :
    ∀ j num den : ℕ, 0 < den → checkRatioProdLE a b B j num den →
    (num : ℚ) * (∏ k ∈ Finset.range j, (((a + k : ℕ) : ℚ) / ((b + k : ℕ) : ℚ))) ≤
      (B : ℚ) * (den : ℚ) := by
  intro j
  induction j with
  | zero =>
    intro num den _ h; simp only [checkRatioProdLE] at h
    simp only [Finset.range_zero, Finset.prod_empty, mul_one]; exact_mod_cast h
  | succ j' ih =>
    intro num den hden h; simp only [checkRatioProdLE] at h
    have hpos : 0 < b + j' := by omega
    have hih := ih (num * (a + j')) (den * (b + j')) (Nat.mul_pos hden hpos) h
    rw [Finset.prod_range_succ]
    have hlhs : (num : ℚ) * ((∏ k ∈ Finset.range j', (((a + k : ℕ) : ℚ) / ((b + k : ℕ) : ℚ))) *
        (((a + j' : ℕ) : ℚ) / ((b + j' : ℕ) : ℚ))) =
        ((num * (a + j') : ℕ) : ℚ) *
          (∏ k ∈ Finset.range j', (((a + k : ℕ) : ℚ) / ((b + k : ℕ) : ℚ))) /
        ((b + j' : ℕ) : ℚ) := by push_cast; ring
    rw [hlhs, div_le_iff₀ (by exact_mod_cast hpos)]
    calc _ ≤ (B : ℚ) * ((den * (b + j') : ℕ) : ℚ) := hih
      _ = (B : ℚ) * (den : ℚ) * ((b + j' : ℕ) : ℚ) := by push_cast; ring

/-- Pure-`Prop` scaled lower check for `num * ∏_{j<r} (a + j) / (b + j) > B * den`. -/
def checkRatioProdGT (a b B : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, num, den => B * den < num
  | j + 1, num, den => checkRatioProdGT a b B j (num * (a + j)) (den * (b + j))

private lemma checkRatioProdGT_sound (a b B : ℕ) (hb : 0 < b) :
    ∀ j num den : ℕ, 0 < den → checkRatioProdGT a b B j num den →
    (B : ℚ) * (den : ℚ) <
      (num : ℚ) * (∏ k ∈ Finset.range j, (((a + k : ℕ) : ℚ) / ((b + k : ℕ) : ℚ))) := by
  intro j
  induction j with
  | zero =>
    intro num den _ h; simp only [checkRatioProdGT] at h
    simp only [Finset.range_zero, Finset.prod_empty, mul_one]; exact_mod_cast h
  | succ j' ih =>
    intro num den hden h; simp only [checkRatioProdGT] at h
    have hpos : 0 < b + j' := by omega
    have hih := ih (num * (a + j')) (den * (b + j')) (Nat.mul_pos hden hpos) h
    rw [Finset.prod_range_succ]
    have hlhs : (num : ℚ) * ((∏ k ∈ Finset.range j', (((a + k : ℕ) : ℚ) / ((b + k : ℕ) : ℚ))) *
        (((a + j' : ℕ) : ℚ) / ((b + j' : ℕ) : ℚ))) =
        ((num * (a + j') : ℕ) : ℚ) *
          (∏ k ∈ Finset.range j', (((a + k : ℕ) : ℚ) / ((b + k : ℕ) : ℚ))) /
        ((b + j' : ℕ) : ℚ) := by push_cast; ring
    rw [hlhs, lt_div_iff₀ (by exact_mod_cast hpos)]
    calc (B : ℚ) * (den : ℚ) * ((b + j' : ℕ) : ℚ)
        = (B : ℚ) * ((den * (b + j') : ℕ) : ℚ) := by push_cast; ring
      _ < _ := hih

private lemma choose_127_eq_prod' (i : ℕ) :
    (Nat.choose (127 + i) (i + 1) : ℚ) =
      ∏ k ∈ Finset.range (i + 1), (((127 + k : ℕ) : ℚ) / ((1 + k : ℕ) : ℚ)) := by
  induction i with
  | zero => simp
  | succ i' ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hn : Nat.choose (127 + i' + 1) (i' + 2) * (i' + 2) =
        Nat.choose (127 + i') (i' + 1) * (127 + i' + 1) := by
      have hpos : 0 < (i' + 2).factorial * (126 : ℕ).factorial := by positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      have ha := Nat.choose_mul_factorial_mul_factorial (by omega : i' + 2 ≤ 127 + i' + 1)
      have hb := Nat.choose_mul_factorial_mul_factorial (by omega : i' + 1 ≤ 127 + i')
      rw [show 127 + i' + 1 - (i' + 2) = 126 by omega] at ha
      rw [show 127 + i' - (i' + 1) = 126 by omega] at hb
      set F126 := (126 : ℕ).factorial
      calc Nat.choose (127 + i' + 1) (i' + 2) * (i' + 2) * ((i' + 2).factorial * F126)
          = (i' + 2) * (Nat.choose (127 + i' + 1) (i' + 2) * (i' + 2).factorial * F126) := by ring
        _ = (i' + 2) * (127 + i' + 1).factorial := by rw [ha]
        _ = (i' + 2) * ((127 + i' + 1) * (127 + i').factorial) := by rw [Nat.factorial_succ]
        _ = (127 + i' + 1) * ((i' + 2) *
              (Nat.choose (127 + i') (i' + 1) * (i' + 1).factorial * F126)) := by
            rw [← hb]; ring
        _ = Nat.choose (127 + i') (i' + 1) * (127 + i' + 1) *
              ((i' + 2).factorial * F126) := by
            rw [Nat.factorial_succ (i' + 1)]; ring
    have hq : (Nat.choose (127 + (i' + 1)) (i' + 1 + 1) : ℚ) * ((1 + (i' + 1) : ℕ) : ℚ) =
        (Nat.choose (127 + i') (i' + 1) : ℚ) * ((127 + (i' + 1) : ℕ) : ℚ) := by
      have hcast : ((Nat.choose (127 + (i' + 1)) (i' + 1 + 1) * (1 + (i' + 1)) : ℕ) : ℚ) =
          ((Nat.choose (127 + i') (i' + 1) * (127 + (i' + 1)) : ℕ) : ℚ) := by
        exact_mod_cast (by
          rw [show 127 + (i' + 1) = 127 + i' + 1 by omega,
            show i' + 1 + 1 = i' + 2 by omega, show 1 + (i' + 1) = i' + 2 by omega]
          exact hn)
      simpa [Nat.cast_mul] using hcast
    have hd : ((1 + (i' + 1) : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp [hd]
    exact hq

/-- Linear lower bound `columns (127 + i) (i + 2) x ≥ (x - (i + 2) + 1) * wNat i`
extended to `46 ≤ i ≤ 50`, `i + 2 ≤ x ≤ 127 + i`. -/
theorem columns_linear_lower_bound_46_50 {i x : ℕ} (hi : 46 ≤ i) (hi50 : i ≤ 50)
    (hx1 : i + 2 ≤ x) (hx2 : x ≤ 127 + i) :
    (x - (i + 2) + 1) * columns (127 + i) (i + 2) (i + 2) ≤
      columns (127 + i) (i + 2) x := by
  set n := 127 + i
  set t := i + 2
  set w := columns n t t
  have hw_eq : w = wNat i := columns_eq_wNat i
  have hw_le_max : w ≤ 165802 := by
    rw [hw_eq]; unfold wNat
    have : (i + 2) * (i + 1) ≤ 52 * 51 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hgt : w ≤ Nat.choose t (t - 3) * (n - t - 1) := by
    have hsym3 : Nat.choose t (t - 3) = Nat.choose t 3 := by
      rw [← Nat.choose_symm (by omega : t - 3 ≤ t)]; congr 1; omega
    have hch3 : 3 * Nat.choose t 3 = Nat.choose t 2 * (t - 2) := by
      have := Nat.choose_succ_right_eq t 2
      simpa [mul_comm] using this
    have hge46 : 46 * Nat.choose t 2 ≤ 3 * Nat.choose t 3 := by
      rw [hch3, mul_comm 46]; exact Nat.mul_le_mul_left _ (by omega)
    have hsym2 : Nat.choose t (t - 2) = Nat.choose t 2 := by
      rw [← Nat.choose_symm (by omega : t - 2 ≤ t)]; congr 1; omega
    have hc1 : Nat.choose t (t - 1) = t := by
      rw [← Nat.choose_symm (by omega : t - 1 ≤ t)]
      rw [show t - (t - 1) = 1 by omega, Nat.choose_one_right]
    have hw2 : w = Nat.choose t 2 * 125 + t := by
      change Nat.choose t (t - 2) * (n - t) + Nat.choose t (t - 1) = _
      rw [hsym2, hc1, show n - t = 125 by omega]
    have hch2_ge : t ≤ Nat.choose t 2 := by
      have h2 : 2 * Nat.choose t 2 = t * (t - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _ |>.two_dvd)]
      have h3 : 2 * t ≤ t * (t - 1) := by
        calc 2 * t = t * 2 := by ring
          _ ≤ t * (t - 1) := Nat.mul_le_mul_left t (by omega)
      omega
    rw [hsym3, hw2, show n - t - 1 = 124 by omega]
    omega
  have hgn2 : w ≤ Nat.choose (n - 2) (t - 3) * (n - (n - 2) - 1) := by
    have h1 : Nat.choose 171 4 ≤ Nat.choose (n - 2) 4 := Nat.choose_le_choose 4 (by omega)
    have h2 : Nat.choose (n - 2) 4 ≤ Nat.choose (n - 2) (t - 3) :=
      choose_four_le_choose (by omega) (by omega)
    have h171 : Nat.choose 171 4 = 34389810 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
    rw [show n - (n - 2) - 1 = 1 by omega, mul_one]
    omega
  by_cases hxn : x = n
  · subst hxn
    have hcn_eq : columns n t n = Nat.choose n (t - 1) := by unfold columns; simp
    have h1 : Nat.choose 173 4 ≤ Nat.choose n 4 := Nat.choose_le_choose 4 (by omega)
    have h2 : Nat.choose n 4 ≤ Nat.choose n (t - 1) :=
      choose_four_le_choose (by omega) (by omega)
    have h173 : Nat.choose 173 4 = 36041955 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
    rw [hcn_eq, show n - t + 1 = 126 by omega]
    omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hx1
    have hxm : t + m ≤ n - 1 := by omega
    clear hx1 hx2 hxn
    induction m with
    | zero => simp [w]
    | succ m' ih =>
      have hsucc := columns_succ (n := n) (t := t) (x := t + m') (by omega) (by omega)
      have hmin := choose_mul_rem_ge_min (n := n) (k := t - 3)
        (a := t) (b := n - 2) (x := t + m') rfl (by omega) (by omega) (by omega) (by omega)
      have hstep : w ≤ Nat.choose (t + m') (t - 3) * (n - (t + m') - 1) :=
        (le_min hgt hgn2).trans hmin
      have hih := ih (by omega)
      rw [show t + (m' + 1) - t + 1 = (t + m' - t + 1) + 1 by omega, Nat.add_mul, one_mul,
        show t + (m' + 1) = (t + m') + 1 by omega, hsucc]
      exact Nat.add_le_add hih hstep

/-- Exact BLS population cap `⌊full(46, 173)⌋` from `coupled-half-fibres.md`. -/
def BLS_COUPLED_CAP : ℕ := 127087769625448625860633526064761504594

/-- Exact `full(46, 173)` bound: `fullExactQ 46 173 0 ≤ BLS_COUPLED_CAP + 1`. -/
theorem full_46_173_le_cap :
    fullExactQ 46 173 0 ≤ (BLS_COUPLED_CAP + 1 : ℚ) := by
  have hle_full : fullExactQ 46 173 0 ≤ fullQ 46 := by
    unfold fullExactQ fullQ
    have hle : 46 + 2 + 0 ≤ 127 + 46 := by omega
    rw [show (173 : ℕ) = 127 + 46 by omega, dite_eq_left hle]
    have hsup : (Finset.Icc (46 + 2 + 0) (127 + 46)).sup' (Finset.nonempty_Icc.mpr hle)
        (fun x => ((columns (127 + 46) (46 + 2) (46 + 2) * (x - (46 + 2) - 0 + 1) : ℕ) : ℚ) /
          (columns (127 + 46) (46 + 2) x : ℚ)) ≤ 1 := by
      refine Finset.sup'_le _ _ fun x hx => ?_
      rw [Finset.mem_Icc] at hx
      have hlin := columns_linear_lower_bound_46_50 (i := 46) (by omega) (by omega) (by omega) hx.2
      have hw_pos : 0 < columns (127 + 46) (46 + 2) (46 + 2) := by
        rw [columns_eq_wNat]; unfold wNat; omega
      have hpos_x : 0 < columns (127 + 46) (46 + 2) x :=
        lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) hw_pos) hlin
      rw [div_le_iff₀ (by exact_mod_cast hpos_x), one_mul]
      exact_mod_cast (by simpa [Nat.sub_zero, mul_comm] using hlin)
    have hbn : (0 : ℚ) ≤
        ((Nat.choose (127 + 46) (46 + 2 - 1) *
          (columns (127 + 46) (46 + 2) (46 + 2) +
            36 * Nat.choose (127 + 46 - (46 + 2)) 2) : ℕ) : ℚ) /
        ((columns (127 + 46) (46 + 2) (46 + 2) *
            columns (127 + 46) (46 + 2) (46 + 2) : ℕ) : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc _ ≤ _ * 1 := mul_le_mul_of_nonneg_left hsup hbn
      _ = _ := mul_one _
  have hfull : fullQ 46 ≤ (BLS_COUPLED_CAP + 1 : ℚ) := by
    unfold fullQ
    dsimp only
    have hw_eq := columns_eq_wNat 46
    have hch125 : 36 * Nat.choose (127 + 46 - (46 + 2)) 2 = 279000 := by
      rw [show 127 + 46 - (46 + 2) = 125 by omega, Nat.choose_two_right]
    rw [show 46 + 2 - 1 = 46 + 1 by omega, hw_eq, hch125, Nat.cast_mul, choose_127_eq_prod' 46]
    have hw_pos : 0 < wNat 46 := by unfold wNat; omega
    have hww_pos : (0 : ℚ) < ((wNat 46 * wNat 46 : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos hw_pos hw_pos
    rw [div_le_iff₀ hww_pos]
    have hchk : checkRatioProdLE 127 1 (BLS_COUPLED_CAP + 1) 47 (wNat 46 + 279000)
        (wNat 46 * wNat 46) := by
      simp only [checkRatioProdLE, BLS_COUPLED_CAP, wNat]; norm_num
    have hsnd := checkRatioProdLE_sound' 127 1 (BLS_COUPLED_CAP + 1) (by omega) 47
      (wNat 46 + 279000) (wNat 46 * wNat 46) (Nat.mul_pos hw_pos hw_pos) hchk
    have hsnd' : (∏ k ∈ Finset.range (46 + 1), (((127 + k : ℕ) : ℚ) / ((1 + k : ℕ) : ℚ))) *
        ((wNat 46 + 279000 : ℕ) : ℚ) ≤
        ((BLS_COUPLED_CAP + 1 : ℕ) : ℚ) * ((wNat 46 * wNat 46 : ℕ) : ℚ) := by
      rw [show (46 + 1 : ℕ) = 47 by rfl, mul_comm]; exact hsnd
    simpa [Nat.cast_add, Nat.cast_one] using hsnd'
  exact hle_full.trans hfull

/-- `BLS_COUPLED_CAP + 1 < B_BLS` and `1000 * (BLS_COUPLED_CAP + 1) < (1000 - 2 * 82) * B_BLS`. -/
theorem bls_cap_margin :
    BLS_COUPLED_CAP + 1 < B_BLS ∧
    1000 * (BLS_COUPLED_CAP + 1) < (1000 - 2 * 82) * B_BLS := by
  unfold BLS_COUPLED_CAP B_BLS; constructor <;> norm_num

/-- Exact sanity check from `coupled_half_fibres.md`: `99 * B_BLS < fullQ 50 < 100 * B_BLS`. -/
theorem full_50_177_between :
    (99 * B_BLS : ℚ) < fullQ 50 ∧ fullQ 50 < (100 * B_BLS : ℚ) := by
  unfold fullQ
  dsimp only
  have hw_eq := columns_eq_wNat 50
  have hch125 : 36 * Nat.choose (127 + 50 - (50 + 2)) 2 = 279000 := by
    rw [show 127 + 50 - (50 + 2) = 125 by omega, Nat.choose_two_right]
  rw [show 50 + 2 - 1 = 50 + 1 by omega, hw_eq, hch125, Nat.cast_mul, choose_127_eq_prod' 50]
  have hw_pos : 0 < wNat 50 := by unfold wNat; omega
  have hww_pos : (0 : ℚ) < ((wNat 50 * wNat 50 : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos hw_pos hw_pos
  constructor
  · rw [lt_div_iff₀ hww_pos]
    have hchk : checkRatioProdGT 127 1 (99 * B_BLS) 51 (wNat 50 + 279000) (wNat 50 * wNat 50) := by
      simp only [checkRatioProdGT, B_BLS, wNat]; norm_num
    have hsnd := checkRatioProdGT_sound 127 1 (99 * B_BLS) (by omega) 51
      (wNat 50 + 279000) (wNat 50 * wNat 50) (Nat.mul_pos hw_pos hw_pos) hchk
    rw [show (50 + 1 : ℕ) = 51 by rfl, mul_comm]
    have hsnd' : ((99 * B_BLS : ℕ) : ℚ) * ((wNat 50 * wNat 50 : ℕ) : ℚ) <
        ((wNat 50 + 279000 : ℕ) : ℚ) *
          ∏ k ∈ Finset.range 51, (((127 + k : ℕ) : ℚ) / ((1 + k : ℕ) : ℚ)) := hsnd
    simpa [Nat.cast_mul, Nat.cast_ofNat, mul_comm] using hsnd'
  · rw [div_lt_iff₀ hww_pos]
    have hchk : checkRatioProdLE 127 1 (100 * B_BLS - 1) 51 (wNat 50 + 279000)
        (wNat 50 * wNat 50) := by
      simp only [checkRatioProdLE, B_BLS, wNat]; norm_num
    have hsnd := checkRatioProdLE_sound' 127 1 (100 * B_BLS - 1) (by omega) 51
      (wNat 50 + 279000) (wNat 50 * wNat 50) (Nat.mul_pos hw_pos hw_pos) hchk
    have hlt : ((100 * B_BLS - 1 : ℕ) : ℚ) < ((100 * B_BLS : ℕ) : ℚ) := by
      exact_mod_cast (by unfold B_BLS; omega)
    rw [show (50 + 1 : ℕ) = 51 by rfl, mul_comm]
    calc ((wNat 50 + 279000 : ℕ) : ℚ) *
            ∏ k ∈ Finset.range 51, (((127 + k : ℕ) : ℚ) / ((1 + k : ℕ) : ℚ))
        ≤ ((100 * B_BLS - 1 : ℕ) : ℚ) * ((wNat 50 * wNat 50 : ℕ) : ℚ) := hsnd
      _ < ((100 * B_BLS : ℕ) : ℚ) * ((wNat 50 * wNat 50 : ℕ) : ℚ) :=
          mul_lt_mul_of_pos_right hlt hww_pos
      _ = (100 * B_BLS : ℚ) * ((wNat 50 * wNat 50 : ℕ) : ℚ) := by push_cast; ring

end ExactBLSBounds

end ProximityGap.CoupledExchange
