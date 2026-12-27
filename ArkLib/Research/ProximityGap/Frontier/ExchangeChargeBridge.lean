/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.ExchangedHitsCharge
import ArkLib.Research.ProximityGap.Frontier.CoupledSamplingAndColumns

/-!
# Bridge from the §2 exchange charge rule to `fullExactQ`

Connects `ExchangedHitsCharge.lean` (PR X) directly to `CoupledSamplingAndColumns.lean`
(PR V, stacked on `NonfullFamily.lean` PR R `#5240`), formalizing lines `195–212` of
`docs/research/proximity-gap/coupled-half-fibres.md`:

1. **`exchange_weighted_sum_le`:** fixes a base message `f` with hit set `H_f ⊆ U`
   (`|U| = N`, `|H_f| = x`, `0 ∉ U`) and a set `nbrs` of neighbors `m` each having
   `|H_f ∩ H_m| = a - 3`, `|H_m \ H_f| = v_m ≥ 3`, `g_m - f = lam_m • locator (H_f ∩ H_m)`
   (`lam_m ≠ 0`, `m ↦ g_m` injective), and agreeing with `y` on `H_m`.
   Weighting every `(m, D_3, T_3)` with `D_3 ⊆ H_f \ H_m` (`|D_3| = 3`) and
   `T_3 ⊆ H_m \ H_f` (`|T_3| = 3`) by `1 / (v_m - 2)`:
   - by `ExchangedHitsCharge.finset_charge_allocation_ge_four`, the total charge across
     ordered pairs `(p, q)` in `T_3` is at least `4`;
   - reindexing by `(S, p, q, D_3)` with `S = (H_f ∩ H_m) ∪ D_3 ∈ H_f.powersetCard a`
     and `p ≠ q ∈ U \ H_f`, the `v_m - 2` choices of `w ∈ (H_m \ H_f) \ {p, q}` cancel
     `1 / (v_m - 2)` identically;
   - by `ExchangedHitsCharge.neighbor_unique_of_removed_triple`, each `(S, p, q, D_3)`
     determines at most one neighbor `m`;
   - by `ExchangedHitsCharge.exchange_ratio_identity`, every contributing `D_3` shares
     the single target product `((locator S).eval p * r q) / ((locator S).eval q * r p)`;
   - hence if every nonantipodal `(S, p, q)` product class has total `pairCharge ≤ 8`
     (antipodal pairs automatically contribute `0`), then
     `∑ m ∈ nbrs, C(x - (a - 3), 3) * C(v_m, 3) / (v_m - 2) ≤ 4 * C(x, a) * C(N - x, 2)`.
2. **`exchange_sum_uv_le_of_charge_cap`:** composes `exchange_weighted_sum_le` directly
   with `CoupledSamplingAndColumns.exchange_sum_uv_le` (for `3 ≤ a ≤ x`) to deduce
   `∑ m ∈ nbrs, (x - (a - 3)) * v_m ≤ 36 * C(N - x, 2) * C(x, a - 2) / C(a, 2)`.
3. **`sum_excess_le_fullExactQ_of_charge_cap`:** composes with
   `CoupledSamplingAndColumns.common_nearCols_card_eq_mul` and
   `CoupledSamplingAndColumns.sum_excess_le_fullExactQ` to bound the total excess of any
   list satisfying the per-pair charge cap `≤ 8` directly by `NonfullFamily.fullExactQ`.

Note: Composes PRs R/V/X into a single end-to-end Lean 4 reduction from the per-pair
product-class charge cap `≤ 8` to `NonfullFamily.fullExactQ`. The finite BLS `254`-label
charge-cap check (`≤ 8` / `≤ 252`) and connecting to `RankReview.listAnswer` remain open.
-/

set_option autoImplicit false

namespace ProximityGap.ExchangeChargeBridge

open Polynomial Finset
open ProximityGap.ExchangedHitsCharge ProximityGap.CoupledSamplingAndColumns
open ProximityGap.NonfullFamily
open scoped BigOperators

section Bridge

variable {F μ : Type*} [Field F] [DecidableEq F]

/-- Per-pair product-class charge bound: for every `a`-subset `S ⊆ H_f`, every distinct
nonantipodal pair `p, q ∈ U \ H_f`, and every target product `τ : F`, the sum of
`pairCharge D3 p q` over `3`-subsets `D3 ⊆ S` with `∏ x ∈ D3, (x - p)/(x - q) = τ`
is at most `8`. -/
def PairChargeCapEight (U Hf : Finset F) (a : ℕ) : Prop :=
  ∀ S ∈ Hf.powersetCard a,
    ∀ p ∈ U \ Hf, ∀ q ∈ (U \ Hf).erase p, q ≠ -p →
      ∀ τ : F,
        ∑ D3 ∈ (S.powersetCard 3).filter (fun D3 => ∏ x ∈ D3, (x - p) / (x - q) = τ),
          pairCharge D3 p q ≤ 8

/-- Reindexing + uniqueness + exchange-identity bridge from `PairChargeCapEight` to the
weighted triple inequality consumed by `CoupledSamplingAndColumns.exchange_sum_uv_le`. -/
theorem exchange_weighted_sum_le
    (U Hf : Finset F) (nbrs : Finset μ) (H : μ → Finset F)
    (f : F[X]) (g : μ → F[X]) (lam : μ → F) (y : F → F) (a : ℕ)
    (h2 : (2 : F) ≠ 0) (ha : 3 ≤ a) (hU0 : (0 : F) ∉ U) (hHfU : Hf ⊆ U)
    (hHU : ∀ m ∈ nbrs, H m ⊆ U)
    (hint : ∀ m ∈ nbrs, (Hf ∩ H m).card = a - 3)
    (hv : ∀ m ∈ nbrs, 3 ≤ (H m \ Hf).card)
    (hdiff : ∀ m ∈ nbrs, g m - f = Polynomial.C (lam m) * locator (Hf ∩ H m))
    (hlam : ∀ m ∈ nbrs, lam m ≠ 0)
    (hagree : ∀ m ∈ nbrs, ∀ x ∈ H m, (g m).eval x = y x)
    (hginj : Set.InjOn g (nbrs : Set μ))
    (hcap : PairChargeCapEight U Hf a) :
    ∑ m ∈ nbrs,
      ((Nat.choose (Hf.card - (a - 3)) 3 * Nat.choose (H m \ Hf).card 3 : ℕ) : ℚ) /
        (((H m \ Hf).card - 2 : ℕ) : ℚ) ≤
      (4 * Nat.choose Hf.card a * Nat.choose (U.card - Hf.card) 2 : ℕ) := by
  classical
  set E := U \ Hf
  set r : F → F := fun x => y x - f.eval x
  set τ : Finset F → F → F → F := fun S p q =>
    ((locator S).eval p * r q) / ((locator S).eval q * r p)
  set Dset : μ → Finset (Finset F) := fun m => (Hf \ H m).powersetCard 3
  set Tset : μ → Finset (Finset F) := fun m => (H m \ Hf).powersetCard 3
  -- Helper: (Hf \ H m).card = Hf.card - (a - 3).
  have hDm_card : ∀ m ∈ nbrs, (Hf \ H m).card = Hf.card - (a - 3) := fun m hm => by
    have := Finset.card_sdiff_add_card_inter Hf (H m)
    have := hint m hm
    omega
  -- Helper: for fixed m, sum over T3 of (∑ p ∈ T3, ∑ q ∈ T3.erase p, c) / (v - 2)
  -- equals ∑ p ∈ H m \ Hf, ∑ q ∈ (H m \ Hf).erase p, c.
  have hT_swap : ∀ m ∈ nbrs, ∀ D3 : Finset F,
      ∑ T3 ∈ Tset m,
        ((∑ p ∈ T3, ∑ q ∈ T3.erase p, pairCharge D3 p q : ℕ) : ℚ) /
          (((H m \ Hf).card - 2 : ℕ) : ℚ) =
      ∑ p ∈ H m \ Hf, ∑ q ∈ (H m \ Hf).erase p, (pairCharge D3 p q : ℚ) := by
    intro m hm D3
    set Tm := H m \ Hf
    have hvm : 3 ≤ Tm.card := hv m hm
    have hden_ne : (((Tm.card - 2 : ℕ) : ℚ)) ≠ 0 := by
      exact_mod_cast (by omega : Tm.card - 2 ≠ 0)
    have h1 : ∑ T3 ∈ Tset m,
        ((∑ p ∈ T3, ∑ q ∈ T3.erase p, pairCharge D3 p q : ℕ) : ℚ) =
        ∑ p ∈ Tm, ∑ q ∈ Tm.erase p,
          ((Tm.card - 2 : ℕ) : ℚ) * (pairCharge D3 p q : ℚ) := by
      calc ∑ T3 ∈ Tset m,
            ((∑ p ∈ T3, ∑ q ∈ T3.erase p, pairCharge D3 p q : ℕ) : ℚ)
          = ∑ T3 ∈ Tset m, ∑ p ∈ Tm, ∑ q ∈ Tm.erase p,
              if p ∈ T3 ∧ q ∈ T3 then (pairCharge D3 p q : ℚ) else 0 := by
            refine Finset.sum_congr rfl fun T3 hT3 => ?_
            have hsub : T3 ⊆ Tm := (Finset.mem_powersetCard.mp hT3).1
            rw [Nat.cast_sum]
            have : ∑ p ∈ Tm, ∑ q ∈ Tm.erase p,
                (if p ∈ T3 ∧ q ∈ T3 then (pairCharge D3 p q : ℚ) else 0) =
                ∑ p ∈ T3, ∑ q ∈ T3.erase p, (pairCharge D3 p q : ℚ) := by
              calc _ = ∑ p ∈ Tm, if p ∈ T3 then
                      ∑ q ∈ Tm.erase p, if q ∈ T3 then (pairCharge D3 p q : ℚ) else 0
                      else 0 := by
                    refine Finset.sum_congr rfl fun p _ => ?_
                    by_cases hp : p ∈ T3 <;> simp [hp]
                _ = ∑ p ∈ T3, ∑ q ∈ Tm.erase p,
                      if q ∈ T3 then (pairCharge D3 p q : ℚ) else 0 := by
                    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                      Finset.inter_eq_right.mpr hsub]
                _ = ∑ p ∈ T3, ∑ q ∈ T3.erase p, (pairCharge D3 p q : ℚ) := by
                    refine Finset.sum_congr rfl fun p _ => ?_
                    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
                    have heq : Tm.erase p ∩ T3 = T3.erase p := by
                      ext q; simp only [Finset.mem_inter, Finset.mem_erase]
                      exact ⟨fun ⟨⟨hq, _⟩, ht⟩ => ⟨hq, ht⟩,
                        fun ⟨hq, ht⟩ => ⟨⟨hq, hsub ht⟩, ht⟩⟩
                    rw [heq]
            rw [this]
            exact Finset.sum_congr rfl fun p _ => Nat.cast_sum _ _
        _ = ∑ p ∈ Tm, ∑ q ∈ Tm.erase p, ∑ T3 ∈ Tset m,
              if p ∈ T3 ∧ q ∈ T3 then (pairCharge D3 p q : ℚ) else 0 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ p ∈ Tm, ∑ q ∈ Tm.erase p,
              ((Tm.card - 2 : ℕ) : ℚ) * (pairCharge D3 p q : ℚ) := by
            refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
            have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
            have hqTm : q ∈ Tm := (Finset.mem_erase.mp hq).2
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 1
            have hbij : (Tset m).filter (fun T3 => p ∈ T3 ∧ q ∈ T3) =
                ((Tm.erase p).erase q).image (fun w => insert p (insert q {w})) := by
              ext T3
              simp only [Tset, Finset.mem_filter, Finset.mem_powersetCard,
                Finset.mem_image, Finset.mem_erase]
              constructor
              · rintro ⟨⟨hsub, hcard3⟩, hpT, hqT⟩
                have hsd : ((T3.erase p).erase q).card = 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hqp, hqT⟩),
                    Finset.card_erase_of_mem hpT, hcard3]
                obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hsd
                have hwm : w ∈ (T3.erase p).erase q := by rw [hw]; simp
                have hwq : w ≠ q := (Finset.mem_erase.mp hwm).1
                have hwp : w ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hwm).2).1
                have hwT : w ∈ T3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hwm).2).2
                refine ⟨w, ⟨hwq, hwp, hsub hwT⟩, ?_⟩
                ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro (rfl | rfl | rfl)
                  · exact hpT
                  · exact hqT
                  · exact hwT
                · intro hz
                  by_cases hzp : z = p
                  · exact Or.inl hzp
                  by_cases hzq : z = q
                  · exact Or.inr (Or.inl hzq)
                  have : z ∈ (T3.erase p).erase q :=
                    Finset.mem_erase.mpr ⟨hzq, Finset.mem_erase.mpr ⟨hzp, hz⟩⟩
                  rw [hw] at this; exact Or.inr (Or.inr (Finset.mem_singleton.mp this))
              · rintro ⟨w, ⟨hwq, hwp, hwTm⟩, rfl⟩
                refine ⟨⟨?_, ?_⟩, by simp, by simp⟩
                · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl
                  · exact hp
                  · exact hqTm
                  · exact hwTm
                · rw [Finset.card_insert_of_notMem (by simp [hqp.symm, hwp.symm]),
                    Finset.card_insert_of_notMem (by simp [hwq.symm]),
                    Finset.card_singleton]
            have hinj : Set.InjOn (fun w : F => insert p (insert q ({w} : Finset F)))
                (((Tm.erase p).erase q : Finset F) : Set F) := by
              intro w1 hw1 w2 hw2 heq
              dsimp only at heq
              simp only [Finset.mem_coe, Finset.mem_erase] at hw1 hw2
              have hm : w1 ∈ insert p (insert q ({w2} : Finset F)) := by rw [← heq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl
              · exact (hw1.2.1 rfl).elim
              · exact (hw1.1 rfl).elim
              · rfl
            have hc : ((Tset m).filter (fun T3 => p ∈ T3 ∧ q ∈ T3)).card = Tm.card - 2 := by
              rw [hbij, Finset.card_image_of_injOn hinj,
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hqp, hqTm⟩),
                Finset.card_erase_of_mem hp]
              omega
            exact_mod_cast hc
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, h1]
    have hpull : (∑ p ∈ Tm, ∑ q ∈ Tm.erase p,
          ((Tm.card - 2 : ℕ) : ℚ) * (pairCharge D3 p q : ℚ)) *
          (((Tm.card - 2 : ℕ) : ℚ))⁻¹ =
        ∑ p ∈ Tm, ∑ q ∈ Tm.erase p, (pairCharge D3 p q : ℚ) := by
      simp_rw [← Finset.mul_sum]
      rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]
    exact hpull
  -- Step 1: lower-bound RHS sum by 4 * (weighted triple sum).
  have hlow : 4 * ∑ m ∈ nbrs,
      ((Nat.choose (Hf.card - (a - 3)) 3 * Nat.choose (H m \ Hf).card 3 : ℕ) : ℚ) /
        (((H m \ Hf).card - 2 : ℕ) : ℚ) ≤
      ∑ m ∈ nbrs, ∑ D3 ∈ Dset m, ∑ p ∈ H m \ Hf, ∑ q ∈ (H m \ Hf).erase p,
        (pairCharge D3 p q : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hpair_ge : ∀ D3 ∈ Dset m,
        4 * ((Nat.choose (H m \ Hf).card 3 : ℕ) : ℚ) / (((H m \ Hf).card - 2 : ℕ) : ℚ) ≤
        ∑ p ∈ H m \ Hf, ∑ q ∈ (H m \ Hf).erase p, (pairCharge D3 p q : ℚ) := by
      intro D3 hD3
      rw [← hT_swap m hm D3]
      have hsubD : D3 ⊆ Hf \ H m := (Finset.mem_powersetCard.mp hD3).1
      have hcardD : D3.card = 3 := (Finset.mem_powersetCard.mp hD3).2
      have hD0 : (0 : F) ∉ D3 := fun h => hU0 (hHfU (Finset.mem_sdiff.mp (hsubD h)).1)
      calc 4 * ((Nat.choose (H m \ Hf).card 3 : ℕ) : ℚ) / (((H m \ Hf).card - 2 : ℕ) : ℚ)
          = ∑ _T3 ∈ Tset m, (4 : ℚ) / (((H m \ Hf).card - 2 : ℕ) : ℚ) := by
            simp_rw [div_eq_mul_inv]
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
            ring
        _ ≤ ∑ T3 ∈ Tset m,
              ((∑ p ∈ T3, ∑ q ∈ T3.erase p, pairCharge D3 p q : ℕ) : ℚ) /
                (((H m \ Hf).card - 2 : ℕ) : ℚ) := by
            refine Finset.sum_le_sum fun T3 hT3 => ?_
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
            have hsubT : T3 ⊆ H m \ Hf := (Finset.mem_powersetCard.mp hT3).1
            have hcardT : T3.card = 3 := (Finset.mem_powersetCard.mp hT3).2
            have hT0 : (0 : F) ∉ T3 := fun h => hU0 (hHU m hm (Finset.mem_sdiff.mp (hsubT h)).1)
            have hdisj : Disjoint D3 T3 := by
              rw [Finset.disjoint_left]; intro z hz1 hz2
              exact (Finset.mem_sdiff.mp (hsubT hz2)).2 (Finset.mem_sdiff.mp (hsubD hz1)).1
            have hfc := finset_charge_allocation_ge_four h2 hcardD hcardT hD0 hT0 hdisj
            exact_mod_cast (by convert hfc :
              4 ≤ ∑ p ∈ T3, ∑ q ∈ T3.erase p, pairCharge D3 p q)
    have hsumD := Finset.sum_le_sum hpair_ge
    calc 4 * (((Nat.choose (Hf.card - (a - 3)) 3 * Nat.choose (H m \ Hf).card 3 : ℕ) : ℚ) /
            (((H m \ Hf).card - 2 : ℕ) : ℚ))
        = ∑ _D3 ∈ Dset m,
            4 * ((Nat.choose (H m \ Hf).card 3 : ℕ) : ℚ) / (((H m \ Hf).card - 2 : ℕ) : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hDm_card m hm]
          push_cast; ring
      _ ≤ _ := hsumD
  -- Step 2: upper-bound the quadruple sum by reindexing to (S, p, q, D3).
  have hup : ∑ m ∈ nbrs, ∑ D3 ∈ Dset m, ∑ p ∈ H m \ Hf, ∑ q ∈ (H m \ Hf).erase p,
      (pairCharge D3 p q : ℚ) ≤
      ∑ S ∈ Hf.powersetCard a, ∑ p ∈ E, ∑ q ∈ E.erase p,
        ∑ D3 ∈ (S.powersetCard 3).filter (fun D3 => ∏ x ∈ D3, (x - p) / (x - q) = τ S p q),
          (pairCharge D3 p q : ℚ) := by
    let idx := ((nbrs.sigma fun m => Dset m).sigma fun x =>
      (H x.1 \ Hf).sigma fun p => (H x.1 \ Hf).erase p)
    let tgt := ((Hf.powersetCard a).sigma fun S =>
      E.sigma fun p => (E.erase p).sigma fun q =>
        (S.powersetCard 3).filter fun D3 => ∏ x ∈ D3, (x - p) / (x - q) = τ S p q)
    let φ : (Σ x : Σ m : μ, Finset F, Σ p : F, F) →
        (Σ S : Finset F, Σ p : F, Σ q : F, Finset F) :=
      fun ⟨⟨m, D3⟩, ⟨p, q⟩⟩ => ⟨(Hf ∩ H m) ∪ D3, p, q, D3⟩
    have hmap : ∀ z ∈ idx, φ z ∈ tgt := by
      rintro ⟨⟨m, D3⟩, ⟨p, q⟩⟩ hz
      simp only [idx, Finset.mem_sigma, Dset, Finset.mem_powersetCard, Finset.mem_erase] at hz
      rcases hz with ⟨⟨hm, hDsub, hDcard⟩, hpTm, hqp, hqTm⟩
      set S := (Hf ∩ H m) ∪ D3
      have hdisj : Disjoint (Hf ∩ H m) D3 := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        exact (Finset.mem_sdiff.mp (hDsub hz2)).2 (Finset.mem_inter.mp hz1).2
      have hSHf : S ⊆ Hf := Finset.union_subset Finset.inter_subset_left
        (hDsub.trans Finset.sdiff_subset)
      have hScard : S.card = a := by
        rw [Finset.card_union_of_disjoint hdisj, hint m hm, hDcard]; omega
      have hDsubS : D3 ⊆ S := Finset.subset_union_right
      have hpE : p ∈ E := Finset.mem_sdiff.mpr
        ⟨hHU m hm (Finset.mem_sdiff.mp hpTm).1, (Finset.mem_sdiff.mp hpTm).2⟩
      have hqE : q ∈ E := Finset.mem_sdiff.mpr
        ⟨hHU m hm (Finset.mem_sdiff.mp hqTm).1, (Finset.mem_sdiff.mp hqTm).2⟩
      -- Apply exchange_ratio_identity with A := S, A' := (S \ D3) ∪ {p, q}.
      set A' : Finset F := (Hf ∩ H m) ∪ {p, q}
      have hSD3 : S \ D3 = Hf ∩ H m := by
        ext z; simp only [S, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h2, hn⟩
          · exact h1
          · exact (hn h2).elim
        · intro h1; exact ⟨Or.inl h1, fun h2 => Finset.disjoint_left.mp hdisj h1 h2⟩
      have hSA' : S ∩ A' = Hf ∩ H m := by
        ext z; simp only [S, A', Finset.mem_inter, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1 | h2, h3 | rfl | rfl⟩
          · exact h1
          · exact ((Finset.mem_sdiff.mp hpTm).2 h1.1).elim
          · exact ((Finset.mem_sdiff.mp hqTm).2 h1.1).elim
          · exact h3
          · exact ((Finset.mem_sdiff.mp hpTm).2 (Finset.mem_sdiff.mp (hDsub h2)).1).elim
          · exact ((Finset.mem_sdiff.mp hqTm).2 (Finset.mem_sdiff.mp (hDsub h2)).1).elim
        · intro h1; exact ⟨Or.inl h1, Or.inl h1⟩
      have hSdiff : S \ A' = D3 := by
        ext z; simp only [S, A', Finset.mem_sdiff, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1 | h2, hn⟩
          · exact (hn (Or.inl h1)).elim
          · exact h2
        · intro h2
          refine ⟨Or.inr h2, ?_⟩
          rintro (h1 | rfl | rfl)
          · exact Finset.disjoint_left.mp hdisj h1 h2
          · exact (Finset.mem_sdiff.mp hpTm).2 (Finset.mem_sdiff.mp (hDsub h2)).1
          · exact (Finset.mem_sdiff.mp hqTm).2 (Finset.mem_sdiff.mp (hDsub h2)).1
      have hpA' : p ∈ A' \ S := Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_right _ (by simp), fun h => (Finset.mem_sdiff.mp hpTm).2 (hSHf h)⟩
      have hqA' : q ∈ A' \ S := Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_right _ (by simp), fun h => (Finset.mem_sdiff.mp hqTm).2 (hSHf h)⟩
      have hprod_eq : ∏ x ∈ D3, (x - p) / (x - q) = τ S p q := by
        have hid := exchange_ratio_identity (A := S) (A' := A') (f := f) (g := g m)
          (y := y) (lam := lam m) (u := p) (v := q)
          (by rw [hSA']; exact hdiff m hm) (hlam m hm) hpA' hqA'
          (hagree m hm p (Finset.mem_sdiff.mp hpTm).1)
          (hagree m hm q (Finset.mem_sdiff.mp hqTm).1)
        dsimp only at hid
        rw [hSdiff] at hid
        exact hid
      simp only [tgt, φ, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_erase,
        Finset.mem_filter]
      exact ⟨⟨hSHf, hScard⟩, hpE, ⟨hqp, hqE⟩, ⟨hDsubS, hDcard⟩, hprod_eq⟩
    have hinj : Set.InjOn φ (idx : Set _) := by
      rintro ⟨⟨m1, D1⟩, ⟨p1, q1⟩⟩ h1 ⟨⟨m2, D2⟩, ⟨p2, q2⟩⟩ h2 heq
      simp only [φ, Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hS, hp, hq, hD⟩
      subst hp; subst hq; subst hD
      simp only [idx, Finset.mem_coe, Finset.mem_sigma, Dset, Finset.mem_powersetCard,
        Finset.mem_erase] at h1 h2
      have hdisj1 : Disjoint (Hf ∩ H m1) D1 := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        exact (Finset.mem_sdiff.mp (h1.1.2.1 hz2)).2 (Finset.mem_inter.mp hz1).2
      have hdisj2 : Disjoint (Hf ∩ H m2) D1 := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        exact (Finset.mem_sdiff.mp (h2.1.2.1 hz2)).2 (Finset.mem_inter.mp hz1).2
      have hCeq : Hf ∩ H m1 = Hf ∩ H m2 := by
        have hs1 : ((Hf ∩ H m1) ∪ D1) \ D1 = Hf ∩ H m1 := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hn⟩ => h.elim id (fun h' => (hn h').elim),
            fun h => ⟨Or.inl h, fun h' => Finset.disjoint_left.mp hdisj1 h h'⟩⟩
        have hs2 : ((Hf ∩ H m2) ∪ D1) \ D1 = Hf ∩ H m2 := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hn⟩ => h.elim id (fun h' => (hn h').elim),
            fun h => ⟨Or.inl h, fun h' => Finset.disjoint_left.mp hdisj2 h h'⟩⟩
        rw [← hs1, hS, hs2]
      have hp_not : p1 ∉ Hf ∩ H m1 := fun h =>
        (Finset.mem_sdiff.mp h1.2.1).2 (Finset.mem_inter.mp h).1
      have hgeq : g m1 = g m2 :=
        (neighbor_unique_of_removed_triple (S := Hf ∩ H m1) (f := f) (g₁ := g m1) (g₂ := g m2)
          (y := Polynomial.C (y p1)) (lam₁ := lam m1) (lam₂ := lam m2) (u := p1)
          (hdiff m1 h1.1.1) (by rw [hCeq]; exact hdiff m2 h2.1.1) hp_not
          (by simpa using hagree m1 h1.1.1 p1 (Finset.mem_sdiff.mp h1.2.1).1)
          (by simpa using hagree m2 h2.1.1 p1 (Finset.mem_sdiff.mp h2.2.1).1)).2
      have hmeq : m1 = m2 := hginj h1.1.1 h2.1.1 hgeq
      subst hmeq; rfl
    have hlhs : ∑ m ∈ nbrs, ∑ D3 ∈ Dset m, ∑ p ∈ H m \ Hf, ∑ q ∈ (H m \ Hf).erase p,
        (pairCharge D3 p q : ℚ) =
        ∑ z ∈ idx, (pairCharge z.1.2 z.2.1 z.2.2 : ℚ) := by
      simp only [idx, Finset.sum_sigma]
    have hrhs : ∑ S ∈ Hf.powersetCard a, ∑ p ∈ E, ∑ q ∈ E.erase p,
        ∑ D3 ∈ (S.powersetCard 3).filter (fun D3 => ∏ x ∈ D3, (x - p) / (x - q) = τ S p q),
          (pairCharge D3 p q : ℚ) =
        ∑ w ∈ tgt, (pairCharge w.2.2.2 w.2.1 w.2.2.1 : ℚ) := by
      simp only [tgt, Finset.sum_sigma]
    rw [hlhs, hrhs]
    have hsub : idx.image φ ⊆ tgt := fun w hw => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw; exact hmap z hz
    calc ∑ z ∈ idx, (pairCharge z.1.2 z.2.1 z.2.2 : ℚ)
        = ∑ w ∈ idx.image φ, (pairCharge w.2.2.2 w.2.1 w.2.2.1 : ℚ) := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ w ∈ tgt, (pairCharge w.2.2.2 w.2.1 w.2.2.1 : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
  -- Step 3: apply hcap (0 on antipodal pairs, ≤ 8 on nonantipodal pairs).
  have hbound : ∑ S ∈ Hf.powersetCard a, ∑ p ∈ E, ∑ q ∈ E.erase p,
      ∑ D3 ∈ (S.powersetCard 3).filter (fun D3 => ∏ x ∈ D3, (x - p) / (x - q) = τ S p q),
        (pairCharge D3 p q : ℚ) ≤
      (16 * Nat.choose Hf.card a * Nat.choose (U.card - Hf.card) 2 : ℕ) := by
    have hEcard : E.card = U.card - Hf.card := Finset.card_sdiff_of_subset hHfU
    have hterm : ∀ S ∈ Hf.powersetCard a, ∀ p ∈ E, ∀ q ∈ E.erase p,
        ∑ D3 ∈ (S.powersetCard 3).filter (fun D3 => ∏ x ∈ D3, (x - p) / (x - q) = τ S p q),
          (pairCharge D3 p q : ℚ) ≤ 8 := by
      intro S hS p hp q hq
      by_cases hanti : q = -p
      · subst hanti; simp [pairCharge_neg]
      · exact_mod_cast hcap S hS p hp q hq hanti (τ S p q)
    have hsum_le : ∑ S ∈ Hf.powersetCard a, ∑ p ∈ E, ∑ q ∈ E.erase p,
        ∑ D3 ∈ (S.powersetCard 3).filter (fun D3 => ∏ x ∈ D3, (x - p) / (x - q) = τ S p q),
          (pairCharge D3 p q : ℚ) ≤
        ∑ _S ∈ Hf.powersetCard a, ∑ p ∈ E, ∑ _q ∈ E.erase p, (8 : ℚ) :=
      Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun p hp =>
        Finset.sum_le_sum fun q hq => hterm S hS p hp q hq
    have hchoose2 : E.card * (E.card - 1) = 2 * Nat.choose E.card 2 := by
      rw [Nat.choose_two_right]; exact (Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd).symm
    have hcalc : (∑ _S ∈ Hf.powersetCard a, ∑ p ∈ E, ∑ _q ∈ E.erase p, (8 : ℚ)) =
        ((16 * Nat.choose Hf.card a * Nat.choose (U.card - Hf.card) 2 : ℕ) : ℚ) := by
      have hinner : ∑ p ∈ E, ∑ _q ∈ E.erase p, (8 : ℚ) =
          ((E.card * (E.card - 1) * 8 : ℕ) : ℚ) := by
        calc ∑ p ∈ E, ∑ _q ∈ E.erase p, (8 : ℚ)
            = ∑ _p ∈ E, ((E.card - 1 : ℕ) : ℚ) * 8 :=
              Finset.sum_congr rfl fun p hp => by
                rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hp]
          _ = ((E.card * (E.card - 1) * 8 : ℕ) : ℚ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
      rw [Finset.sum_congr rfl fun _ _ => hinner, Finset.sum_const, nsmul_eq_mul,
        Finset.card_powersetCard, hchoose2, hEcard]
      push_cast; ring
    linarith
  have hcomb : 4 * ∑ m ∈ nbrs,
      ((Nat.choose (Hf.card - (a - 3)) 3 * Nat.choose (H m \ Hf).card 3 : ℕ) : ℚ) /
        (((H m \ Hf).card - 2 : ℕ) : ℚ) ≤
      ((16 * Nat.choose Hf.card a * Nat.choose (U.card - Hf.card) 2 : ℕ) : ℚ) :=
    hlow.trans (hup.trans hbound)
  push_cast at hcomb ⊢; linarith

/-- Direct composition with `CoupledSamplingAndColumns.exchange_sum_uv_le`:
`PairChargeCapEight` implies `∑ u * v ≤ 36 * C(N - x, 2) * C(x, a - 2) / C(a, 2)`. -/
theorem exchange_sum_uv_le_of_charge_cap
    (U Hf : Finset F) (nbrs : Finset μ) (H : μ → Finset F)
    (f : F[X]) (g : μ → F[X]) (lam : μ → F) (y : F → F) (a : ℕ)
    (h2 : (2 : F) ≠ 0) (ha : 3 ≤ a) (hax : a ≤ Hf.card)
    (hU0 : (0 : F) ∉ U) (hHfU : Hf ⊆ U)
    (hHU : ∀ m ∈ nbrs, H m ⊆ U)
    (hint : ∀ m ∈ nbrs, (Hf ∩ H m).card = a - 3)
    (hv : ∀ m ∈ nbrs, 3 ≤ (H m \ Hf).card)
    (hdiff : ∀ m ∈ nbrs, g m - f = Polynomial.C (lam m) * locator (Hf ∩ H m))
    (hlam : ∀ m ∈ nbrs, lam m ≠ 0)
    (hagree : ∀ m ∈ nbrs, ∀ x ∈ H m, (g m).eval x = y x)
    (hginj : Set.InjOn g (nbrs : Set μ))
    (hcap : PairChargeCapEight U Hf a) :
    ∑ m ∈ nbrs, (((Hf.card - (a - 3)) * (H m \ Hf).card : ℕ) : ℚ) ≤
      ((36 * Nat.choose (U.card - Hf.card) 2 * Nat.choose Hf.card (a - 2) : ℕ) : ℚ) /
        ((Nat.choose a 2 : ℕ) : ℚ) := by
  have hw := exchange_weighted_sum_le U Hf nbrs H f g lam y a h2 ha hU0 hHfU
    hHU hint hv hdiff hlam hagree hginj hcap
  exact exchange_sum_uv_le nbrs (fun m => (H m \ Hf).card) ha hax hv hw

/-- End-to-end composition to `NonfullFamily.fullExactQ`: any family of messages
`M` over `U` (`0 ∉ U`, `char F ≠ 2`) with distinct hit polynomials `g`, degree-`(j - 1)`
differences on shared hits, and `PairChargeCapEight` satisfies the `fullExactQ` excess
bound directly. -/
theorem sum_excess_le_fullExactQ_of_charge_cap [DecidableEq μ]
    (U : Finset F) (M : Finset μ) (H : μ → Finset F)
    (g : μ → F[X]) (y : F → F) (j extra : ℕ)
    (h2 : (2 : F) ≠ 0) (hj : 1 ≤ j) (hU0 : (0 : F) ∉ U)
    (hHU : ∀ m ∈ M, H m ⊆ U)
    (hsize : ∀ m ∈ M, j + 2 ≤ (H m).card)
    (hagree : ∀ m ∈ M, ∀ x ∈ H m, (g m).eval x = y x)
    (hginj : Set.InjOn g (M : Set μ))
    (hinter_eq : ∀ m ∈ M, ∀ m' ∈ M.erase m,
      (nearCols U (j + 2) (H m) ∩ nearCols U (j + 2) (H m')).Nonempty →
      (H m ∩ H m').card = j - 1)
    (hdiff : ∀ m ∈ M, ∀ m' ∈ M.erase m, (H m ∩ H m').card = j - 1 →
      ∃ c : F, c ≠ 0 ∧ g m' - g m = Polynomial.C c * locator (H m ∩ H m'))
    (hcap : ∀ m ∈ M, PairChargeCapEight U (H m) (j + 2))
    (hle : j + 2 + extra ≤ U.card) :
    ∑ m ∈ M, (if j + 2 + extra ≤ (H m).card then (((H m).card - (j + 2) - extra + 1 : ℕ) : ℚ)
              else 0) ≤
      fullExactQ j U.card extra := by
  set a := j + 2
  have hpair : ∀ m ∈ M,
      ∑ m' ∈ M.erase m, ((nearCols U a (H m) ∩ nearCols U a (H m')).card : ℚ) ≤
        ((36 * Nat.choose (U.card - (H m).card) 2 * Nat.choose (H m).card j : ℕ) : ℚ) /
          ((Nat.choose a 2 : ℕ) : ℚ) := by
    intro m hm
    set nbrs := (M.erase m).filter fun m' => (nearCols U a (H m) ∩ nearCols U a (H m')).Nonempty
    have hreduce : ∑ m' ∈ M.erase m, ((nearCols U a (H m) ∩ nearCols U a (H m')).card : ℚ) =
        ∑ m' ∈ nbrs, ((((H m).card - (a - 3)) * ((H m' \ H m).card) : ℕ) : ℚ) := by
      calc _ = ∑ m' ∈ nbrs, ((nearCols U a (H m) ∩ nearCols U a (H m')).card : ℚ) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun m' hm' hnot => ?_
            simp only [nbrs, Finset.mem_filter, hm', true_and,
              Finset.not_nonempty_iff_eq_empty] at hnot
            simp [hnot]
        _ = ∑ m' ∈ nbrs, ((((H m).card - (a - 3)) * ((H m' \ H m).card) : ℕ) : ℚ) := by
            refine Finset.sum_congr rfl fun m' hm' => ?_
            have hm'e : m' ∈ M.erase m := (Finset.mem_filter.mp hm').1
            have hne : (nearCols U a (H m) ∩ nearCols U a (H m')).Nonempty :=
              (Finset.mem_filter.mp hm').2
            have hm'M : m' ∈ M := (Finset.mem_erase.mp hm'e).2
            have hi : (H m ∩ H m').card = a - 3 := by
              have := hinter_eq m hm m' hm'e hne; omega
            have hov := common_nearCols_card_eq_mul (by omega : 3 ≤ a) (hHU m hm) (hHU m' hm'M) hi
            have hsd : (H m' \ H m).card = (H m').card - (a - 3) := by
              have := Finset.card_sdiff_add_card_inter (H m') (H m)
              rw [Finset.inter_comm] at this; omega
            rw [hov, hsd]
    rw [hreduce]
    have hchoose_lam : ∀ m' : μ, ∃ c : F, m' ∈ nbrs →
        c ≠ 0 ∧ g m' - g m = Polynomial.C c * locator (H m ∩ H m') := fun m' => by
      by_cases hm' : m' ∈ nbrs
      · have hm'e := (Finset.mem_filter.mp hm').1
        have hne := (Finset.mem_filter.mp hm').2
        obtain ⟨c, hc1, hc2⟩ := hdiff m hm m' hm'e (hinter_eq m hm m' hm'e hne)
        exact ⟨c, fun _ => ⟨hc1, hc2⟩⟩
      · exact ⟨0, fun h => (hm' h).elim⟩
    choose lam hlam_spec using hchoose_lam
    have hnbrs_sub : nbrs ⊆ M := (Finset.filter_subset _ _).trans (Finset.erase_subset m M)
    have hint_n : ∀ m' ∈ nbrs, (H m ∩ H m').card = a - 3 := fun m' hm' => by
      have hm'e := (Finset.mem_filter.mp hm').1
      have hne := (Finset.mem_filter.mp hm').2
      have := hinter_eq m hm m' hm'e hne; omega
    have hv_n : ∀ m' ∈ nbrs, 3 ≤ (H m' \ H m).card := fun m' hm' => by
      have hm'M : m' ∈ M := hnbrs_sub hm'
      have hs := hsize m' hm'M
      have hi := hint_n m' hm'
      have := Finset.card_sdiff_add_card_inter (H m') (H m)
      rw [Finset.inter_comm] at this; omega
    have hlam_d : ∀ m' ∈ nbrs, g m' - g m = Polynomial.C (lam m') * locator (H m ∩ H m') :=
      fun m' hm' => (hlam_spec m' hm').2
    have hlam_n : ∀ m' ∈ nbrs, lam m' ≠ 0 := fun m' hm' => (hlam_spec m' hm').1
    have hsub := exchange_sum_uv_le_of_charge_cap U (H m) nbrs H (g m) g lam y a
      h2 (by omega) (hsize m hm) hU0 (hHU m hm)
      (fun m' hm' => hHU m' (hnbrs_sub hm'))
      hint_n hv_n
      hlam_d hlam_n
      (fun m' hm' => hagree m' (hnbrs_sub hm'))
      (hginj.mono hnbrs_sub)
      (hcap m hm)
    simpa [a] using hsub
  exact sum_excess_le_fullExactQ U M H j extra hHU hsize hpair hle

end Bridge

end ProximityGap.ExchangeChargeBridge
