/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Baseline occupancy of dyadic locator lists (`locator-baseline-occupancy.md`)

Standalone Mathlib-only formalization of the double-counting bound, layer deletion bounds,
binary-search monotonicity criterion, and named-field table sums from
`docs/research/proximity-gap/locator-baseline-occupancy.md`:

1. **`locator_list_counting_step`:** over `ℤ`, for `r ≤ h - 1`, `C ≤ N`, and
   `N * (t - r) ≤ (q * h - r) * C + h * (J - s * C)`, proves
   `N * (t - h + 1) ≤ ((q - 1 - s) * h + 1) * C + h * J`.
2. **`locator_layer_deletion_bound`:** if `S` is a finite set of size `s`, `U` is disjoint of size
   `q - s`, and `F` is a family of subsets of size `m` with `|T ∩ S| = j` and `|T ∩ U| = k` such
   that deleting any single element of `T ∩ S` determines `T` uniquely, then
   `j * F.card ≤ Nat.choose s (j - 1) * Nat.choose (q - s) k` (for `1 ≤ j`), and symmetrically on
   `U` for `1 ≤ k`.
3. **`locator_monotonicity_step`:** for `m h t : ℕ` with `(m + 1) * h - 1 < t` and `ΔJ ≤ m`,
   proves that moving from `N` to `N + 1` strictly increases `N * (t - h + 1) - h * J` over `ℤ`.
4. **`locator_quoted_table_sums`:** verifies the quoted order-128 and order-256 sums through
   degree `8` (`13161160` and `48151877`), agreement threshold `t = 20 * 2^22 - 1 = 83886079`,
   and the monotonicity threshold `(m + 1) * h - 1 < t` for `m ≤ 8` on order `128` (`h = 2^23`)
   and `m ≤ 18` on order `256` (`h = 2^22`).

This file does NOT formalize the finite-field fresh-signature capacities `C` (including
`C = 2,830,428` at degree `18`), the binary-search computation producing the quoted per-degree
caps, or `scripts/probes/probe_locator_baseline_occupancy.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.LocatorBaselineOccupancy

/-! ### 1. Baseline occupancy double-counting inequality -/

theorem locator_list_counting_step (q h s r t N C J : ℤ)
    (hr : r ≤ h - 1) (hCN : C ≤ N)
    (hcnt : N * (t - r) ≤ (q * h - r) * C + h * (J - s * C)) :
    N * (t - h + 1) ≤ ((q - 1 - s) * h + 1) * C + h * J := by
  have hshift : 0 ≤ (h - 1 - r) * (N - C) := mul_nonneg (by linarith) (by linarith)
  linarith

/-! ### 2. Layer deletion bound -/

theorem locator_layer_deletion_bound {α : Type*} [DecidableEq α]
    (S U : Finset α) (F : Finset (Finset α)) (j k : ℕ)
    (hdisj : Disjoint S U)
    (hsub : ∀ T ∈ F, T ⊆ S ∪ U)
    (hcardS : ∀ T ∈ F, (T ∩ S).card = j)
    (hcardU : ∀ T ∈ F, (T ∩ U).card = k)
    (huniqS : ∀ T₁ ∈ F, ∀ T₂ ∈ F, ∀ x ∈ T₁ ∩ S, ∀ y ∈ T₂ ∩ S,
      T₁.erase x = T₂.erase y → T₁ = T₂) :
    j * F.card ≤ Nat.choose S.card (j - 1) * Nat.choose U.card k := by
  classical
  let L : Finset (Finset α × Finset α) :=
    S.powersetCard (j - 1) ×ˢ U.powersetCard k
  let pairs : Finset (Finset α × α) :=
    F.biUnion fun T => (T ∩ S).image fun x => (T, x)
  have hpairs_card : pairs.card = j * F.card := by
    rw [Finset.card_biUnion]
    · have : ∀ T ∈ F, ((T ∩ S).image fun x => (T, x)).card = j := by
        intro T hT
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hcardS T hT]
      rw [Finset.sum_congr rfl this]
      simp [mul_comm]
    · intro T₁ _ T₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
      rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨_, _, h⟩
      exact (Prod.mk.inj h).1.symm
  let φ : Finset α × α → Finset α × Finset α :=
    fun p => ((p.1.erase p.2) ∩ S, p.1 ∩ U)
  have hmaps : Set.MapsTo φ pairs L := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨T, hT, hpT⟩
    rcases Finset.mem_image.mp hpT with ⟨x, hx, rfl⟩
    have hxS : x ∈ T ∩ S := hx
    have hcard_er : ((T.erase x) ∩ S).card = j - 1 := by
      have heq : (T.erase x) ∩ S = (T ∩ S).erase x := by
        ext z; simp [Finset.mem_erase, Finset.mem_inter]
      rw [heq, Finset.card_erase_of_mem hxS, hcardS T hT]
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hcard_er⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hcardU T hT⟩
  have hinj : Set.InjOn φ pairs := by
    intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_biUnion.mp hp₁ with ⟨T₁, hT₁, hpT₁⟩
    rcases Finset.mem_image.mp hpT₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_biUnion.mp hp₂ with ⟨T₂, hT₂, hpT₂⟩
    rcases Finset.mem_image.mp hpT₂ with ⟨x₂, hx₂, rfl⟩
    have hS_eq : (T₁.erase x₁) ∩ S = (T₂.erase x₂) ∩ S := (Prod.mk.inj heq).1
    have hU_eq : T₁ ∩ U = T₂ ∩ U := (Prod.mk.inj heq).2
    have her_eq : T₁.erase x₁ = T₂.erase x₂ := by
      ext z
      by_cases hzS : z ∈ S
      · have := Finset.ext_iff.mp hS_eq z
        simpa [hzS] using this
      · by_cases hzU : z ∈ U
        · have hx₁U : x₁ ≠ z := by
            intro h; subst h
            exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx₁).2 hzU
          have hx₂U : x₂ ≠ z := by
            intro h; subst h
            exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx₂).2 hzU
          have := Finset.ext_iff.mp hU_eq z
          simpa [hzU, hx₁U.symm, hx₂U.symm] using this
        · have h1 : z ∉ T₁ := fun hz =>
            (Finset.mem_union.mp (hsub T₁ hT₁ hz)).elim hzS hzU
          have h2 : z ∉ T₂ := fun hz =>
            (Finset.mem_union.mp (hsub T₂ hT₂ hz)).elim hzS hzU
          simp [h1, h2]
    have hTeq : T₁ = T₂ := huniqS T₁ hT₁ T₂ hT₂ x₁ hx₁ x₂ hx₂ her_eq
    subst hTeq
    have hx_eq : x₁ = x₂ := by
      by_contra hne
      have hmem : x₁ ∈ T₁.erase x₂ :=
        Finset.mem_erase.mpr ⟨hne, (Finset.mem_inter.mp hx₁).1⟩
      rw [← her_eq] at hmem
      exact (Finset.mem_erase.mp hmem).1 rfl
    exact Prod.ext rfl hx_eq
  have hle : pairs.card ≤ L.card := Finset.card_le_card_of_injOn φ hmaps hinj
  rw [hpairs_card] at hle
  have hLcard : L.card = Nat.choose S.card (j - 1) * Nat.choose U.card k := by
    simp [L, Finset.card_product, Finset.card_powersetCard]
  omega

/-! ### 3. Binary-search strict monotonicity step -/

theorem locator_monotonicity_step (m h t N J₁ J₂ : ℤ)
    (ht : (m + 1) * h - 1 < t) (hh : 0 ≤ h) (hJ : J₂ - J₁ ≤ m) :
    N * (t - h + 1) - h * J₁ < (N + 1) * (t - h + 1) - h * J₂ := by
  nlinarith

/-! ### 4. Quoted named-field sums and thresholds -/

theorem locator_quoted_table_sums :
    let n : ℕ := 2 ^ 30
    let t : ℕ := 20 * 2 ^ 22 - 1
    let h128 : ℕ := n / 128
    let h256 : ℕ := n / 256
    t = 83886079 ∧
    h128 = 2 ^ 23 ∧ h256 = 2 ^ 22 ∧
    1 + 1 + 15 + 37 + 133 + 1489 + 37788 + 798924 + 12322772 = 13161160 ∧
    1 + 1 + 13 + 30 + 96 + 1788 + 76662 + 2645874 + 45427412 = 48151877 ∧
    (8 + 1) * h128 - 1 < t ∧
    (18 + 1) * h256 - 1 < t := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.LocatorBaselineOccupancy
