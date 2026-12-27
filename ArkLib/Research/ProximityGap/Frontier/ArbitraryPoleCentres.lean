/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Arbitrary received words for simple pole locators

Standalone Mathlib-only formalization of the combinatorial, counting, and arithmetic lemmas in
`docs/research/proximity-gap/arbitrary-pole-centres.md`:

1. **`plotkin_distance_card_le` & `bls_plotkin_34`:** exact binary Plotkin bound: any code
   `C : Finset (Fin l → Bool)` with pairwise Hamming distance `≥ d` and `l < 2 * d` satisfies
   `C.card * (2 * d - l) ≤ 2 * d` (and `C.card ≤ 2 * d / (2 * d - l)`). Specialized at `d = 34`
   (`folding_norm_min_distance_34`: `135 < 4 * d ⟹ 34 ≤ d`) for `l ≤ 63`.
2. **`mask_bit_packing_exact`:** verifies `M * 2 ^ 63 < 2 ^ 160` for the subtree-DP mask bound
   `M = 10206486516250019296066673`.
3. **`heavy_fiber_debit_bound`, `heavy_fiber_debit_cap`, `heavy_fiber_45_debit_le`,
   `heavy_fiber_46_debit_le`, `heavy_fiber_46_free_bits`:** heavy-fiber population debit bound
   `S.card ≤ (h * U₁ + D_c * U + C₀) / R₀`, the `45h + 209R₀` and `46h + 208R₀` caps on `D_c`,
   and the `254 - s - 46 = 208 - s` free-bit count.
4. **`top_label_threshold_bound`:** exact threshold reduction for `λ_d ∈ [0, 2]` with
   `∑ λ_d ≤ J`:
   `∑ λ_d * (w_d / 512 + C * ε) ≤ (J * τ + 2 * ∑ max (w_d - τ) 0) / 512 + J * C * ε`.
5. **`opposite_root_case_split`, `root_sum_kernel_norm_cap`, `arbitrary_pole_bls_margin_exact`:**
   opposite-root `a₀` charge split (`a₀ < h / 2` vs `a₀ ≥ h / 2`), size-131 root-sum vector
   squared-norm cap `63 * 4 + 1 = 253`, and exact BLS12-381 budget margin arithmetic.

Note: Standalone structural and arithmetic lemmas. They do not formalize the mod-101 contrast-rank
tables, the subtree DP evaluation producing `U`, `U₅`, `τ`, and the doubled excess
`2052091486024250987208707401593346956920`, the `254,886`-node root-sum lattice search, the Fourier
estimate `w / 512 + C * ε`, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.ArbitraryPoleCentres

open Finset
open scoped BigOperators

/-- Hamming distance between two binary words of length `l`. -/
def hammingDist {l : ℕ} (u v : Fin l → Bool) : ℕ :=
  (univ.filter (fun i : Fin l => u i ≠ v i)).card

/-- Per-coordinate disagreement count `∑ u, ∑ v, [u i ≠ v i] = 2 * k * (|C| - k)`. -/
private lemma coord_disagree_sum {l : ℕ} (C : Finset (Fin l → Bool)) (i : Fin l) :
    ∑ u ∈ C, ∑ v ∈ C, (if u i ≠ v i then 1 else 0) =
      2 * (C.filter (fun u => u i = true)).card *
        (C.card - (C.filter (fun u => u i = true)).card) := by
  let T := C.filter (fun u => u i = true)
  let F := C.filter (fun u => u i = false)
  have hpart : T ∪ F = C := by
    ext u; simp only [T, F, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; cases hu : u i <;> simp [h]
  have hdisj : Disjoint T F := by
    rw [disjoint_left]; intro u huT huF
    have h1 := (mem_filter.mp huT).2
    have h2 := (mem_filter.mp huF).2
    simp [h1] at h2
  have hF_card : F.card = C.card - T.card := by
    have h := card_union_of_disjoint hdisj
    rw [hpart] at h; omega
  have hsum_split : ∀ g : (Fin l → Bool) → ℕ,
      ∑ x ∈ C, g x = (∑ x ∈ T, g x) + ∑ x ∈ F, g x := fun g => by
    rw [← hpart, sum_union hdisj]
  rw [hsum_split]
  have hT : ∑ u ∈ T, ∑ v ∈ C, (if u i ≠ v i then 1 else 0) = T.card * F.card := by
    refine (sum_congr rfl fun u hu => ?_).trans (by rw [sum_const, smul_eq_mul])
    have hui := (mem_filter.mp hu).2
    rw [hsum_split]
    have hTT : ∑ v ∈ T, (if u i ≠ v i then 1 else 0) = 0 :=
      sum_eq_zero fun v hv => by simp [hui, (mem_filter.mp hv).2]
    have hTF : ∑ v ∈ F, (if u i ≠ v i then 1 else 0) = F.card := by
      calc ∑ v ∈ F, (if u i ≠ v i then 1 else 0)
          = ∑ _v ∈ F, 1 := sum_congr rfl fun v hv => by simp [hui, (mem_filter.mp hv).2]
        _ = F.card := by simp
    rw [hTT, hTF, zero_add]
  have hF : ∑ u ∈ F, ∑ v ∈ C, (if u i ≠ v i then 1 else 0) = F.card * T.card := by
    refine (sum_congr rfl fun u hu => ?_).trans (by rw [sum_const, smul_eq_mul])
    have hui := (mem_filter.mp hu).2
    rw [hsum_split]
    have hFT : ∑ v ∈ T, (if u i ≠ v i then 1 else 0) = T.card := by
      calc ∑ v ∈ T, (if u i ≠ v i then 1 else 0)
          = ∑ _v ∈ T, 1 := sum_congr rfl fun v hv => by simp [hui, (mem_filter.mp hv).2]
        _ = T.card := by simp
    have hFF : ∑ v ∈ F, (if u i ≠ v i then 1 else 0) = 0 :=
      sum_eq_zero fun v hv => by simp [hui, (mem_filter.mp hv).2]
    rw [hFT, hFF, add_zero]
  rw [hT, hF, hF_card]; ring

/-- Binary Plotkin bound: a code `C ⊆ {0,1}^l` with pairwise Hamming distance `≥ d` and
`l < 2 * d` satisfies `C.card * (2 * d - l) ≤ 2 * d`. -/
theorem plotkin_distance_card_le {l d : ℕ} (C : Finset (Fin l → Bool))
    (hdist : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ hammingDist u v)
    (hl : l < 2 * d) :
    C.card * (2 * d - l) ≤ 2 * d := by
  by_cases hC0 : C.card = 0
  · simp [hC0]
  have hlower : C.card * (C.card - 1) * d ≤ ∑ u ∈ C, ∑ v ∈ C, hammingDist u v := by
    have hrow : ∀ u ∈ C, (C.card - 1) * d ≤ ∑ v ∈ C, hammingDist u v := by
      intro u hu
      have hsub : ∑ v ∈ C.erase u, d ≤ ∑ v ∈ C.erase u, hammingDist u v :=
        sum_le_sum fun v hv => hdist u hu v (mem_of_mem_erase hv) (ne_of_mem_erase hv).symm
      have hle : ∑ v ∈ C.erase u, hammingDist u v ≤ ∑ v ∈ C, hammingDist u v := by
        rw [← sum_erase_add _ _ hu]; omega
      calc (C.card - 1) * d = (C.erase u).card * d := by rw [card_erase_of_mem hu]
        _ = ∑ _v ∈ C.erase u, d := by simp
        _ ≤ ∑ v ∈ C.erase u, hammingDist u v := hsub
        _ ≤ ∑ v ∈ C, hammingDist u v := hle
    calc C.card * (C.card - 1) * d = ∑ _u ∈ C, (C.card - 1) * d := by simp [mul_assoc]
      _ ≤ ∑ u ∈ C, ∑ v ∈ C, hammingDist u v := sum_le_sum hrow
  have hswap : ∑ u ∈ C, ∑ v ∈ C, hammingDist u v =
      ∑ i : Fin l, ∑ u ∈ C, ∑ v ∈ C, (if u i ≠ v i then 1 else 0) := by
    have hdef : ∀ u v : Fin l → Bool,
        hammingDist u v = ∑ i : Fin l, (if u i ≠ v i then 1 else 0) := fun u v => by
      simp [hammingDist, card_filter]
    simp_rw [hdef]
    calc ∑ u ∈ C, ∑ v ∈ C, ∑ i : Fin l, (if u i ≠ v i then 1 else 0)
        = ∑ u ∈ C, ∑ i : Fin l, ∑ v ∈ C, (if u i ≠ v i then 1 else 0) :=
          sum_congr rfl fun u _ => sum_comm
      _ = ∑ i : Fin l, ∑ u ∈ C, ∑ v ∈ C, (if u i ≠ v i then 1 else 0) := sum_comm
  have hupper : 2 * (∑ u ∈ C, ∑ v ∈ C, hammingDist u v) ≤ l * C.card ^ 2 := by
    rw [hswap, mul_sum]
    calc ∑ i : Fin l, 2 * (∑ u ∈ C, ∑ v ∈ C, (if u i ≠ v i then 1 else 0))
        ≤ ∑ _i : Fin l, C.card ^ 2 := by
          refine sum_le_sum fun i _ => ?_
          rw [coord_disagree_sum]
          set k := (C.filter (fun u => u i = true)).card
          have hk : k ≤ C.card := card_filter_le _ _
          have hsq : (C.card - 2 * k : ℤ) ^ 2 ≥ 0 := sq_nonneg _
          zify [hk]
          nlinarith
      _ = l * C.card ^ 2 := by simp
  have hcomb : 2 * d * C.card * (C.card - 1) ≤ l * C.card ^ 2 := by
    have h1 : 2 * (C.card * (C.card - 1) * d) ≤ 2 * ∑ u ∈ C, ∑ v ∈ C, hammingDist u v :=
      Nat.mul_le_mul_left 2 hlower
    nlinarith
  have hdiv : 2 * d * (C.card - 1) ≤ l * C.card := by
    have hpos : 0 < C.card := Nat.pos_of_ne_zero hC0
    have h' : C.card * (2 * d * (C.card - 1)) ≤ C.card * (l * C.card) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left h' hpos
  zify [show 1 ≤ C.card by omega, show l ≤ 2 * d by omega] at hdiv ⊢
  nlinarith

/-- BLS Plotkin specialization at minimum distance `d = 34`: on `l ≤ 63` bits, any code with
pairwise Hamming distance `≥ 34` has size at most `⌊68 / (68 - l)⌋`. -/
theorem bls_plotkin_34 {l : ℕ} (hl : l ≤ 63) (C : Finset (Fin l → Bool))
    (hdist : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → 34 ≤ hammingDist u v) :
    C.card ≤ 68 / (68 - l) := by
  have hpos : 0 < 68 - l := by omega
  have h := plotkin_distance_card_le C hdist (by omega)
  exact (Nat.le_div_iff_mul_le hpos).mpr (by simpa using h)

/-- Folding squared-norm exclusion `135 < 4 * d` forces Hamming distance `d ≥ 34`. -/
theorem folding_norm_min_distance_34 {d : ℕ} (h : 135 < 4 * d) : 34 ≤ d := by
  omega

/-- Exact mask-packing bound `M * 2 ^ 63 < 2 ^ 160` for `M = 10206486516250019296066673`. -/
theorem mask_bit_packing_exact :
    10206486516250019296066673 * 2 ^ 63 < 2 ^ 160 := by
  norm_num

/-- Heavy-fiber debit bound: if every message in `S` satisfies `R₀ ≤ a_T + p_T + e_T`, with global
sums bounded by `h * U₁`, `C₀`, and `D_c * U`, then `S.card ≤ (h * U₁ + D_c * U + C₀) / R₀`. -/
theorem heavy_fiber_debit_bound {α : Type*} (S : Finset α)
    (a p e : α → ℕ) (h U₁ D_c U C₀ R₀ : ℕ) (hR₀ : 0 < R₀)
    (hmsg : ∀ T ∈ S, R₀ ≤ a T + p T + e T)
    (ha : ∑ T ∈ S, a T ≤ h * U₁)
    (hp : ∑ T ∈ S, p T ≤ C₀)
    (he : ∑ T ∈ S, e T ≤ D_c * U) :
    S.card ≤ (h * U₁ + D_c * U + C₀) / R₀ := by
  have hsum : S.card * R₀ ≤ h * U₁ + D_c * U + C₀ := by
    calc S.card * R₀ = ∑ _T ∈ S, R₀ := by simp
      _ ≤ ∑ T ∈ S, (a T + p T + e T) := sum_le_sum hmsg
      _ = (∑ T ∈ S, a T) + (∑ T ∈ S, p T) + ∑ T ∈ S, e T := by
          simp_rw [sum_add_distrib]
      _ ≤ h * U₁ + C₀ + D_c * U := by omega
      _ = h * U₁ + D_c * U + C₀ := by omega
  exact (Nat.le_div_iff_mul_le hR₀).mpr hsum

/-- General cap on total changed ordinary symbols across `254` ordinary fibers when at most `H`
are heavy (size `≤ h`) and the remainder are light (size `≤ R₀`). -/
theorem heavy_fiber_debit_cap {H L h R₀ : ℕ} (hR : R₀ ≤ h)
    (heavy light : Finset ℕ)
    (hcard : heavy.card + light.card = 254)
    (hH : heavy.card ≤ H)
    (hHL : H + L = 254)
    (hheavy_le : ∀ t ∈ heavy, t ≤ h)
    (hlight_le : ∀ t ∈ light, t ≤ R₀) :
    (∑ t ∈ heavy, t) + ∑ t ∈ light, t ≤ H * h + L * R₀ := by
  have h1 : ∑ t ∈ heavy, t ≤ heavy.card * h := by
    calc ∑ t ∈ heavy, t ≤ ∑ _t ∈ heavy, h := sum_le_sum hheavy_le
      _ = heavy.card * h := by simp
  have h2 : ∑ t ∈ light, t ≤ light.card * R₀ := by
    calc ∑ t ∈ light, t ≤ ∑ _t ∈ light, R₀ := sum_le_sum hlight_le
      _ = light.card * R₀ := by simp
  have hstep : heavy.card * h + light.card * R₀ ≤ H * h + L * R₀ := by
    have hdiff : light.card - L = H - heavy.card := by omega
    have hL_le : L ≤ light.card := by omega
    zify [hH, hL_le] at hdiff ⊢
    nlinarith
  omega

/-- With at most `45` heavy fibers among `254` ordinary fibers, `D_c ≤ 45 * h + 209 * R₀`. -/
theorem heavy_fiber_45_debit_le {h R₀ : ℕ} (hR : R₀ ≤ h)
    (heavy light : Finset ℕ)
    (hcard : heavy.card + light.card = 254)
    (hH : heavy.card ≤ 45)
    (hheavy_le : ∀ t ∈ heavy, t ≤ h)
    (hlight_le : ∀ t ∈ light, t ≤ R₀) :
    (∑ t ∈ heavy, t) + ∑ t ∈ light, t ≤ 45 * h + 209 * R₀ :=
  heavy_fiber_debit_cap (H := 45) (L := 209) hR heavy light hcard hH (by omega) hheavy_le hlight_le

/-- Common-root variant (`s = 131`): allowing the whole fiber over `b` plus at most `45` heavy
fibers away from `b` gives `D_c ≤ 46 * h + 208 * R₀`. -/
theorem heavy_fiber_46_debit_le {h R₀ : ℕ} (hR : R₀ ≤ h)
    (heavy light : Finset ℕ)
    (hcard : heavy.card + light.card = 254)
    (hH : heavy.card ≤ 46)
    (hheavy_le : ∀ t ∈ heavy, t ≤ h)
    (hlight_le : ∀ t ∈ light, t ≤ R₀) :
    (∑ t ∈ heavy, t) + ∑ t ∈ light, t ≤ 46 * h + 208 * R₀ :=
  heavy_fiber_debit_cap (H := 46) (L := 208) hR heavy light hcard hH (by omega) hheavy_le hlight_le

/-- Avoiding `46` heavy fibers leaves at most `254 - s - 46 = 208 - s` free orientation bits. -/
theorem heavy_fiber_46_free_bits {s : ℕ} (hs : s ≤ 208) :
    254 - s - 46 = 208 - s := by
  omega

/-- Threshold bound for top labels (`λ_d ∈ [0, 2]`, `∑ λ_d ≤ J`):
`∑ λ_d * (w_d / 512 + C * ε) ≤ (J * τ + 2 * ∑ max (w_d - τ) 0) / 512 + J * C * ε`. -/
theorem top_label_threshold_bound {α : Type*} (D : Finset α)
    (lam w : α → ℚ) (J τ C ε : ℚ)
    (hCε : 0 ≤ C * ε)
    (hlam_nn : ∀ d ∈ D, 0 ≤ lam d)
    (hlam_le : ∀ d ∈ D, lam d ≤ 2)
    (hlam_sum : ∑ d ∈ D, lam d ≤ J)
    (hτ_nn : 0 ≤ τ) :
    ∑ d ∈ D, lam d * (w d / 512 + C * ε) ≤
      (J * τ + 2 * ∑ d ∈ D, max (w d - τ) 0) / 512 + J * C * ε := by
  have hw_bound : ∑ d ∈ D, lam d * w d ≤ J * τ + 2 * ∑ d ∈ D, max (w d - τ) 0 := by
    have hsplit : ∀ d ∈ D, lam d * w d ≤ lam d * τ + 2 * max (w d - τ) 0 := fun d hd => by
      have h1 := hlam_nn d hd
      have h2 := hlam_le d hd
      have hmax1 : w d - τ ≤ max (w d - τ) 0 := le_max_left _ _
      have hmax2 : 0 ≤ max (w d - τ) 0 := le_max_right _ _
      nlinarith
    calc ∑ d ∈ D, lam d * w d
        ≤ ∑ d ∈ D, (lam d * τ + 2 * max (w d - τ) 0) := sum_le_sum hsplit
      _ = (∑ d ∈ D, lam d) * τ + 2 * ∑ d ∈ D, max (w d - τ) 0 := by
          rw [sum_add_distrib, ← sum_mul, ← mul_sum]
      _ ≤ J * τ + 2 * ∑ d ∈ D, max (w d - τ) 0 := by nlinarith
  have hmain : ∑ d ∈ D, lam d * (w d / 512 + C * ε) =
      (∑ d ∈ D, lam d * w d) / 512 + (∑ d ∈ D, lam d) * (C * ε) := by
    have h1 : ∀ d ∈ D, lam d * (w d / 512 + C * ε) =
        lam d * w d / 512 + lam d * (C * ε) := fun d _ => by ring
    rw [sum_congr rfl h1, sum_add_distrib, ← sum_div, ← sum_mul]
  rw [hmain]
  have htail : (∑ d ∈ D, lam d) * (C * ε) ≤ J * C * ε := by
    have : (∑ d ∈ D, lam d) * (C * ε) ≤ J * (C * ε) :=
      mul_le_mul_of_nonneg_right hlam_sum hCε
    linarith
  linarith

/-- Opposite-root `a₀` charge split: if `a₀ < h / 2`, then `h / 2 ≤ 132 + h - a₀`; if
`h / 2 ≤ a₀ ≤ h`, then `(h - a₀) / 132 ≤ h / (2 * 132)`. -/
theorem opposite_root_case_split {h a₀ : ℕ} (heven : h % 2 = 0) (ha₀ : a₀ ≤ h) :
    (a₀ < h / 2 → h / 2 ≤ 132 + h - a₀) ∧
    (h / 2 ≤ a₀ → (h - a₀ : ℚ) / 132 ≤ (h : ℚ) / (2 * 132)) := by
  constructor
  · intro hlt; omega
  · intro hge
    have hh : (h : ℚ) / 2 ≤ (a₀ : ℚ) := by
      have : h ≤ 2 * a₀ := by omega
      have hq : (h : ℚ) ≤ 2 * (a₀ : ℚ) := by exact_mod_cast this
      linarith
    have : (h : ℚ) - (a₀ : ℚ) ≤ (h : ℚ) / 2 := by linarith
    linarith

/-- Size-131 root-sum kernel vector squared-norm cap: `63` entries bounded by `2` and one root
entry bounded by `1` give `∑ u_j ^ 2 ≤ 63 * 4 + 1 = 253`. -/
theorem root_sum_kernel_norm_cap (u : Fin 63 → ℤ) (u₀ : ℤ)
    (hu : ∀ j : Fin 63, |u j| ≤ 2) (hu₀ : |u₀| ≤ 1) :
    (∑ j : Fin 63, u j ^ 2) + u₀ ^ 2 ≤ 253 := by
  have hsum : ∑ j : Fin 63, u j ^ 2 ≤ ∑ _j : Fin 63, (4 : ℤ) :=
    sum_le_sum fun j _ => by nlinarith [hu j, sq_abs (u j), abs_nonneg (u j)]
  have h0 : u₀ ^ 2 ≤ 1 := by nlinarith [hu₀, sq_abs u₀, abs_nonneg u₀]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  omega

/-- Exact BLS12-381 arithmetic checks from `arbitrary-pole-centres.md`:
`131 * h + 131 = 549453955`, `h / (2 * 15981) = 131`, and the largest upper bound has margin
`2718119948561001799882534384531465` below `⌊P_BLS / 2 ^ 128⌋`. -/
theorem arbitrary_pole_bls_margin_exact :
    let p : ℕ :=
      52435875175126190479447740508185965837690552500527637822603658699938581184513
    let h : ℕ := 2 ^ 22
    let B : ℕ := p / 2 ^ 128
    let upper : ℕ := 154092469502010095427022271992516993020
    let margin : ℕ := 2718119948561001799882534384531465
    131 * h + 131 = 549453955 ∧
    h / (2 * 15981) = 131 ∧
    126 + 9 = 135 ∧
    B = 154095187621958656428822154526901524485 ∧
    upper + margin = B ∧
    upper < B := by
  norm_num

end ProximityGap.ArbitraryPoleCentres
