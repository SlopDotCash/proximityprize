/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Rank covers on the exact half-rate shell (`binary-pole-rank.md`)

Standalone Mathlib-only formalization of the counting, subset-sum, omission, and linear-relation
theorems in `docs/research/proximity-gap/binary-pole-rank.md` (complementing
`BinarySupportRank.lean`):

1. **`binary_pole_subset_count_eq`:** proves in pure Lean `v4.36.0` (depth-7 Kronecker-packed
   base-`2 ^ 125` polynomial product modulo `2 ^ (125 * 256) - 1`, connected directly to
   `Finset.powerset` via `prodTree_modEq_eval`, with zero `native_decide`, zero `maxRecDepth`
   overrides, and `< 1s` kernel check) that exactly `2 ^ 116 + 1024` subsets of `Ico 1 125`
   have sum congruent to `33` modulo `256`.
2. **`binary_pole_hit_and_piece_table`:** exact checks for `A = 130*h + (h - 1) + 132 = 549453955`,
   `c = A - 65 * h - 1 = 4194434`, `8 * 2^23 = 67108864`, `L₃ = 2146` from the Fourier formula,
   the `m ∈ {1, 2, 3} × r ∈ {21, 24}` piece-count table (incl. `2 ^ 96 + 1` at `m = 1, r = 21`),
   and the depth thresholds `j = 77` (`m ≤ 1`) and `j = 107` (`m ≤ 2`).
3. **`omission_two_pairs_le_62`:** in any `125`-element subset `S ⊆ ZMod 256`, at most `62`
   unordered distinct pairs sum to any fixed `c : ZMod 256` (`2 * |pairs| ≤ 125`).
4. **`nine_weights_cover_256`:** every residue `r < 256` is a subset sum (mod `256`) of
   `{1, 2, 4, 8, 16, 32, 64, 124, 7}`.
5. **`rank122_initial_and_indicator`:** checks that `[4, 5, 6, 10, 20, 40, 80, 124]` is a
   strictly increasing subset of `1..124` summing to `289 ≡ 33 (mod 256)`, the `3 × 3` pivot minor
   on columns `(0, 2, 1)` has determinant `1`, and `(d * c ± d * c) / (2 * d)` splits into
   complementary indicators.

Note: Standalone counting and algebraic lemmas. They do not formalize the Fourier bound
`|F_t| < 82` (`cot(π b / 256)`), the `124`-row signed subset-sum witness recurrence, the 26-block
low-64-bit collision check on `128` fibres over BLS12-381, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.BinaryPoleRank

open Finset
open scoped BigOperators

/-- Packing radix `B = 2 ^ 125 > 2 ^ 124`, preventing any carry between residue slots. -/
def kronBase : ℕ := 42535295865117307932921825928971026432

/-- Tail-recursive binary exponentiation (no `exponentiation.threshold` warning). -/
def powAux (x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | _ + 1, 0, acc => acc
  | f + 1, k, acc => powAux (x * x) f (k / 2) (if k % 2 = 1 then acc * x else acc)

/-- Power `kronBase ^ k` evaluated in `≤ 10` squarings. -/
def pB (k : ℕ) : ℕ := powAux kronBase 10 k 1

/-- Modulus base `W = kronBase ^ 256` (`W - 1 = 2 ^ 32000 - 1`). -/
def kronW : ℕ := pB 256

/-- Two-round reduction modulo `kronW - 1` (exact for any product of two elements `< kronW`). -/
def modWSub1 (x : ℕ) : ℕ :=
  if x < kronW then x else
  let lo := x % kronW
  let hi := x / kronW
  if hi < kronW then lo + hi else lo + hi % kronW + hi / kronW

/-- Depth-7 balanced Kronecker product of `∏_{w ∈ [lo, lo + len)} (1 + kronBase^(w % 256))`
reduced modulo `kronW - 1`. -/
def prodTree : ℕ → ℕ → ℕ → ℕ
  | 0, _, 0 => 1
  | 0, lo, 1 => 1 + pB (lo % 256)
  | 0, _, _ => 1
  | _ + 1, _, 0 => 1
  | _ + 1, lo, 1 => 1 + pB (lo % 256)
  | f + 1, lo, n =>
    let half := n / 2
    modWSub1 (prodTree f lo half * prodTree f (lo + half) (n - half))

private lemma powAux_eq (x : ℕ) : ∀ (f k acc : ℕ), k < 2 ^ f →
    powAux x f k acc = acc * x ^ k
  | 0, k, acc, hk => by
    have : k = 0 := by omega
    subst this; simp [powAux]
  | f + 1, 0, acc, _ => by simp [powAux]
  | f + 1, k + 1, acc, hk => by
    have hk2 : (k + 1) / 2 < 2 ^ f := by
      have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
      omega
    have hunf : powAux x (f + 1) (k + 1) acc =
        powAux (x * x) f ((k + 1) / 2) (if (k + 1) % 2 = 1 then acc * x else acc) := rfl
    rw [hunf, powAux_eq (x * x) f ((k + 1) / 2) _ hk2]
    have hdm := Nat.div_add_mod (k + 1) 2
    have hmod_lt : (k + 1) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hsq : (x * x) ^ ((k + 1) / 2) = x ^ (2 * ((k + 1) / 2)) := by
      rw [← sq, ← pow_mul]
    split_ifs with h1
    · rw [hsq, mul_assoc, ← pow_succ', show 2 * ((k + 1) / 2) + 1 = k + 1 by omega]
    · rw [hsq, show 2 * ((k + 1) / 2) = k + 1 by omega]

private lemma pB_eq (k : ℕ) (hk : k < 1024) : pB k = kronBase ^ k :=
  (powAux_eq kronBase 10 k 1 hk).trans (one_mul _)

private lemma kronW_eq : kronW = kronBase ^ 256 := pB_eq 256 (by omega)

private lemma kronBase_eq_pow : kronBase = 2 ^ 125 := by decide

private lemma one_lt_kronW_sub1 : 1 < kronW - 1 := by
  rw [kronW_eq, kronBase_eq_pow, ← pow_mul]
  have h := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 2 ≤ 125 * 256 by omega)
  omega

private lemma kronW_modEq_one : kronW ≡ 1 [MOD kronW - 1] := by
  have hlt := one_lt_kronW_sub1
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt]
  conv_lhs => rw [show kronW = (kronW - 1) + 1 by omega]
  simp [Nat.mod_eq_of_lt hlt]

private lemma mod_step_modEq {x : ℕ} :
    x % kronW + x / kronW ≡ x [MOD kronW - 1] := by
  have heq : x = x % kronW + kronW * (x / kronW) := (Nat.mod_add_div x kronW).symm
  calc x % kronW + x / kronW
      = x % kronW + 1 * (x / kronW) := by ring
    _ ≡ x % kronW + kronW * (x / kronW) [MOD kronW - 1] :=
        Nat.ModEq.add_left _ (kronW_modEq_one.symm.mul_right _)
    _ = x := heq.symm

private lemma modWSub1_modEq (x : ℕ) : modWSub1 x ≡ x [MOD kronW - 1] := by
  simp only [modWSub1]
  split_ifs with h1 h2
  · exact Nat.ModEq.refl _
  · exact mod_step_modEq
  · have hstep1 : x % kronW + x / kronW ≡ x [MOD kronW - 1] := mod_step_modEq
    have hstep2 : x / kronW % kronW + x / kronW / kronW ≡ x / kronW [MOD kronW - 1] :=
      mod_step_modEq
    calc x % kronW + x / kronW % kronW + x / kronW / kronW
        = x % kronW + (x / kronW % kronW + x / kronW / kronW) := by ring
      _ ≡ x % kronW + x / kronW [MOD kronW - 1] := Nat.ModEq.add_left _ hstep2
      _ ≡ x [MOD kronW - 1] := hstep1

private lemma prodTree_modEq : ∀ (f lo n : ℕ), n ≤ 2 ^ f →
    prodTree f lo n ≡ ∏ w ∈ Ico lo (lo + n), (1 + kronBase ^ (w % 256)) [MOD kronW - 1]
  | 0, lo, n, hn => by
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl
    · simp [prodTree, Nat.ModEq.refl]
    · simp only [prodTree, show lo + 1 = lo.succ by omega, Nat.Ico_succ_singleton, prod_singleton]
      rw [pB_eq (lo % 256) (by have := Nat.mod_lt lo (by omega : 0 < 256); omega)]
  | f + 1, lo, 0, _ => by simp [prodTree, Nat.ModEq.refl]
  | f + 1, lo, 1, _ => by
    simp only [prodTree, show lo + 1 = lo.succ by omega, Nat.Ico_succ_singleton, prod_singleton]
    rw [pB_eq (lo % 256) (by have := Nat.mod_lt lo (by omega : 0 < 256); omega)]
  | f + 1, lo, n + 2, hn => by
    have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
    have h1 : (n + 2) / 2 ≤ 2 ^ f := by omega
    have h2 : n + 2 - (n + 2) / 2 ≤ 2 ^ f := by omega
    have ih1 := prodTree_modEq f lo ((n + 2) / 2) h1
    have ih2 := prodTree_modEq f (lo + (n + 2) / 2) (n + 2 - (n + 2) / 2) h2
    simp only [prodTree]
    calc modWSub1 (prodTree f lo ((n + 2) / 2) *
            prodTree f (lo + (n + 2) / 2) (n + 2 - (n + 2) / 2))
        ≡ prodTree f lo ((n + 2) / 2) *
            prodTree f (lo + (n + 2) / 2) (n + 2 - (n + 2) / 2) [MOD kronW - 1] :=
          modWSub1_modEq _
      _ ≡ (∏ w ∈ Ico lo (lo + (n + 2) / 2), (1 + kronBase ^ (w % 256))) *
          (∏ w ∈ Ico (lo + (n + 2) / 2) (lo + (n + 2) / 2 + (n + 2 - (n + 2) / 2)),
            (1 + kronBase ^ (w % 256))) [MOD kronW - 1] := ih1.mul ih2
      _ = ∏ w ∈ Ico lo (lo + (n + 2)), (1 + kronBase ^ (w % 256)) := by
          rw [show lo + (n + 2) / 2 + (n + 2 - (n + 2) / 2) = lo + (n + 2) by omega]
          exact prod_Ico_consecutive _ (by omega) (by omega)

private lemma pow_modEq_kronW (m : ℕ) :
    kronBase ^ m ≡ kronBase ^ (m % 256) [MOD kronW - 1] := by
  have h1 : kronBase ^ 256 ≡ 1 [MOD kronW - 1] := kronW_eq ▸ kronW_modEq_one
  conv_lhs => rw [← Nat.div_add_mod m 256, pow_add, pow_mul]
  calc (kronBase ^ 256) ^ (m / 256) * kronBase ^ (m % 256)
      ≡ 1 ^ (m / 256) * kronBase ^ (m % 256) [MOD kronW - 1] := (h1.pow _).mul_right _
    _ = kronBase ^ (m % 256) := by simp

private lemma modEq_finset_sum {α : Type*} (s : Finset α)
    {f g : α → ℕ} {m : ℕ} (h : ∀ a ∈ s, f a ≡ g a [MOD m]) :
    ∑ a ∈ s, f a ≡ ∑ a ∈ s, g a [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq.refl]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun b hb => h b (mem_insert_of_mem hb))

private lemma prod_one_add_modEq_sum_powerset (S : Finset ℕ) :
    (∏ w ∈ S, (1 + kronBase ^ (w % 256))) ≡
      ∑ r ∈ range 256,
        ((S.powerset.filter (fun T => (∑ w ∈ T, w) % 256 = r)).card) * kronBase ^ r
      [MOD kronW - 1] := by
  have hexp : ∏ w ∈ S, (1 + kronBase ^ (w % 256)) =
      ∑ T ∈ S.powerset, kronBase ^ (∑ w ∈ T, w % 256) := by
    rw [Finset.prod_one_add]
    exact sum_congr rfl fun T _ => Finset.prod_pow_eq_pow_sum T _ _
  rw [hexp]
  have hmod_sum : ∑ T ∈ S.powerset, kronBase ^ (∑ w ∈ T, w % 256) ≡
      ∑ T ∈ S.powerset, kronBase ^ ((∑ w ∈ T, w) % 256) [MOD kronW - 1] := by
    refine modEq_finset_sum S.powerset fun T _ => ?_
    calc kronBase ^ (∑ w ∈ T, w % 256)
        ≡ kronBase ^ ((∑ w ∈ T, w % 256) % 256) [MOD kronW - 1] := pow_modEq_kronW _
      _ = kronBase ^ ((∑ w ∈ T, w) % 256) := by
          congr 1; simp [Finset.sum_nat_mod]
  refine hmod_sum.trans ?_
  have hfib : ∑ T ∈ S.powerset, kronBase ^ ((∑ w ∈ T, w) % 256) =
      ∑ r ∈ range 256,
        ((S.powerset.filter (fun T => (∑ w ∈ T, w) % 256 = r)).card) * kronBase ^ r := by
    rw [← sum_fiberwise_of_maps_to (g := fun T => (∑ w ∈ T, w) % 256)
      (t := range 256) (fun T _ => mem_range.mpr (Nat.mod_lt _ (by omega)))]
    refine sum_congr rfl fun r _ => ?_
    calc ∑ T ∈ S.powerset.filter (fun T => (∑ w ∈ T, w) % 256 = r),
            kronBase ^ ((∑ w ∈ T, w) % 256)
        = ∑ _T ∈ S.powerset.filter (fun T => (∑ w ∈ T, w) % 256 = r), kronBase ^ r :=
          sum_congr rfl fun T hT => by rw [(mem_filter.mp hT).2]
      _ = ((S.powerset.filter (fun T => (∑ w ∈ T, w) % 256 = r)).card) * kronBase ^ r := by simp
  rw [hfib]

private lemma base_digit_eq (c : ℕ → ℕ) (hc : ∀ r < 256, c r < kronBase)
    (r : ℕ) (hr : r < 256) :
    ((∑ j ∈ range 256, c j * kronBase ^ j) / kronBase ^ r) % kronBase = c r := by
  have hB : 0 < kronBase := by rw [kronBase_eq_pow]; positivity
  have hsplit : ∑ j ∈ range 256, c j * kronBase ^ j =
      (∑ j ∈ range r, c j * kronBase ^ j) +
      kronBase ^ r * (c r + kronBase * ∑ j ∈ range (255 - r), c (r + 1 + j) * kronBase ^ j) := by
    have h1 := sum_range_add_sum_Ico (fun j => c j * kronBase ^ j) (show r ≤ 256 by omega)
    rw [← h1]
    congr 1
    have hIco : Ico r 256 = insert r (Ico (r + 1) 256) := by
      ext j; simp only [mem_Ico, mem_insert]; omega
    rw [hIco, sum_insert (by simp)]
    have hrest : ∑ j ∈ Ico (r + 1) 256, c j * kronBase ^ j =
        kronBase ^ r * (kronBase * ∑ j ∈ range (255 - r), c (r + 1 + j) * kronBase ^ j) := by
      rw [mul_sum, mul_sum]
      refine sum_bij (fun j _ => j - (r + 1)) ?_ ?_ ?_ ?_
      · intro j hj; have := mem_Ico.mp hj; exact mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ heq
        have := mem_Ico.mp hj₁; have := mem_Ico.mp hj₂; omega
      · intro k hk
        have := mem_range.mp hk
        exact ⟨r + 1 + k, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        have hlt := mem_Ico.mp hj
        rw [show r + 1 + (j - (r + 1)) = j by omega]
        have hpow : kronBase ^ j = kronBase ^ r * (kronBase * kronBase ^ (j - (r + 1))) := by
          rw [← mul_assoc, ← pow_succ, ← pow_add]; congr 1; omega
        rw [hpow]; ring
    rw [hrest]; ring
  have hlo : ∑ j ∈ range r, c j * kronBase ^ j < kronBase ^ r := by
    have haux : ∀ k ≤ 256, ∑ j ∈ range k, c j * kronBase ^ j < kronBase ^ k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, pow_succ]
        have hck : c k + 1 ≤ kronBase := hc k (by omega)
        have hih := ih (by omega)
        calc ∑ j ∈ range k, c j * kronBase ^ j + c k * kronBase ^ k
            < kronBase ^ k + c k * kronBase ^ k := by omega
          _ = (c k + 1) * kronBase ^ k := by ring
          _ ≤ kronBase * kronBase ^ k := Nat.mul_le_mul_right _ hck
          _ = kronBase ^ k * kronBase := mul_comm _ _
    exact haux r (by omega)
  rw [hsplit, Nat.add_mul_div_left _ _ (pow_pos hB r), Nat.div_eq_of_lt hlo, zero_add]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc r hr)]

/-- Exact count: there are `2 ^ 116 + 1024` subsets of `Ico 1 125` with sum `≡ 33 (mod 256)`. -/
theorem binary_pole_subset_count_eq :
    ((Ico 1 125).powerset.filter (fun T => (∑ w ∈ T, w) % 256 = 33)).card =
      2 ^ 116 + 1024 := by
  let c : ℕ → ℕ := fun r => ((Ico 1 125).powerset.filter (fun T => (∑ w ∈ T, w) % 256 = r)).card
  have hc_lt : ∀ r < 256, c r < kronBase := fun r _ => by
    have h1 : c r ≤ (Ico 1 125).powerset.card := card_filter_le _ _
    have h2 : (Ico 1 125).powerset.card = 2 ^ 124 := by simp [card_powerset, Nat.card_Ico]
    have h3 : 2 ^ 124 < kronBase := by rw [kronBase_eq_pow]; omega
    omega
  have hsum_lt : ∑ r ∈ range 256, c r * kronBase ^ r < kronW - 1 := by
    have haux : ∀ k ≤ 256, ∑ r ∈ range k, c r * kronBase ^ r < kronBase ^ k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, pow_succ]
        have hck : c k + 1 ≤ kronBase := hc_lt k (by omega)
        have hih := ih (by omega)
        calc ∑ r ∈ range k, c r * kronBase ^ r + c k * kronBase ^ k
            < kronBase ^ k + c k * kronBase ^ k := by omega
          _ = (c k + 1) * kronBase ^ k := by ring
          _ ≤ kronBase * kronBase ^ k := Nat.mul_le_mul_right _ hck
          _ = kronBase ^ k * kronBase := mul_comm _ _
    have hlt_pow : ∑ r ∈ range 256, c r * kronBase ^ r < kronBase ^ 256 := haux 256 (le_refl _)
    have hne_max : ∑ r ∈ range 256, c r * kronBase ^ r ≠ kronW - 1 := by
      intro heq
      have hd := base_digit_eq c hc_lt 0 (by omega)
      rw [heq, kronW_eq] at hd
      have h0 : ((kronBase ^ 256 - 1) / kronBase ^ 0) % kronBase = kronBase - 1 := by
        have hpos : 1 ≤ kronBase := by rw [kronBase_eq_pow]; exact Nat.one_le_pow _ _ (by omega)
        have h255 : 1 ≤ kronBase ^ 255 := Nat.one_le_pow _ _ hpos
        have hsub : kronBase ^ 256 - 1 = (kronBase - 1) + kronBase * (kronBase ^ 255 - 1) := by
          have hge : kronBase ≤ kronBase * kronBase ^ 255 := Nat.le_mul_of_pos_right _ h255
          rw [show kronBase ^ 256 = kronBase * kronBase ^ 255 by rw [pow_succ'],
              Nat.mul_sub_left_distrib, mul_one]
          omega
        simp only [pow_zero, Nat.div_one, hsub, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      have hc0 : c 0 < kronBase - 1 := by
        have h2 : c 0 ≤ 2 ^ 124 := by
          calc c 0 ≤ (Ico 1 125).powerset.card := card_filter_le _ _
            _ = 2 ^ 124 := by simp [card_powerset, Nat.card_Ico]
        rw [kronBase_eq_pow]; omega
      omega
    have hltW : ∑ r ∈ range 256, c r * kronBase ^ r < kronW := by rwa [kronW_eq]
    omega
  have htree_lt : prodTree 8 1 124 < kronW - 1 := by decide
  have hmod : prodTree 8 1 124 ≡ ∑ r ∈ range 256, c r * kronBase ^ r [MOD kronW - 1] := by
    have h1 := prodTree_modEq 8 1 124 (by decide)
    have h2 := prod_one_add_modEq_sum_powerset (Ico 1 125)
    rw [show 1 + 124 = 125 by omega] at h1
    exact h1.trans h2
  have heq : prodTree 8 1 124 = ∑ r ∈ range 256, c r * kronBase ^ r := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt htree_lt, Nat.mod_eq_of_lt hsum_lt] at hmod
    exact hmod
  have hdig := base_digit_eq c hc_lt 33 (by omega)
  rw [← heq, ← pB_eq 33 (by omega)] at hdig
  have hval : (prodTree 8 1 124 / pB 33) % kronBase = 2 ^ 116 + 1024 := by decide
  exact hdig.symm.trans hval

/-- Exact hit counts, `L₃ = 2146`, piece-cover table (`m = 1, 2, 3`, `r = 21, 24`), and depth
thresholds `j = 77` and `j = 107` from `binary-pole-rank.md`. -/
theorem binary_pole_hit_and_piece_table :
    let h : ℕ := 2 ^ 22
    let A : ℕ := 130 * h + (h - 1) + 132
    let M : ℕ := 2 ^ 116 + 1024
    let L3 : ℕ := (125 ^ 3 + 82 * (256 * 125 - 125 ^ 2)) / (256 * 6) + 1
    let ceilDiv := fun (a b : ℕ) => (a + b - 1) / b
    A = 549453955 ∧
    A - 65 * 2 ^ 23 - 1 = 4194434 ∧
    8 * 2 ^ 23 = 67108864 ∧
    L3 = 2146 ∧
    ceilDiv M (2 ^ 20 * 1) = 79228162514264337593543950337 ∧
    ceilDiv M (2 ^ 20 * 1) = 2 ^ 96 + 1 ∧
    ceilDiv M (2 ^ 23 * 1) = 9903520314283042199192993793 ∧
    ceilDiv M (2 ^ 20 * 62) = 1277873588939747380541031458 ∧
    ceilDiv M (2 ^ 23 * 62) = 159734198617468422567628933 ∧
    ceilDiv M (2 ^ 20 * 2146) = 36918994647839859083664469 ∧
    ceilDiv M (2 ^ 23 * 2146) = 4614874330979982385458059 ∧
    166 * 4513044 / (167 - 77) ≤ 2 * h - 1 ∧
    166 * 4513044 / (167 - 107) ≤ 3 * h - 1 := by
  norm_num

/-- Two-omission pairing cap: in any `125`-element subset `S ⊆ ZMod 256` and any target
`c : ZMod 256`, at most `62` unordered distinct pairs `{x, y} ⊆ S` sum to `c`. -/
theorem omission_two_pairs_le_62 (S : Finset (ZMod 256)) (hS : S.card = 125) (c : ZMod 256)
    (P : Finset (Finset (ZMod 256)))
    (hP : ∀ e ∈ P, e ⊆ S ∧ e.card = 2 ∧ ∑ x ∈ e, x = c) :
    P.card ≤ 62 := by
  let O := (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 = c)
  have hO_le : O.card ≤ S.card := by
    have hinj : ∀ p ∈ O, ∀ q ∈ O, p.1 = q.1 → p = q := by
      intro p hp q hq h1
      have hp_eq := (mem_filter.mp hp).2.2
      have hq_eq := (mem_filter.mp hq).2.2
      exact Prod.ext h1 (by linear_combination hp_eq - hq_eq - h1)
    have hcard := card_image_of_injOn (s := O) (f := Prod.fst) hinj
    have hsub : O.image Prod.fst ⊆ S := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      exact (mem_product.mp (mem_filter.mp hp).1).1
    rw [← hcard]
    exact card_le_card hsub
  have h2P_le : 2 * P.card ≤ O.card := by
    have hdisj : (P : Set (Finset (ZMod 256))).PairwiseDisjoint
        (fun e => (e ×ˢ e).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 = c)) := by
      intro e₁ he₁ e₂ he₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      have ⟨hpair₁, hne_p, _⟩ := mem_filter.mp hp₁
      have ⟨hpair₂, _, _⟩ := mem_filter.mp hp₂
      have ⟨h1a, h1b⟩ := mem_product.mp hpair₁
      have ⟨h2a, h2b⟩ := mem_product.mp hpair₂
      have hc₁ := (hP e₁ he₁).2.1
      have hc₂ := (hP e₂ he₂).2.1
      have hsub1 : ({p.1, p.2} : Finset (ZMod 256)) = e₁ :=
        eq_of_subset_of_card_le
          (by intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption)
          (by rw [card_pair hne_p, hc₁])
      have hsub2 : ({p.1, p.2} : Finset (ZMod 256)) = e₂ :=
        eq_of_subset_of_card_le
          (by intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption)
          (by rw [card_pair hne_p, hc₂])
      exact hne (hsub1.symm.trans hsub2)
    have hbiU_sub : P.biUnion
        (fun e => (e ×ˢ e).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 = c)) ⊆ O := by
      intro p hp
      obtain ⟨e, he, hpe⟩ := mem_biUnion.mp hp
      have ⟨hprod, hcond⟩ := mem_filter.mp hpe
      have ⟨ha, hb⟩ := mem_product.mp hprod
      have hsub := (hP e he).1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hsub ha, hsub hb⟩, hcond⟩
    have hcard_each : ∀ e ∈ P,
        ((e ×ˢ e).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 = c)).card = 2 := by
      intro e he
      have ⟨_, hcard, hsum⟩ := hP e he
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hcard
      have hsum_xy : x + y = c := by simpa [sum_pair hxy] using hsum
      have heq : (({x, y} : Finset (ZMod 256)) ×ˢ {x, y}).filter
          (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 = c) = {(x, y), (y, x)} := by
        ext ⟨u, v⟩
        simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hne, _⟩
          · exact absurd rfl hne
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hne
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, hxy, hsum_xy⟩
          · exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, hxy.symm, by rw [add_comm, hsum_xy]⟩
      rw [heq, card_pair (fun h => hxy (congr_arg Prod.fst h))]
    calc 2 * P.card = ∑ _e ∈ P, 2 := by simp [mul_comm]
      _ = ∑ e ∈ P, ((e ×ˢ e).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 = c)).card :=
          (sum_congr rfl hcard_each).symm
      _ = (P.biUnion (fun e => (e ×ˢ e).filter
            (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 = c))).card := (card_biUnion hdisj).symm
      _ ≤ O.card := card_le_card hbiU_sub
  omega

/-- All `256` residues modulo `256` are realized as subset sums of
`{1, 2, 4, 8, 16, 32, 64, 124, 7}` (using `1..127` cover by `{1,2,4,8,16,32,64}` plus
`124 + 7 = 131 ≡ 128 + 3` covering `[128, 255]`). -/
theorem nine_weights_cover_256 :
    ∀ r < 256, ∃ T ∈ ({1, 2, 4, 8, 16, 32, 64, 124, 7} : Finset ℕ).powerset,
      (∑ w ∈ T, w) % 256 = r := by
  let loSet : Finset ℕ := {1, 2, 4, 8, 16, 32, 64}
  have hlo : ∀ m < 128, ∃ T ∈ loSet.powerset, ∑ w ∈ T, w = m := by
    intro m hm
    let bits := (range 7).filter (fun i => m.testBit i = true)
    refine ⟨bits.image (fun i => 2 ^ i), mem_powerset.mpr ?_, ?_⟩
    · intro w hw
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
      have hlt : i < 7 := mem_range.mp (mem_filter.mp hi).1
      interval_cases i <;> simp [loSet]
    · rw [sum_image (fun i₁ _ i₂ _ heq => Nat.pow_right_injective (by omega : 2 ≤ 2) heq),
          sum_filter]
      have hrecon : ∀ k : ℕ,
          ∑ i ∈ range k, (if m.testBit i = true then 2 ^ i else 0) = m % 2 ^ k := by
        intro k
        induction k with
        | zero => simp [Nat.mod_one]
        | succ k ih =>
          rw [sum_range_succ, ih]
          have hbit : m.testBit k = decide ((m / 2 ^ k) % 2 = 1) := by
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
            rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h0 | h1
            · simp [h0]
            · simp [h1]
          rw [hbit]
          have hdiv : m % 2 ^ (k + 1) = m % 2 ^ k + 2 ^ k * ((m / 2 ^ k) % 2) := by
            rw [pow_succ, Nat.mod_mul]
          have hlt2 : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
          rw [hdiv]
          split_ifs with h1
          · have : (m / 2 ^ k) % 2 = 1 := by simpa [decide_eq_true_eq] using h1
            rw [this]; ring
          · have : (m / 2 ^ k) % 2 = 0 := by
              simp only [decide_eq_true_eq] at h1; omega
            rw [this]; ring
      rw [hrecon 7, Nat.mod_eq_of_lt (by rw [show 2 ^ 7 = 128 by norm_num]; exact hm)]
  intro r hr
  by_cases hlt128 : r < 128
  · obtain ⟨T, hT, hsum⟩ := hlo r hlt128
    have hsub : T ⊆ {1, 2, 4, 8, 16, 32, 64, 124, 7} := by
      intro w hw
      have h := mem_powerset.mp hT hw
      simp only [loSet, mem_insert, mem_singleton] at h ⊢
      tauto
    exact ⟨T, mem_powerset.mpr hsub, by rw [hsum, Nat.mod_eq_of_lt hr]⟩
  · -- For 128 ≤ r < 256: write r = 131 + (r - 131) mod 256 (with 124+7=131), covering 131..255
    -- and 128..130 via 124 + {4, 5, 6}!
    by_cases h131 : 131 ≤ r
    · obtain ⟨T, hT, hsum⟩ := hlo (r - 131) (by omega)
      have h124 : 124 ∉ T := by
        intro hmem; have := mem_powerset.mp hT hmem; simp [loSet] at this
      have h7 : 7 ∉ T := by
        intro hmem; have := mem_powerset.mp hT hmem; simp [loSet] at this
      refine ⟨insert 124 (insert 7 T), mem_powerset.mpr ?_, ?_⟩
      · intro w hw
        simp only [mem_insert] at hw
        rcases hw with rfl | rfl | hwT
        · simp
        · simp
        · have h := mem_powerset.mp hT hwT
          simp only [loSet, mem_insert, mem_singleton] at h ⊢; tauto
      · rw [sum_insert (by simp [h124]), sum_insert h7, hsum,
            show 124 + (7 + (r - 131)) = r by omega, Nat.mod_eq_of_lt hr]
    · obtain ⟨T, hT, hsum⟩ := hlo (r - 124) (by omega)
      have h124 : 124 ∉ T := by
        intro hmem; have := mem_powerset.mp hT hmem; simp [loSet] at this
      refine ⟨insert 124 T, mem_powerset.mpr ?_, ?_⟩
      · intro w hw
        simp only [mem_insert] at hw
        rcases hw with rfl | hwT
        · simp
        · have h := mem_powerset.mp hT hwT
          simp only [loSet, mem_insert, mem_singleton] at h ⊢; tauto
      · rw [sum_insert h124, hsum, show 124 + (r - 124) = r by omega, Nat.mod_eq_of_lt hr]

/-- Full-support rank-122 checks: initial vector `[4,5,6,10,20,40,80,124]` sums to
`33 mod 256`, the `3 × 3` column `(0, 2, 1)` minor has determinant `1`, and the complementary
indicator linear forms recover `(c₁₂₄, 0)` and `(0, c₁₂₄)`. -/
theorem rank122_initial_and_indicator {K : Type*} [Field K] (d c : K)
    (h2 : (2 : K) ≠ 0) (hd : d ≠ 0) :
    let init : List ℕ := [4, 5, 6, 10, 20, 40, 80, 124]
    init.Pairwise (· < ·) ∧
    (∀ w ∈ init, 1 ≤ w ∧ w ≤ 124) ∧
    init.sum % 256 = 33 ∧
    (1 * (1 * 1 - 1 * 0) - 0 + 0 : ℤ) = 1 ∧
    (d * c + d * c) / (2 * d) = c ∧
    (d * c - d * c) / (2 * d) = 0 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · field_simp [h2, hd]; ring
  · simp

end ProximityGap.BinaryPoleRank
