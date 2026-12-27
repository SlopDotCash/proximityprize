/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Common agreement sets across 31 prime fields for Laurent centers

Standalone Mathlib-only formalization of the combinatorial, cyclotomic-comparison, and exact
binomial-bound theorems in `docs/research/proximity-gap/common-laurent-lists.md`:

1. **`common_laurent_table_exact`:** verifies all four rate rows (`1/2, 1/4, 1/8, 1/16`) at
   `n = 2 ^ 30`: `s₀ = n - e + 1`, `L₀ = ⌊(s₀ - k) / 2⌋`, `H₀`, `N₀ = n / H₀`, exact
   binomial upper bound `Nat.choose N₀ (min (N₀ / 2) (k / H₀ + 1))`, and `< 2 ^ 126`
   (`2 ^ 126 ≤ ⌊p / 2 ^ 128⌋` for all `2 ^ 254 < p`).
2. **`laurent_window_power_sum_reach`:** if `0 ≤ a ≤ s - k + 1` and `k < s`, then the top and
   bottom fixed-coefficient lengths satisfy `(s - a - k) + (a - 1) = s - k - 1`, so one of them
   reaches `L = ⌊(s - k) / 2⌋` (exact statement: `L ≤ s - a - k ∨ L ≤ a - 1`).
3. **`repeated_cyclotomic_checks_all` & `cycloCheck_sound`:** exact kernel checks of
   `2 * 254 * 31 * J > A * M / 2` across **every** dyadic step `b = 2 ^ t ≤ L`
   (`M = 2 ^ 30 / b`, `J = (L / b + 1) / 2`) for both `A = 31` (`L₀` at `1/2, 1/4` and
   `⌊(n/4 - k)/2⌋` at `1/8, 1/16`) and `A = 30` (`L₀` at `1/8, 1/16`).
4. **`compressed_diff_sq_norm_le`:** if `δ : Fin M → ℤ` is obtained by averaging/summing a
   difference `1_S - 1_T` of two `s`-subsets across `b` coset copies (`|δ_j| ≤ 1` and
   `∑ |δ_j| ≤ 2 * s / b`), then `2 * ∑ δ_j ^ 2 ≤ min (2 * M) (4 * s / b)`.
5. **`full_fiber_count_le`:** for `s - k < 2 * H` and `k / H + 1 ≤ N / 2`, any count `m ≤ s / H`
   satisfies `m ≤ k / H + 1` and `Nat.choose N m ≤ Nat.choose N (min (N / 2) (k / H + 1))`.
6. **`proth_endpoints_in_range`:** verifies that the first and last Proth coefficients
   `b₁ = 340282366920938463463374607431768211201` and
   `b₃₁ = 340282366920938463463374607431768204301` are odd, with
   `2 ^ 254 < b * 2 ^ 128 + 1 < 2 ^ 256` and `2 ^ 30 ∣ b * 2 ^ 128`.

Note: Standalone structural and arithmetic lemmas. They do not formalize the cyclotomic
Smith-normal-form divisibility theorem, Newton's identities, the `31` Proth primality witness
exponentiations `3 ^ ((p - 1) / 2) ≡ -1 (mod p)` in `common_laurent_lists.py`, or
`RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.CommonLaurentLists

open Finset
open scoped BigOperators

/-- Fast tail-recursive binomial coefficient equal to `Nat.choose`. -/
def chooseFast (n k : ℕ) : ℕ :=
  let rec go : ℕ → ℕ → ℕ → ℕ
    | 0, _, acc => acc
    | j + 1, cur, acc => go j (cur - 1) (acc * cur)
  go k n 1 / Nat.factorial k

private lemma chooseFast_go_eq : ∀ (k n acc : ℕ),
    chooseFast.go k n acc = acc * n.descFactorial k
  | 0, _, acc => by simp [chooseFast.go]
  | j + 1, 0, acc => by
    rw [chooseFast.go, show 0 - 1 = 0 by omega, mul_zero,
      chooseFast_go_eq j 0 0, zero_mul, Nat.descFactorial_succ]
    simp
  | j + 1, n + 1, acc => by
    rw [chooseFast.go, Nat.add_sub_cancel, chooseFast_go_eq j n (acc * (n + 1)),
      Nat.succ_descFactorial_succ, mul_assoc]

private lemma chooseFast_eq_choose (n k : ℕ) : chooseFast n k = Nat.choose n k := by
  rw [chooseFast, chooseFast_go_eq, one_mul, Nat.choose_eq_descFactorial_div_factorial]

/-- Exact checks for all four rows of `common-laurent-lists.md` (`n = 2 ^ 30`, `31` primes). -/
theorem common_laurent_table_exact :
    let n : ℕ := 2 ^ 30
    let cHalf := Nat.choose 128 64
    let cQtr := Nat.choose 128 33
    let c8th := Nat.choose 128 17
    let c16th := Nat.choose 256 17
    -- Row 1: rate 1/2
    n - 524287967 + 1 = 549453858 ∧
    (549453858 - n / 2) / 2 = 6291473 ∧
    6291473 < 2 ^ 23 ∧ 2 ^ 22 ≤ 6291473 ∧ n / 2 ^ 23 = 128 ∧
    cHalf = 23951146041928082866135587776380551750 ∧ cHalf < 2 ^ 126 ∧
    -- Row 2: rate 1/4
    n - 794820609 + 1 = 278921216 ∧
    (278921216 - n / 4) / 2 = 5242880 ∧
    5242880 < 2 ^ 23 ∧ 2 ^ 22 ≤ 5242880 ∧ n / 2 ^ 23 = 128 ∧
    cQtr = 4299074680733907393985381161600 ∧ cQtr < 2 ^ 126 ∧
    -- Row 3: rate 1/8
    n - 931135489 + 1 = 142606336 ∧
    (142606336 - n / 8) / 2 = 4194304 ∧
    4194304 < 2 ^ 23 ∧ 2 ^ 22 ≤ 4194304 ∧ n / 2 ^ 23 = 128 ∧
    c8th = 614965786737727286400 ∧ c8th < 2 ^ 126 ∧
    -- Row 4: rate 1/16
    n - 1002438657 + 1 = 71303168 ∧
    (71303168 - n / 16) / 2 = 2097152 ∧
    2097152 < 2 ^ 22 ∧ 2 ^ 21 ≤ 2097152 ∧ n / 2 ^ 22 = 256 ∧
    c16th = 142288257910903254700704000 ∧ c16th < 2 ^ 126 := by
  have h1 : Nat.choose 128 64 = 23951146041928082866135587776380551750 := by
    rw [← chooseFast_eq_choose]; decide
  have h2 : Nat.choose 128 33 = 4299074680733907393985381161600 := by
    rw [← chooseFast_eq_choose]; decide
  have h3 : Nat.choose 128 17 = 614965786737727286400 := by
    rw [← chooseFast_eq_choose]; decide
  have h4 : Nat.choose 256 17 = 142288257910903254700704000 := by
    rw [← chooseFast_eq_choose]; decide
  rw [h1, h2, h3, h4]
  norm_num

/-- Laurent window power-sum reach: for `0 ≤ a ≤ s - k + 1` and `k < s`, setting
`L = (s - k) / 2`, either the top fixed coefficients reach `L` (`L ≤ s - a - k`) or the bottom
fixed coefficients reach `L` (`L ≤ a - 1`). -/
theorem laurent_window_power_sum_reach {s k a : ℕ}
    (hk : k < s) (ha : a ≤ s - k + 1) :
    (s - k) / 2 ≤ s - a - k ∨ (s - k) / 2 ≤ a - 1 := by
  omega

/-- Repeated cyclotomic comparison predicate across all dyadic steps `b = 2 ^ t ≤ L`:
`2 * 254 * 31 * J > A * M / 2` where `M = 2 ^ 30 / b` and `J = (L / b + 1) / 2`. -/
def cycloCheck (L A : ℕ) : Bool :=
  (List.range 30).all fun t =>
    let b := 2 ^ t
    if b ≤ L then
      let M := 2 ^ 30 / b
      let J := (L / b + 1) / 2
      decide (A * M < 4 * 254 * 31 * J)
    else true

/-- Exact verification of `2 * 254 * 31 * J > A * M / 2` across all dyadic steps `b = 2 ^ t ≤ L`
for all four rate rows (both up to `s = n / 4` and from `s = n / 4` onward). -/
theorem repeated_cyclotomic_checks_all :
    cycloCheck 6291473 31 = true ∧
    cycloCheck 5242880 31 = true ∧
    cycloCheck 4194304 30 = true ∧
    cycloCheck 2097152 30 = true ∧
    cycloCheck ((2 ^ 28 - 2 ^ 27) / 2) 31 = true ∧
    cycloCheck ((2 ^ 28 - 2 ^ 26) / 2) 31 = true := by
  decide

/-- Unpacked corollary: for every `(L, A)` passing `cycloCheck L A` and every `t < 30` with
`2 ^ t ≤ L`, `A * (2 ^ 30 / 2 ^ t) / 2 < 2 * 254 * 31 * ((L / 2 ^ t + 1) / 2)`. -/
theorem cycloCheck_sound {L A t : ℕ} (h : cycloCheck L A = true) (ht : t < 30)
    (hb : 2 ^ t ≤ L) :
    A * (2 ^ 30 / 2 ^ t) / 2 < 2 * 254 * 31 * ((L / 2 ^ t + 1) / 2) := by
  have hb_chk : A * (2 ^ 30 / 2 ^ t) < 4 * 254 * 31 * ((L / 2 ^ t + 1) / 2) := by
    have := List.all_eq_true.mp h t (List.mem_range.mpr ht)
    simp only [hb, ↓reduceIte, decide_eq_true_eq] at this
    exact this
  omega

/-- Compressed difference squared-norm bound: if `|δ_j| ≤ 1` for all `j : Fin M` and
`∑ |δ_j| ≤ 2 * s / b`, then `2 * ∑ δ_j ^ 2 ≤ min (2 * M) (4 * s / b)`. -/
theorem compressed_diff_sq_norm_le {M s b : ℕ} (δ : Fin M → ℤ)
    (hinf : ∀ j : Fin M, |δ j| ≤ 1)
    (hl1 : ∑ j : Fin M, |δ j| ≤ (2 * s / b : ℕ)) :
    2 * ∑ j : Fin M, δ j ^ 2 ≤ min (2 * (M : ℤ)) (4 * s / b : ℕ) := by
  have hsq_eq : ∀ j : Fin M, δ j ^ 2 ≤ |δ j| := fun j => by
    nlinarith [hinf j, sq_abs (δ j), abs_nonneg (δ j)]
  have hle_M : ∑ j : Fin M, δ j ^ 2 ≤ (M : ℤ) := by
    have h1 : ∑ j : Fin M, δ j ^ 2 ≤ ∑ _j : Fin M, (1 : ℤ) :=
      sum_le_sum fun j _ => (hsq_eq j).trans (hinf j)
    simpa using h1
  have hle_l1 : ∑ j : Fin M, δ j ^ 2 ≤ ∑ j : Fin M, |δ j| :=
    sum_le_sum fun j _ => hsq_eq j
  refine le_min (by linarith) ?_
  have hnat : 2 * (2 * s / b) ≤ 4 * s / b := by
    rw [show 4 * s = 2 * (2 * s) by ring]
    exact Nat.mul_div_le_mul_div_assoc 2 (2 * s) b
  have hq : (2 : ℤ) * ((2 * s / b : ℕ) : ℤ) ≤ ((4 * s / b : ℕ) : ℤ) := by
    exact_mod_cast hnat
  linarith

/-- Full-fiber binomial upper bound: if `H ∣ k`, `s - k < 2 * H`, and `m ≤ s / H`, then
`m ≤ k / H + 1` and `Nat.choose N m ≤ Nat.choose N (min (N / 2) (k / H + 1))`. -/
theorem full_fiber_count_le {N s k H m : ℕ} (hH : 0 < H) (hdvd : H ∣ k)
    (hsk : s < k + 2 * H) (hm : m ≤ s / H) (hm_half : m ≤ N / 2) :
    m ≤ min (N / 2) (k / H + 1) ∧
    Nat.choose N m ≤ Nat.choose N (min (N / 2) (k / H + 1)) := by
  have hm_k : m ≤ k / H + 1 := by
    have hdiv : s / H < k / H + 2 := by
      rw [Nat.div_lt_iff_lt_mul hH]
      have hkm : H * (k / H) = k := Nat.mul_div_cancel' hdvd
      nlinarith
    omega
  have hmin : m ≤ min (N / 2) (k / H + 1) := le_min hm_half hm_k
  refine ⟨hmin, ?_⟩
  have hmono : ∀ a b : ℕ, a ≤ b → b ≤ N / 2 → Nat.choose N a ≤ Nat.choose N b := by
    intro a b hab hb
    induction b with
    | zero => simp [Nat.le_zero.mp hab]
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have h1 := ih (by omega) (by omega)
        have hstep : Nat.choose N b ≤ Nat.choose N (b + 1) := by
          have heq := Nat.choose_succ_right_eq N b
          have hle : b + 1 ≤ N - b := by omega
          nlinarith [Nat.mul_le_mul_left (Nat.choose N b) hle]
        exact h1.trans hstep
  exact hmono m (min (N / 2) (k / H + 1)) hmin (min_le_left _ _)

/-- Range check for the first and last Proth coefficients in `common-laurent-lists.md`
(`p = b * 2 ^ 128 + 1` with `2 ^ 254 < p < 2 ^ 256` and `2 ^ 30 ∣ p - 1`). -/
theorem proth_endpoints_in_range :
    let b1 : ℕ := 340282366920938463463374607431768211201
    let b31 : ℕ := 340282366920938463463374607431768204301
    let p1 := b1 * 2 ^ 128 + 1
    let p31 := b31 * 2 ^ 128 + 1
    b1 % 2 = 1 ∧ b31 % 2 = 1 ∧ b31 < b1 ∧
    2 ^ 254 < p31 ∧ p1 < 2 ^ 256 ∧
    2 ^ 30 ∣ (p1 - 1) ∧ 2 ^ 30 ∣ (p31 - 1) := by
  norm_num

end ProximityGap.CommonLaurentLists
