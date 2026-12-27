/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# BLS12-381 cutoff structure for order-512 Laurent families

Standalone Mathlib-only formalization of the combinatorial, unimodality, cyclotomic-norm, and
exact arithmetic bounds in `docs/research/proximity-gap/bls-laurent-512.md`:

1. **`bls_laurent512_attainment_and_budgets`:** exact BLS12-381 sixteenth-rate checks:
   `34 * h = 71303168`, `n - 34 * h + 1 = 1002438657`,
   `⌈C(511, 33) / 512⌉ = 18679422690717907147973692250371285634721582691282 > B_BLS`, and
   `118411540967185314429919888126029732758 < 128142144397587821924948779967390922412 <`
   `137149995563929156756913504417277443111 < B_BLS`.
2. **`b0_forbidden_saving_bounds`:** for `t = 41 / 250` and `b₀ = 10133 / 10000`,
   `b₀ ^ 2 < 1 + t ^ 2` and `b₀ < 1 + t` (so both tree and exceptional forbidden sites save at
   least `b₀`).
3. **`j_mul_inv_pow_le_76` & `dStar_le_60740305`:** proves globally for ALL `j : ℕ` that
   `j * b₀ ^ (- max 0 (j - 1))` attains its unique maximum at `j = 76` (since
   `10133 / 133 ∈ (76, 77)`), giving `⌊D_*⌋ = 60740305`, and verifies `512 * n / h < 60740305`.
4. **`laurent512_C33_and_extra34_exact`:** exact integer-floor checks using the exact rational
   `D_* = 512 * 1024 + h * 76 / b₀ ^ 75 + n / 1025`:
   `⌊D_* * C_33⌋ = 98992048248566922863413026673020892086`,
   `⌊512 * C_34⌋ = 5088027477196955106491947729353815`,
   `∑_{m=0}^{33} ⌊D_* * C_m⌋ = 118411540967185314429919888126029732758`, and
   `∑_{m=0}^{40} ⌊(if m ≤ 38 then 512 else 1) * C_m⌋ = 9007851166341334831964724449886520699`.
5. **`laurent512_norm_thresholds`:** exact cyclotomic norm checks `188 ^ 64 < P_BLS ^ 2`,
   `94 ^ 32 < P_BLS`, and `(1024 / 2 ^ i) ^ (128 / 2 ^ i) < P_BLS ^ (8 / 2 ^ i)` for
   `i = 0, 1, 2, 3`.
6. **`block4_pair_mass_eq`:** exact constant-difference four-site block identity
   `(∑_{k=0}^4 C(4, k) * y ^ (2 * k)) + 2 * y ^ 4 = (1 + y ^ 2) ^ 4 + 2 * y ^ 4`.
7. **`interval16_valuation_counts`:** any `16` consecutive integers contain `8` odd, `4`
   congruent to `2 mod 4`, `2` congruent to `4 mod 8`, and `1` congruent to `8 mod 16`.

Note: Standalone structural and arithmetic lemmas. They do not formalize the `bls_laurent_512.json`
two-tree lattice certificates (`29,805,329` / `26,623,731` nodes), the 120-bit Arb collision mass
enclosure `12708 < M < 12709`, the cyclotomic Smith-normal-form divisibility theorem, the
four-coset fourth-moment DP at sizes `34–37`, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.BlsLaurent512

open Finset
open scoped BigOperators

/-- BLS12-381 scalar field modulus. -/
def blsPrime : ℕ :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513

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

/-- Exact BLS12-381 sixteenth-rate attainment and budget inequalities. -/
theorem bls_laurent512_attainment_and_budgets :
    let h : ℕ := 2 ^ 21
    let n : ℕ := 2 ^ 30
    let B : ℕ := blsPrime / 2 ^ 128
    let attain : ℕ := (Nat.choose 511 33 + 511) / 512
    let sum33 : ℕ := 118411540967185314429919888126029732758
    let full : ℕ := 128142144397587821924948779967390922412
    let extra : ℕ := 137149995563929156756913504417277443111
    34 * h = 71303168 ∧
    n - 34 * h + 1 = 1002438657 ∧
    attain = 18679422690717907147973692250371285634721582691282 ∧
    B < attain ∧
    sum33 < full ∧
    full < extra ∧
    extra < B := by
  have hc : Nat.choose 511 33 = chooseFast 511 33 := (chooseFast_eq_choose 511 33).symm
  have hval : (chooseFast 511 33 + 511) / 512 =
      18679422690717907147973692250371285634721582691282 := by decide
  rw [show (Nat.choose 511 33 + 511) / 512 = (chooseFast 511 33 + 511) / 512 by rw [hc]]
  rw [hval]
  simp only [blsPrime]
  norm_num

/-- Forbidden-site saving factors for `t = 41 / 250` and `b₀ = 10133 / 10000`. -/
theorem b0_forbidden_saving_bounds :
    let t : ℚ := 41 / 250
    let b0 : ℚ := 10133 / 10000
    b0 ^ 2 < 1 + t ^ 2 ∧ b0 < 1 + t := by
  norm_num

/-- Global unimodality: for all `j : ℕ`, `j / b₀ ^ (j - 1) ≤ 76 / b₀ ^ 75` where
`b₀ = 10133 / 10000`. -/
theorem j_mul_inv_pow_le_76 (j : ℕ) :
    let b0 : ℚ := 10133 / 10000
    (j : ℚ) / b0 ^ (j - 1) ≤ (76 : ℚ) / b0 ^ 75 := by
  intro b0
  have hb_pos : 0 < b0 := by norm_num [b0]
  have hup : ∀ k : ℕ, 1 ≤ k → k ≤ 75 →
      (k : ℚ) / b0 ^ (k - 1) ≤ ((k + 1 : ℕ) : ℚ) / b0 ^ k := by
    intro k hk1 hk75
    have hp1 : 0 < b0 ^ (k - 1) := pow_pos hb_pos _
    have hp2 : 0 < b0 ^ k := pow_pos hb_pos _
    rw [div_le_div_iff₀ hp1 hp2]
    have hpow : b0 ^ k = b0 * b0 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [hpow]
    have hcmp : (k : ℚ) * b0 ≤ ((k + 1 : ℕ) : ℚ) := by
      have hk_q : (k : ℚ) ≤ 75 := by exact_mod_cast hk75
      push_cast; norm_num [b0]; linarith
    nlinarith
  have hdn : ∀ k : ℕ, 76 ≤ k →
      ((k + 1 : ℕ) : ℚ) / b0 ^ k ≤ (k : ℚ) / b0 ^ (k - 1) := by
    intro k hk76
    have hp1 : 0 < b0 ^ k := pow_pos hb_pos _
    have hp2 : 0 < b0 ^ (k - 1) := pow_pos hb_pos _
    rw [div_le_div_iff₀ hp1 hp2]
    have hpow : b0 ^ k = b0 * b0 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [hpow]
    have hcmp : ((k + 1 : ℕ) : ℚ) ≤ (k : ℚ) * b0 := by
      have hk_q : (76 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk76
      push_cast; norm_num [b0]; linarith
    nlinarith
  by_cases h0 : j = 0
  · subst h0; simp only [Nat.cast_zero, zero_div]; positivity
  by_cases hle : j ≤ 76
  · have hstep : ∀ d : ℕ, d ≤ 75 →
        ((76 - d : ℕ) : ℚ) / b0 ^ (76 - d - 1) ≤ (76 : ℚ) / b0 ^ 75 := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := hup (76 - (d + 1)) (by omega) (by omega)
        have h2 := ih (by omega)
        have heq1 : 76 - (d + 1) + 1 = 76 - d := by omega
        have heq2 : 76 - (d + 1) = 76 - d - 1 := by omega
        rw [heq1, heq2] at h1
        exact h1.trans h2
    have h := hstep (76 - j) (by omega)
    simpa [show 76 - (76 - j) = j by omega] using h
  · have hstep : ∀ d : ℕ,
        ((76 + d : ℕ) : ℚ) / b0 ^ (76 + d - 1) ≤ (76 : ℚ) / b0 ^ 75 := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 := hdn (76 + d) (by omega)
        have heq : 76 + (d + 1) = 76 + d + 1 := by omega
        rw [heq]
        simpa [Nat.add_sub_cancel] using h1.trans ih
    have h := hstep (j - 76)
    simpa [show 76 + (j - 76) = j by omega] using h

/-- Exact value `⌊D_*⌋ = 60740305` (attained at `j = 76`) and `512 * n / h < 60740305`. -/
theorem dStar_floor_and_deficit :
    let h : ℕ := 2 ^ 21
    let n : ℕ := 2 ^ 30
    let b0 : ℚ := 10133 / 10000
    let dStar : ℚ := 512 * 1024 + (h : ℚ) * (76 / b0 ^ 75) + (n : ℚ) / 1025
    (60740305 : ℚ) ≤ dStar ∧ dStar < (60740306 : ℚ) ∧ 512 * n / h < 60740305 := by
  norm_num

/-- Exact integer floors `⌊D_* * C_33⌋`, `⌊512 * C_34⌋`, `∑_{m=0}^{33} ⌊D_* * C_m⌋`, and the
extra grid-pole sum over `m ≤ 40` (`bls_laurent_512.py`), using exact rational `D_*`. -/
theorem laurent512_C33_and_extra34_exact :
    let dNum : ℕ := (512 * 1024 * 1025 + 2 ^ 30) * 10133 ^ 75 + 1025 * 2 ^ 21 * 76 * 10000 ^ 75
    let dDen : ℕ := 1025 * 10133 ^ 75
    let floorDC : ℕ → ℕ := fun m =>
      dNum * 12709 * 291 ^ 3 * 250 ^ m / (dDen * 250 ^ 3 * 41 ^ m)
    let floorExtra : ℕ → ℕ := fun m =>
      (if m ≤ 38 then 512 else 1) * 12709 * 291 ^ 3 * 250 ^ m / (250 ^ 3 * 41 ^ m)
    floorDC 33 = 98992048248566922863413026673020892086 ∧
    floorExtra 34 = 5088027477196955106491947729353815 ∧
    (∑ m ∈ range 34, floorDC m) = 118411540967185314429919888126029732758 ∧
    (∑ m ∈ range 41, floorExtra m) =
      137149995563929156756913504417277443111 - 128142144397587821924948779967390922412 := by
  decide

/-- Exact cyclotomic norm thresholds for sizes `38–47` and `≥ 48` over BLS12-381. -/
theorem laurent512_norm_thresholds :
    188 ^ 64 < blsPrime ^ 2 ∧
    94 ^ 32 < blsPrime ∧
    1024 ^ 128 < blsPrime ^ 8 ∧
    512 ^ 64 < blsPrime ^ 4 ∧
    256 ^ 32 < blsPrime ^ 2 ∧
    128 ^ 16 < blsPrime := by
  simp only [blsPrime]
  norm_num

/-- Four-site constant-difference block pair mass identity (`bls-laurent-512.md:235–240`). -/
theorem block4_pair_mass_eq (y : ℚ) :
    (∑ k ∈ range 5, (Nat.choose 4 k : ℚ) * y ^ (2 * k)) + 2 * y ^ 4 =
      (1 + y ^ 2) ^ 4 + 2 * y ^ 4 := by
  simp only [sum_range_succ, sum_range_zero, Nat.choose]
  ring

/-- Any `16` consecutive integers contain `8` odd, `4` congruent to `2 mod 4`, `2` congruent to
`4 mod 8`, and `1` congruent to `8 mod 16`. -/
theorem interval16_valuation_counts (a : ℤ) :
    let I : Finset ℤ := Icc a (a + 15)
    (I.filter (fun j => j % 2 = 1)).card = 8 ∧
    (I.filter (fun j => j % 4 = 2)).card = 4 ∧
    (I.filter (fun j => j % 8 = 4)).card = 2 ∧
    (I.filter (fun j => j % 16 = 8)).card = 1 := by
  intro I
  have hbij : ∀ (m r : ℤ), 0 < m →
      (I.filter (fun j => j % m = r)).card =
      ((range 16).filter (fun k : ℕ => ((a + (k : ℤ)) % m = r))).card := by
    intro m r _
    refine card_bij (fun j _ => (j - a).toNat) ?_ ?_ ?_
    · intro j hj
      have ⟨hI, hm⟩ := mem_filter.mp hj
      have ⟨h1, h2⟩ := mem_Icc.mp hI
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
      rwa [show a + ↑(j - a).toNat = j by omega]
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (mem_Icc.mp (mem_filter.mp hj₁).1).1
      have h2 := (mem_Icc.mp (mem_filter.mp hj₂).1).1
      omega
    · intro k hk
      have ⟨hkr, hkm⟩ := mem_filter.mp hk
      have hlt : k < 16 := mem_range.mp hkr
      refine ⟨a + (k : ℤ), mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hkm⟩, by omega⟩
  have hmod : ∀ (m r : ℤ), 0 < m → m ∣ 16 →
      ((range 16).filter (fun k : ℕ => (a + (k : ℤ)) % m = r)).card =
      ((range 16).filter (fun k : ℕ => (a % m + (k : ℤ)) % m = r)).card := by
    intro m r _ _
    congr 1; ext k; simp only [mem_filter, and_congr_right_iff]; intro _
    rw [Int.add_emod a (k : ℤ) m, Int.add_emod (a % m) (k : ℤ) m, Int.emod_emod]
  have hcheck : ∀ (b : ℤ), 0 ≤ b → b < 16 →
      ((range 16).filter (fun k : ℕ => (b % 2 + (k : ℤ)) % 2 = 1)).card = 8 ∧
      ((range 16).filter (fun k : ℕ => (b % 4 + (k : ℤ)) % 4 = 2)).card = 4 ∧
      ((range 16).filter (fun k : ℕ => (b % 8 + (k : ℤ)) % 8 = 4)).card = 2 ∧
      ((range 16).filter (fun k : ℕ => (b % 16 + (k : ℤ)) % 16 = 8)).card = 1 := by
    intro b hb0 hb16
    interval_cases b <;> decide
  have hb := hcheck (a % 16) (Int.emod_nonneg a (by omega)) (Int.emod_lt_of_pos a (by omega))
  have ha2 : (a % 16) % 2 = a % 2 := by omega
  have ha4 : (a % 16) % 4 = a % 4 := by omega
  have ha8 : (a % 16) % 8 = a % 8 := by omega
  have ha16 : (a % 16) % 16 = a % 16 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hbij 2 1 (by omega), hmod 2 1 (by omega) (by norm_num), ← ha2]; exact hb.1
  · rw [hbij 4 2 (by omega), hmod 4 2 (by omega) (by norm_num), ← ha4]; exact hb.2.1
  · rw [hbij 8 4 (by omega), hmod 8 4 (by omega) (by norm_num), ← ha8]; exact hb.2.2.1
  · rw [hbij 16 8 (by omega), hmod 16 8 (by omega) (by norm_num), ← ha16]; exact hb.2.2.2

end ProximityGap.BlsLaurent512
