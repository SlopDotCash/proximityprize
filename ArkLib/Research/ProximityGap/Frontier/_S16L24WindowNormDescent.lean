/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.LowDegreeCenterListRigidity

/-! # Norm descent for an arbitrary window of power sums (swarm 2026-12-16, lane 24)

`LowDegreeCenterListRigidity.period_four` proves: a vector `b ∈ {-1,0,1}^n` on a dyadic
domain of order `n` whose first `n/8` positive power sums vanish in `F_p`, `p > (2n)^4`, has
period four. The written note and `grand-challenge-theory.md` §5.2 state that the same norm
descent works for every window of `K` consecutive exponents with
`K/n > log₂(2n) / (2 log₂ p)`; that general form was not formalised.

This file formalises it.

* `equal_halves_gen`: one descent step with `c` odd tests and the bare norm comparison
  `(4m)^m < p^(2c)` (no restriction `m ≤ 8c`, no `p > (2n)^4`).
* `window_period`: the full descent. If `b` is ternary, the power sums
  `u = 1, …, K` vanish (`K < n = 2^(l+r)`), and at every level `s < r` the comparison
  `(2·2^(l+r-s))^(2^(l+r-s-1)) < p^(2·c_s)` holds with `c_s = ⌊(⌊K/2^s⌋+1)/2⌋` the number of
  odd tests left at that level, then `b i = b (i mod 2^l)`.
* `window_period_dyadic`: the clean sufficient condition. For a window `K = κ·2^r` (so
  `K/n = κ/2^l`), `l ≥ 1` and `(2n)^(2^(l-1)) < p^κ` (equivalently
  `K/n > log₂(2n)/(2 log₂ p)`), the period is `2^l`.
* `window_period_dyadic_sharp`: one more level with a single test: if moreover
  `(2^(l+1))^(2^(l-1)) < p^2`, the period is `2^(l-1)`. For `κ = 1` this is exactly the
  characteristic-zero period of a window of length `n/2^l`.
* `production_sixteenth_window`: at `n = 2^30` and any prime `p > 2^248` with an element of
  order `2^30`, a ternary vector with the first `n/16` power sums zero has period `8`.
  The in-tree theorem needs the window `n/8` for period `4`; this halves the window at the
  sponsor primes (`p ≥ P_BLS > 2^254`).

What this is and is not. It is the norm band of the monomial / rational-centre list problem,
now kernel-checked down to its natural edge. It says nothing below
`K/n = log₂(2n)/(2 log₂ p)` (≈ 0.061 at `p ≈ 2^255`, ≈ 0.098 at `p ≈ 2^158`), where the
unproved band begins, and it is a statement about differences of agreement sets of centres
of low interpolation degree, not a list bound for arbitrary received words.
-/

set_option autoImplicit false
namespace ProximityGap.S16L24WindowNormDescent
open Finset
open ProximityGap.LowDegreeCenterListRigidity (eval)

private theorem split_eval {m p : ℕ} (b : ℕ → ℤ) (z : ZMod p) :
    eval b (m + m) z =
      ∑ j : Fin m, ((b j.val : ZMod p) * z ^ j.val +
        (b (j.val + m) : ZMod p) * z ^ (j.val + m)) := by
  rw [eval, sum_range_add, sum_add_distrib]
  congr 1
  · exact (Fin.sum_univ_eq_sum_range (fun i => (b i : ZMod p) * z ^ i) m).symm
  · simpa [Nat.add_comm] using
      (Fin.sum_univ_eq_sum_range (fun i => (b (i+m) : ZMod p) * z ^ (i+m)) m).symm

private theorem half_power {p m : ℕ} [Fact p.Prime] {g : ZMod p}
    (hm : 0 < m) (hg : IsPrimitiveRoot g (m + m)) : g ^ m = -1 := by
  have sq : g ^ m * g ^ m = 1 := by rw [← pow_add, hg.pow_eq_one]
  have hz : (g ^ m - 1) * (g ^ m + 1) = 0 := by linear_combination sq
  rcases mul_eq_zero.mp hz with h | h
  · exact False.elim (hg.pow_ne_one_of_pos_of_lt hm.ne' (by omega) (sub_eq_zero.mp h))
  · exact eq_neg_of_add_eq_zero_left h

private theorem two_ne_zero_of_root {p m : ℕ} [Fact p.Prime] {g : ZMod p}
    (hm : 0 < m) (hg : IsPrimitiveRoot g (m + m)) : (2 : ZMod p) ≠ 0 := by
  intro h2
  have hneg : g ^ m = -1 := half_power hm hg
  have hne : g ^ m ≠ 1 := hg.pow_ne_one_of_pos_of_lt hm.ne' (by omega)
  apply hne
  rw [hneg]
  linear_combination (-1 : ZMod p) * h2

private theorem descend_eval {m p : ℕ} (b : ℕ → ℤ) {z : ZMod p}
    (half : ∀ i < m, b i = b (i + m)) (hz : z ^ m = 1) :
    eval b (m+m) z = 2 * eval b m z := by
  rw [split_eval, eval, ← Fin.sum_univ_eq_sum_range, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← half i.val i.isLt, pow_add, hz, mul_one, two_mul]

/-- One dyadic descent step with `c` odd tests and the bare norm comparison. -/
theorem equal_halves_gen {p k c : ℕ} [Fact p.Prime] (b : ℕ → ℤ) {g : ZMod p}
    (hg : IsPrimitiveRoot g (2 ^ k + 2 ^ k))
    (bounds : ∀ i < 2 ^ k + 2 ^ k, -1 ≤ b i ∧ b i ≤ 1)
    (hcm : c ≤ 2 ^ k)
    (large : (4 * 2 ^ k) ^ (2 ^ k) < p ^ (2 * c))
    (tests : ∀ j < c, eval b (2 ^ k + 2 ^ k) (g ^ (2 * j + 1)) = 0) :
    ∀ j < 2^k, b j = b (j + 2^k) := by
  let m := 2^k
  let a (j : Fin m) : ℤ := b j.val - b (j.val + m)
  let node (j : Fin m) := g ^ (2*j.val+1)
  let emb : Fin c ↪ Fin m := ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hcm⟩,
    fun _ _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)⟩
  let S := (univ : Finset (Fin c)).map emb
  have card : S.card = c := by simp [S]
  have inj : Function.Injective node := by
    intro i j e
    have hi := i.isLt
    have hj := j.isLt
    have eq := hg.pow_inj (i := 2*i.val+1) (j := 2*j.val+1)
      (by change 2*i.val+1 < m+m; omega) (by change 2*j.val+1 < m+m; omega) e
    exact Fin.ext (by omega)
  have odd (j : Fin m) : (node j)^m = -1 := by
    calc (node j)^m = (g^m)^(2*j.val+1) := by
           simp only [node, ← pow_mul, Nat.mul_comm (2*j.val+1) m]
         _ = -1 := by rw [half_power (by positivity) hg, pow_succ, pow_mul]; simp
  have energy : ∑ j, (a j)^2 ≤ ((4*m : ℕ) : ℤ) := by
    calc ∑ j, (a j)^2 ≤ ∑ _ : Fin m, (4 : ℤ) := by
           apply sum_le_sum
           intro j _
           obtain ⟨h₁,h₂⟩ := bounds j.val (by change j.val < m+m; have := j.isLt; omega)
           obtain ⟨h₃,h₄⟩ := bounds (j.val+m) (by change j.val+m < m+m; have := j.isLt; omega)
           have lo : 0 ≤ 2 + a j := by dsimp [a]; omega
           have hi : 0 ≤ 2 - a j := by dsimp [a]; omega
           nlinarith [mul_nonneg lo hi]
         _ = _ := by simp; ring
  have comparison : (4*m)^m < p^(2*S.card) := by rw [card]; exact large
  have zero := DyadicFoldedNorm.zero_of_moments (k := k) a node inj S (fun j _ => odd j)
    (by
      intro j hj
      obtain ⟨i, _, rfl⟩ := mem_map.mp hj
      rw [show (∑ v, (a v : ZMod p)*(node (emb i))^v.val) = _ from
        DyadicFoldedNorm.fold_eval (fun v => b v.val) (fun v => b (v.val+m)) _ (odd (emb i)),
        ← split_eval]
      exact tests i.val i.isLt) energy comparison
  intro j hj
  exact sub_eq_zero.mp (congrFun zero ⟨j,hj⟩)

/-- Number of odd tests `u ≤ K / 2^s` left at descent level `s`. -/
def oddTests (K s : ℕ) : ℕ := (K / 2 ^ s + 1) / 2

/-- **Norm descent for an arbitrary window.** A ternary vector on a dyadic domain of order
`2^(l+r)` whose power sums `u = 1, …, K` vanish has period `2^l`, provided the norm
comparison holds at each of the `r` descent levels. -/
theorem window_period {p : ℕ} [Fact p.Prime] (l : ℕ) :
    ∀ (r K : ℕ) (b : ℕ → ℤ) (g : ZMod p),
    IsPrimitiveRoot g (2 ^ (l + r)) →
    (∀ i < 2 ^ (l + r), -1 ≤ b i ∧ b i ≤ 1) →
    K < 2 ^ (l + r) →
    (∀ s < r, (2 * 2 ^ (l + r - s)) ^ (2 ^ (l + r - s - 1)) < p ^ (2 * oddTests K s)) →
    (∀ u, 0 < u → u ≤ K → eval b (2 ^ (l + r)) (g ^ u) = 0) →
    ∀ i < 2 ^ (l + r), b i = b (i % 2 ^ l) := by
  intro r
  induction r with
  | zero =>
    intro K b g _ _ _ _ _ i hi
    rw [Nat.mod_eq_of_lt (by simpa using hi)]
  | succ r ih =>
    intro K b g hg bounds hK large tests
    let m := 2 ^ (l + r)
    have full : 2 ^ (l + (r + 1)) = m + m := by
      change 2 ^ (l + (r+1)) = 2^(l+r) + 2^(l+r)
      rw [← Nat.add_assoc, pow_succ, Nat.mul_two]
    rw [full] at hg bounds hK tests ⊢
    have mpos : 0 < m := by dsimp [m]; positivity
    -- top level
    have large0 : (4 * 2 ^ (l + r)) ^ (2 ^ (l + r)) < p ^ (2 * ((K + 1) / 2)) := by
      have h := large 0 (by omega)
      have e2 : l + (r + 1) - 0 - 1 = l + r := by omega
      have e1 : l + (r + 1) - 0 = l + r + 1 := by omega
      have e3 : 2 * 2 ^ (l + r + 1) = 4 * 2 ^ (l + r) := by rw [pow_succ]; ring
      have e4 : oddTests K 0 = (K + 1) / 2 := by simp [oddTests]
      rw [e2, e1, e3, e4] at h
      exact h
    have half := equal_halves_gen (k := l + r) (c := (K + 1) / 2) b hg bounds
      (by change (K+1)/2 ≤ m; omega) large0
      (fun j hj => tests _ (by omega) (by omega))
    have root : IsPrimitiveRoot (g^2) m := by
      have hd : 2 ∣ m+m := ⟨m, by omega⟩
      have eq : (m+m)/2=m := by omega
      simpa only [eq] using hg.pow_of_dvd (by decide : 2 ≠ 0) hd
    have two := two_ne_zero_of_root mpos hg
    have down : ∀ v, 0 < v → v ≤ K / 2 → eval b (2 ^ (l + r)) ((g^2)^v) = 0 := by
      intro v hv h
      have hz : ((g^2)^v)^m = 1 := by
        rw [← pow_mul, Nat.mul_comm v m, pow_mul, root.pow_eq_one, one_pow]
      have z := tests (2*v) (by omega) (by omega)
      rw [pow_mul, descend_eval b half hz] at z
      exact (mul_eq_zero.mp z).resolve_left two
    have largeIH : ∀ s < r, (2 * 2 ^ (l + r - s)) ^ (2 ^ (l + r - s - 1)) <
        p ^ (2 * oddTests (K / 2) s) := by
      intro s hs
      have h := large (s + 1) (by omega)
      have f1 : l + (r + 1) - (s + 1) = l + r - s := by omega
      rw [f1] at h
      have f2 : oddTests K (s + 1) = oddTests (K / 2) s := by
        simp only [oddTests, pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ s) 2]
      rwa [f2] at h
    have prev := ih (K / 2) b (g^2) root (fun i hi => bounds i (by omega))
      (by change K / 2 < m; omega) largeIH down
    have mult : 2 ^ l ∣ m := ⟨2 ^ r, by dsimp [m]; rw [pow_add]⟩
    intro i hi
    by_cases low : i < m
    · exact prev i low
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt low)
      have hj : j < m := by omega
      calc b (m+j) = b j := by simpa [Nat.add_comm] using (half j hj).symm
           _ = b (j % 2 ^ l) := prev j hj
           _ = b ((m+j) % 2 ^ l) := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd mult]; simp

/-- The level comparison follows from the single top-level inequality
`(2n)^(2^(l-1)) < p^κ` for a dyadic window `K = κ·2^r`. -/
theorem level_comparison {p : ℕ} (l r κ : ℕ) (hl : 1 ≤ l)
    (top : (2 * 2 ^ (l + r)) ^ (2 ^ (l - 1)) < p ^ κ) :
    ∀ s < r, (2 * 2 ^ (l + r - s)) ^ (2 ^ (l + r - s - 1)) <
      p ^ (2 * oddTests (κ * 2 ^ r) s) := by
  intro s hs
  obtain ⟨t, rfl⟩ : ∃ t, r = s + 1 + t := ⟨r - s - 1, by omega⟩
  have hexp : 2 ^ (l + (s + 1 + t) - s - 1) = 2 ^ (l - 1) * 2 ^ (t + 1) := by
    rw [← pow_add]; congr 1; omega
  have hodd : oddTests (κ * 2 ^ (s + 1 + t)) s = κ * 2 ^ t := by
    have : κ * 2 ^ (s + 1 + t) / 2 ^ s = 2 * (κ * 2 ^ t) := by
      rw [show s + 1 + t = s + (t + 1) by omega, pow_add, show κ * (2 ^ s * 2 ^ (t + 1)) =
        2 ^ s * (2 * (κ * 2 ^ t)) by ring]
      exact Nat.mul_div_cancel_left _ (by positivity)
    simp only [oddTests, this]
    omega
  rw [hexp, hodd]
  have base : 2 * 2 ^ (l + (s + 1 + t) - s) ≤ 2 * 2 ^ (l + (s + 1 + t)) :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  calc (2 * 2 ^ (l + (s + 1 + t) - s)) ^ (2 ^ (l - 1) * 2 ^ (t + 1))
        ≤ (2 * 2 ^ (l + (s + 1 + t))) ^ (2 ^ (l - 1) * 2 ^ (t + 1)) :=
          Nat.pow_le_pow_left base _
    _ = ((2 * 2 ^ (l + (s + 1 + t))) ^ (2 ^ (l - 1))) ^ (2 ^ (t + 1)) := by rw [pow_mul]
    _ < (p ^ κ) ^ (2 ^ (t + 1)) := Nat.pow_lt_pow_left top (by positivity)
    _ = p ^ (2 * (κ * 2 ^ t)) := by rw [← pow_mul]; congr 1; rw [pow_succ]; ring

/-- **Dyadic window.** With `n = 2^(l+r)`, `K = κ·2^r < n` (so `K/n = κ/2^l`) and
`(2n)^(2^(l-1)) < p^κ`, a ternary vector with vanishing power sums `1, …, K` has period `2^l`. -/
theorem window_period_dyadic {p : ℕ} [Fact p.Prime] (l r κ : ℕ) (hl : 1 ≤ l)
    (b : ℕ → ℤ) (g : ZMod p) (hg : IsPrimitiveRoot g (2 ^ (l + r)))
    (bounds : ∀ i < 2 ^ (l + r), -1 ≤ b i ∧ b i ≤ 1)
    (hK : κ * 2 ^ r < 2 ^ (l + r))
    (top : (2 * 2 ^ (l + r)) ^ (2 ^ (l - 1)) < p ^ κ)
    (tests : ∀ u, 0 < u → u ≤ κ * 2 ^ r → eval b (2 ^ (l + r)) (g ^ u) = 0) :
    ∀ i < 2 ^ (l + r), b i = b (i % 2 ^ l) :=
  window_period l r (κ * 2 ^ r) b g hg bounds hK
    (level_comparison l r κ hl top) tests

/-- **Sharp dyadic window.** One further level with a single odd test lowers the period to
`2^(l-1)`; for `κ = 1` this is the characteristic-zero period of the window `n/2^l`. -/
theorem window_period_dyadic_sharp {p : ℕ} [Fact p.Prime] (l r κ : ℕ) (hl : 1 ≤ l)
    (hκ : 1 ≤ κ)
    (b : ℕ → ℤ) (g : ZMod p) (hg : IsPrimitiveRoot g (2 ^ (l + r)))
    (bounds : ∀ i < 2 ^ (l + r), -1 ≤ b i ∧ b i ≤ 1)
    (hK : κ * 2 ^ r < 2 ^ (l + r))
    (top : (2 * 2 ^ (l + r)) ^ (2 ^ (l - 1)) < p ^ κ)
    (last : (2 * 2 ^ l) ^ (2 ^ (l - 1)) < p ^ 2)
    (tests : ∀ u, 0 < u → u ≤ κ * 2 ^ r → eval b (2 ^ (l + r)) (g ^ u) = 0) :
    ∀ i < 2 ^ (l + r), b i = b (i % 2 ^ (l - 1)) := by
  have e : l + r = (l - 1) + (r + 1) := by omega
  rw [e] at hg bounds hK tests ⊢
  apply window_period (l - 1) (r + 1) (κ * 2 ^ r) b g hg bounds hK _ tests
  intro s hs
  rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | hs
  · have h := level_comparison l r κ hl top s hs
    have f1 : l - 1 + (r + 1) - s = l + r - s := by omega
    rwa [f1]
  · rw [hs]
    have f1 : l - 1 + (r + 1) - r = l := by omega
    have f3 : oddTests (κ * 2 ^ r) r = (κ + 1) / 2 := by
      simp only [oddTests]; rw [Nat.mul_div_cancel _ (by positivity)]
    rw [f1, f3]
    calc (2 * 2 ^ l) ^ (2 ^ (l - 1)) < p ^ 2 := last
      _ ≤ p ^ (2 * ((κ + 1) / 2)) :=
        Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)

/-- **Production instance.** At `n = 2^30` and any prime `p > 2^248` (every sponsor prime
`p ≥ P_BLS > 2^254` qualifies), a ternary vector whose first `n/16 = 2^26` power sums vanish
at an element of order `2^30` has period `8`. -/
theorem production_sixteenth_window {p : ℕ} [Fact p.Prime] (hp : 2 ^ 248 < p)
    (b : ℕ → ℤ) (g : ZMod p) (hg : IsPrimitiveRoot g (2 ^ 30))
    (bounds : ∀ i < 2 ^ 30, -1 ≤ b i ∧ b i ≤ 1)
    (tests : ∀ u, 0 < u → u ≤ 2 ^ 26 → eval b (2 ^ 30) (g ^ u) = 0) :
    ∀ i < 2 ^ 30, b i = b (i % 8) := by
  have h := window_period_dyadic_sharp (p := p) 4 26 1 (by norm_num) le_rfl b g
    (by simpa using hg) (by simpa using bounds) (by norm_num)
    (by
      calc (2 * 2 ^ (4 + 26)) ^ (2 ^ (4 - 1)) = 2 ^ 248 := by norm_num
        _ < p ^ 1 := by simpa using hp)
    (by
      calc (2 * 2 ^ 4) ^ (2 ^ (4 - 1)) = 2 ^ 40 := by norm_num
        _ < 2 ^ 248 := by norm_num
        _ < p := hp
        _ ≤ p ^ 2 := by
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ 2 := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by norm_num))
    (by simpa using tests)
  simpa using h

#print axioms equal_halves_gen
#print axioms window_period
#print axioms window_period_dyadic
#print axioms window_period_dyadic_sharp
#print axioms production_sixteenth_window

end ProximityGap.S16L24WindowNormDescent
