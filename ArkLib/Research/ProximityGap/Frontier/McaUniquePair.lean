/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Uniqueness of the received pair by averaging a pencil

Each old miss becomes a hit exactly once. A label can disappear at
most once. A deleted label leaves enough misses at the deletion
parameter to pay for itself at the other parameters.
-/

set_option autoImplicit false
namespace ProximityGap.McaUniquePair
open Finset

variable {F X I : Type} [Field F]

/-- Both rows are codewords on the indicated set. -/
def Joint (C : Submodule F (X → F)) (u v : X → F) (S : Finset X) : Prop :=
  ∃ a ∈ C, ∃ b ∈ C, ∀ x ∈ S, u x = a x ∧ v x = b x

/-- Two different members of the pencil cannot both admit a joint
explanation on a set where the original direction has none. -/
theorem onlyOne (C : Submodule F (X → F)) (u v w z : X → F)
    (S : Finset X) (bad : ¬ Joint C u v S)
    {a b : F} {U V : Finset X} (hu : S ⊆ U) (hv : S ⊆ V)
    (ha : Joint C (w + a • u) (z + a • v) U)
    (hb : Joint C (w + b • u) (z + b • v) V) : a = b := by
  by_contra h
  obtain ⟨p,hp,q,hq,h₁⟩ := ha
  obtain ⟨r,hr,s,hs,h₂⟩ := hb
  have d : a-b ≠ 0 := sub_ne_zero.mpr h
  apply bad
  refine ⟨_, C.smul_mem (a-b)⁻¹ (C.sub_mem hp hr),
    _, C.smul_mem (a-b)⁻¹ (C.sub_mem hq hs), ?_⟩
  intro x hx
  obtain ⟨h₃,h₄⟩ := h₁ x (hu hx)
  obtain ⟨h₅,h₆⟩ := h₂ x (hv hx)
  simp only [Pi.smul_apply, Pi.sub_apply, ← h₃, ← h₄, ← h₅, ← h₆,
    Pi.add_apply, smul_eq_mul, add_sub_add_left_eq_sub, ← sub_mul, inv_mul_cancel_left₀ d,
    and_self]

variable [Fintype X]

/-- If two different labels hit each site, then a compatible pair which
is joint outside at most J sites is a pair of global codewords. -/
theorem extend (C : Submodule F (X → F)) (k J : ℕ)
    (uniq : ∀ p ∈ C, ∀ q ∈ C, ∀ B : Finset X,
      k ≤ B.card → (∀ x ∈ B, p x = q x) → p = q)
    (u v : X → F) (t : I → F) (f : I → X → F) (S : I → Finset X)
    (hf : ∀ i, f i ∈ C) (hs : ∀ i, k+J ≤ (S i).card)
    (fit : ∀ i, ∀ x ∈ S i, f i x = u x + t i * v x)
    (two : ∀ x, ∃ i j, t i ≠ t j ∧ x ∈ S i ∧ x ∈ S j)
    (U : Finset X) (size : Fintype.card X ≤ U.card + J)
    (ex : Joint C u v U) : u ∈ C ∧ v ∈ C := by
  classical
  obtain ⟨p,hp,q,hq,good⟩ := ex
  have eq (i : I) : f i = p + t i • q := by
    apply uniq _ (hf i) _ (C.add_mem hp (C.smul_mem _ hq)) (S i ∩ U)
    · have h := card_le_univ (S i ∪ U)
      have h' := card_union_add_card_inter (S i) U
      have := hs i
      omega
    intro x hx
    obtain ⟨hi,hu⟩ := mem_inter.mp hx
    rw [fit i x hi, (good x hu).1, (good x hu).2]
    rfl
  have all (x : X) : u x = p x ∧ v x = q x := by
    obtain ⟨i,j,hij,hi,hj⟩ := two x
    have a := fit i x hi
    have b := fit j x hj
    rw [eq] at a b
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at a b
    have h : (t i - t j) * (v x - q x) = 0 := by
      linear_combination b - a
    have ev := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hij))
    rw [ev] at a
    exact ⟨(add_right_cancel a).symm,ev⟩
  rw [show u = p from funext fun x => (all x).1, show v = q from funext fun x => (all x).2]
  exact ⟨hp,hq⟩

variable [Fintype F]

/-- Number of hits gained across the affine pencil. -/
theorem partition (D E : X → F) (S : Finset X)
    (base : ∀ x, x ∈ S ↔ D x = 0) (sub : ∀ x ∈ S, E x = 0)
    (U : F → Finset X) (test : ∀ a x, x ∈ U a ↔ E x + a * D x = 0) :
    (∀ a, S ⊆ U a) ∧ (∑ a, ((U a).card - S.card)) + S.card = Fintype.card X := by
  classical
  have inc (a : F) : S ⊆ U a := by
    intro x hx
    rw [test, sub x hx, (base x).mp hx, mul_zero, add_zero]
  refine ⟨inc,?_⟩
  have col (x : X) : (∑ a, if x ∈ U a \ S then 1 else 0 : ℕ) =
      if x ∈ S then 0 else 1 := by
    by_cases h : x ∈ S
    · simp [h]
    have nz : D x ≠ 0 := fun h' => h ((base x).mpr h')
    have iff (a : F) : x ∈ U a ↔ a = -E x / D x := by
      rw [test, eq_div_iff nz, add_comm, eq_neg_iff_add_eq_zero]
    simp [h, iff]
  have rows (a : F) : (U a).card - S.card = ∑ x, if x ∈ U a \ S then 1 else 0 := by
    rw [← card_sdiff_of_subset (inc a)]
    exact Finset.card_eq_sum_ite (subset_univ _)
  simp_rw [rows]
  rw [sum_comm]
  simp_rw [col]
  have ht : (∑ x, if x ∈ S then 0 else 1 : ℕ) = (univ \ S).card := by
    rw [Finset.card_eq_sum_ite (subset_univ (univ \ S))]
    simp
  rw [ht, card_sdiff_add_card_eq_card (subset_univ S), card_univ]


omit [Fintype X] [Field F] in
/-- Individual account across all specializations. If the label is
dropped once, the other gains cover strictly more than its weight. -/
theorem balance {J n s : ℕ} (j : 0 < J) (g : F → ℕ)
    (total : (∑ a, g a) + s = n)
    (lost : F → Prop) [DecidablePred lost] (one : ∀ a b, lost a → lost b → a = b)
    (room : ∀ a, lost a → g a + s + J < n) :
    let r := 1 + (J : ℚ)⁻¹
    let gain := fun a => (if lost a then 0 else r ^ (s + g a)) - r ^ s
    0 ≤ ∑ a, gain a ∧ (s < n → 0 < ∑ a, gain a) := by
  classical
  intro r gain
  have hj : (0:ℚ) < J := by exact_mod_cast j
  have hr : 0 < r := add_pos zero_lt_one (inv_pos.mpr hj)
  have hp : 0 < r ^ s := pow_pos hr _
  have price := mul_pos hp (inv_pos.mpr hj)
  have bill (B : Finset F) (keep : ∀ a ∈ B, ¬lost a) :
      r ^ s * (J : ℚ)⁻¹ * (↑(∑ a ∈ B, g a) : ℚ) ≤ ∑ a ∈ B, gain a := by
    rw [Nat.cast_sum, mul_sum]
    apply sum_le_sum
    intro a ha
    have base : 1 + (g a : ℚ) * (J : ℚ)⁻¹ ≤ r ^ g a :=
      one_add_mul_le_pow (by linarith [inv_pos.mpr hj]) _
    dsimp only [gain]
    rw [ite_eq_right (keep a ha), pow_add]
    linarith [mul_le_mul_of_nonneg_left base hp.le]
  by_cases h : ∃ t, lost t
  · obtain ⟨t,ht⟩ := h
    have ht' := room t ht
    have mass := add_sum_erase univ g (mem_univ t)
    have gt : (J : ℚ) < ↑(∑ a ∈ univ.erase t, g a) := by exact_mod_cast
      (show J < ∑ a ∈ univ.erase t, g a by omega)
    have strict := mul_lt_mul_of_pos_left gt price
    rw [mul_assoc, inv_mul_cancel₀ hj.ne', mul_one] at strict
    have ok : 0 < ∑ a, gain a := by
      rw [← add_sum_erase univ gain (mem_univ t)]
      have ge := bill (univ.erase t) (fun a ha h' => (mem_erase.mp ha).1 (one a t h' ht))
      have eq : gain t = -(r ^ s) := by simp [gain, ht]
      linarith
    exact ⟨ok.le, fun _ => ok⟩
  have paid := bill univ (fun a _ h' => h ⟨a,h'⟩)
  refine ⟨le_trans (mul_nonneg price.le (Nat.cast_nonneg _)) paid, ?_⟩
  intro hn
  have pos : 0 < ∑ a, g a := by omega
  exact lt_of_lt_of_le (mul_pos price (by exact_mod_cast pos)) paid


variable [Fintype I]

omit [Fintype F] in
open Classical in
/-- Uniqueness up to global codewords and scaling. The hypothesis
"maximal" compares only to the one pencil under examination. Each
comparison uses the full sets of hits and discards just the joint
labels. The theorem applies to any linear code with k-site uniqueness. -/
theorem uniquePair [Finite F] (C : Submodule F (X → F)) (k J : ℕ) (j : 0 < J)
    (uniq : ∀ p ∈ C, ∀ q ∈ C, ∀ B : Finset X,
      k ≤ B.card → (∀ x ∈ B, p x = q x) → p = q)
    (u v w z : X → F) (t : I → F) (f g : I → X → F) (S : I → Finset X)
    (hf : ∀ i, f i ∈ C) (hg : ∀ i, g i ∈ C) (hs : ∀ i, k+J ≤ (S i).card)
    (fit : ∀ i x, x ∈ S i ↔ f i x = u x + t i * v x)
    (other : ∀ i, ∀ x ∈ S i, g i x = w x + t i * z x)
    (two : ∀ x, ∃ i l, t i ≠ t l ∧ x ∈ S i ∧ x ∈ S l)
    (bad : ∀ i, ¬ Joint C u v (S i))
    (miss : ∃ i, (S i).card < Fintype.card X)
    (U : I → F → Finset X)
    (test : ∀ i a x, x ∈ U i a ↔
      (g i + a • f i) x = (w + a • u) x + t i * (z + a • v) x)
    (maximal : ∀ a : F,
      (∑ i, if Joint C (w + a • u) (z + a • v) (U i a)
        then (0 : ℚ) else (1 + (J : ℚ)⁻¹) ^ (U i a).card) ≤
      ∑ i, (1 + (J : ℚ)⁻¹) ^ (S i).card) :
    ∃ a : F, w + a • u ∈ C ∧ z + a • v ∈ C := by
  let _ := Fintype.ofFinite F
  by_contra no
  let lost := fun (i : I) (a : F) => Joint C (w + a • u) (z + a • v) (U i a)
  let r := 1 + (J : ℚ)⁻¹
  let gain := fun i a => (if lost i a then 0 else r ^ (U i a).card) - r ^ (S i).card
  have step (i : I) :
      0 ≤ ∑ a, gain i a ∧ ((S i).card < Fintype.card X → 0 < ∑ a, gain i a) := by
    let D := fun x => f i x - (u x + t i * v x)
    let E := fun x => g i x - (w x + t i * z x)
    obtain ⟨inc,total⟩ := partition D E (S i)
      (fun x => (fit i x).trans sub_eq_zero.symm)
      (fun x hx => sub_eq_zero.mpr (other i x hx)) (U i) (by
        intro a x
        rw [test, ← sub_eq_zero]
        simp only [D, E, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring_nf)
    have single (a b : F) (ha : lost i a) (hb : lost i b) : a = b :=
      onlyOne C u v w z (S i) (bad i) (inc a) (inc b) ha hb
    have size (a : F) (ha : lost i a) :
        (U i a).card - (S i).card + (S i).card + J < Fintype.card X := by
      by_contra fail
      have h := card_le_card (inc a)
      apply no
      refine ⟨a, extend C k J uniq _ _ t (fun l => g l + a • f l) S
        (fun l => C.add_mem (hg l) (C.smul_mem _ (hf l))) hs ?_ two (U i a)
        (by omega) ha⟩
      intro l x hx
      have h₁ := (fit l x).mp hx
      have h₂ := other l x hx
      simp only [Pi.add_apply, Pi.smul_apply, h₁, h₂, smul_eq_mul]
      ring
    have pay := balance j (fun a => (U i a).card - (S i).card) total (lost i) single size
    have add (a : F) : (S i).card + ((U i a).card - (S i).card) = (U i a).card :=
      Nat.add_sub_of_le (card_le_card (inc a))
    simpa only [gain, r, add] using pay
  have strict : 0 < ∑ i, ∑ a, gain i a := by
    obtain ⟨i,hi⟩ := miss
    exact sum_pos' (fun l _ => (step l).1) ⟨i,mem_univ i,(step i).2 hi⟩
  rw [sum_comm] at strict
  apply (not_le_of_gt strict)
  apply sum_nonpos
  intro a _
  unfold gain
  rw [sum_sub_distrib]
  exact sub_nonpos.mpr (maximal a)

/-- A single interpolation count for the high scores. The two sides
count conditions and coefficients after expanding the power sums. -/
theorem highRoom :
    let n : ℕ := 1073741824
    let d : ℕ := 536870911
    let m : ℕ := 295
    let h : ℕ := 41679
    let b : ℕ := 417
    let a : ℕ := 760000000
    let choose2 := b * (b+1) / 2
    let sq := b * (b+1) * (2*b+1) / 6
    d*b < m*a ∧
    n * ((h+1)*m*(m+1)/2 - (m-1)*m*(m+1)/6) + 29185267615 =
    (h+1)*(b+1)*(m*a) + d*sq - ((h+1)*d + m*a)*choose2 := by
  decide

set_option maxRecDepth 4096 in
/-- Bound the exponential weights at both ends without computing
any rational power with an exponent of order a billion. -/
theorem limits (j t : ℕ) (big : 16779667 ≤ j) :
    let weight := (1 + (j : ℝ)⁻¹) ^ t
    (t ≤ 520091245 → weight < 2^45) ∧ (t ≤ 206349421 → weight < 220000) := by
  intro weight
  have jp : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have bound : weight ≤ Real.exp ((t : ℝ) / j) := by
    rw [div_eq_mul_inv, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [add_comm]
    exact Real.add_one_le_exp _
  have exp : Real.exp 1 < 2.718282 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  constructor
  · intro ht
    have frac : (t : ℝ) / j ≤ (31 : ℕ) * (1:ℝ) := by
      rw [div_le_iff₀ jp]
      exact_mod_cast (by omega : t ≤ 31 * 1 * j)
    apply lt_of_le_of_lt (bound.trans (Real.exp_le_exp.mpr frac))
    rw [Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le exp.le 31).trans_lt (by norm_num)
  · intro ht
    apply lt_of_pow_lt_pow_left₀ 10 (by norm_num)
    apply lt_of_le_of_lt (pow_le_pow_left₀ (by unfold weight; positivity) bound 10)
    rw [← Real.exp_nat_mul]
    have frac : (10:ℕ) * ((t : ℝ) / j) ≤ (123:ℕ) * (1:ℝ) := by
      rw [← mul_div_assoc, div_le_iff₀ jp]
      exact_mod_cast (by omega : 10*t ≤ 123 * 1 * j)
    apply lt_of_le_of_lt (Real.exp_le_exp.mpr frac)
    rw [Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le exp.le 123).trans_lt (by norm_num)

/-- Retained population after pricing all high scores at the
worst possible weight and using the curve incidence count. -/
theorem count (hi lo : ℕ)
    (few : hi ≤ 1073741824 * 41679 + (4 * 536870912 + 1) * 41679 ^ 2)
    (mass : 154095187621958656428822154526901524486 ≤ hi * 2 ^ 45 + lo * 220000) :
    700432074390313974382113372370313 < lo := by
  omega

end ProximityGap.McaUniquePair

#print axioms ProximityGap.McaUniquePair.onlyOne
#print axioms ProximityGap.McaUniquePair.extend
#print axioms ProximityGap.McaUniquePair.partition
#print axioms ProximityGap.McaUniquePair.balance
#print axioms ProximityGap.McaUniquePair.uniquePair
#print axioms ProximityGap.McaUniquePair.highRoom
#print axioms ProximityGap.McaUniquePair.limits
#print axioms ProximityGap.McaUniquePair.count
