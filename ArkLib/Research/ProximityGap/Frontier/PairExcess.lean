/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # An incidence bound with exceptional pairs

For list-to-MCA conversion, the sets are trimmed hits of one bad witness per
scalar. A large intersection of two sets has to be paid for by a common
codeword line. See the pair-excess note for the coding-theoretic application.
-/

namespace ProximityGap.PairExcess

open Finset

variable {I α γ : Type*} [DecidableEq I] [DecidableEq α]

private def hit (S : Finset I) (i : I) : ℕ := if i ∈ S then 1 else 0

private theorem total (U : Finset I) (S : Finset I) (hs : S ⊆ U) :
    ∑ i ∈ U, hit S i = S.card := by
  have h : U.filter (· ∈ S) = S := by ext i; simp; exact fun hi => hs hi
  simp only [hit, sum_boole, h, Nat.cast_id]

omit [DecidableEq α] in
/-- Count the second moment of site loads by ordered intersections. -/
theorem intersection_moment (U : Finset I) (B : Finset α) (H : α → Finset I) (t : ℕ)
    (hU : ∀ x ∈ B, H x ⊆ U) (ht : ∀ x ∈ B, (H x).card = t) :
    (B.card * t)^2 ≤ U.card * ∑ x ∈ B, ∑ y ∈ B, (H x ∩ H y).card := by
  let w (i : I) := ∑ x ∈ B, hit (H x) i
  have load : ∑ i ∈ U, w i = B.card * t := by
    unfold w
    rw [sum_comm]
    exact sum_const_nat (fun x hx => (total _ _ (hU x hx)).trans (ht x hx))
  have pair : ∑ i ∈ U, (w i)^2 = ∑ x ∈ B, ∑ y ∈ B, (H x ∩ H y).card := by
    calc
      _ = ∑ i ∈ U, ∑ x ∈ B, ∑ y ∈ B, hit (H x ∩ H y) i := by
        apply sum_congr rfl
        intro i _
        simp only [w, sq, sum_mul, mul_sum]
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro y _
        by_cases hx : i ∈ H x <;> by_cases hy : i ∈ H y <;> simp [hit, hx, hy]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x hx
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        exact total _ _ (fun _ hi => hU x hx (mem_inter.mp hi).1)
  have h := sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℕ)) w
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, load, pair] using h

/-- The ordered pairs including the diagonal in one set, counted in a larger set. -/
private theorem pairs (B S : Finset α) (hs : S ⊆ B) :
    ∑ x ∈ B, ∑ y ∈ B, hit S x * hit S y = S.card ^ 2 := by
  simp only [← mul_sum, ← sum_mul, total B S hs, sq]

/-- All pairs exceeding the intersection cutoff lie in the supplied covering
groups. Count their contribution, allowing arbitrary overlaps between groups. -/
theorem covered_pairs (B : Finset α) (H : α → Finset I)
    (G : Finset γ) (P : γ → Finset α) (a c t m : ℕ)
    (ht : ∀ x ∈ B, (H x).card = t) (hac : a + c = t)
    (hP : ∀ z ∈ G, P z ⊆ B) (hm : ∀ z ∈ G, (P z).card ≤ m)
    (cover : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → a < (H x ∩ H y).card →
      ∃ z ∈ G, x ∈ P z ∧ y ∈ P z) :
    ∑ x ∈ B, ∑ y ∈ B, (H x ∩ H y).card ≤
      B.card ^ 2 * a + B.card * c + G.card * m ^ 2 * c := by
  let w (z : γ) (x y : α) := hit (P z) x * hit (P z) y
  have charge : ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ G, w z x y ≤ G.card * m ^ 2 := by
    calc
      _ = ∑ z ∈ G, ∑ x ∈ B, ∑ y ∈ B, w z x y := by
        simp_rw [show ∀ x, ∑ y ∈ B, ∑ z ∈ G, w z x y = ∑ z ∈ G, ∑ y ∈ B, w z x y
          from fun _ => sum_comm]
        rw [sum_comm]
      _ ≤ ∑ _z ∈ G, m ^ 2 := by
        apply sum_le_sum
        intro z hz
        rw [show ∑ x ∈ B, ∑ y ∈ B, w z x y = (P z).card ^ 2 from pairs _ _ (hP z hz)]
        exact Nat.pow_le_pow_left (hm z hz) _
      _ = _ := by simp
  calc
    _ ≤ ∑ x ∈ B, ∑ y ∈ B,
        (a + (if x = y then c else 0) + (∑ z ∈ G, w z x y) * c) := by
      apply sum_le_sum
      intro x hx
      apply sum_le_sum
      intro y hy
      by_cases h : x = y
      · subst y
        simp only [inter_self, ht x hx, ite_true]
        omega
      by_cases h' : a < (H x ∩ H y).card
      · obtain ⟨z,hz,hx',hy'⟩ := cover x hx y hy h h'
        have one : 1 ≤ ∑ z ∈ G, w z x y := by
          have h1 := single_le_sum (f := fun i => w i x y) (fun i _ => Nat.zero_le _) hz
          simpa [w, hit, hx', hy'] using h1
        have h2 := Nat.mul_le_mul_right c one
        have h3 := (card_le_card (inter_subset_left (s₁ := H x) (s₂ := H y))).trans (ht x hx).le
        rw [ite_eq_right h, add_zero]
        omega
      omega
    _ = B.card ^ 2 * a + B.card * c + (∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ G, w z x y) * c := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, sum_ite_eq, ← sum_mul]
      rw [sum_const_nat (s := B) (m := c) (fun x hx => ite_eq_left hx)]
      ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ charge) _

/-- A positive diagonal gap and a strict test at the first disallowed integer
suffice. All arithmetic uses naturals, with the differences given by addition. -/
theorem cutoff {M d b w r : ℕ} (price : d * M^2 ≤ b * M + w)
    (test : b * (r+1) + w < d * (r+1)^2) : M ≤ r := by
  by_contra! bad
  have slope : b < d * (r + 1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := r+1)
    nlinarith only [test, Nat.zero_le w]
  have step : b * (M-(r+1)) ≤ d * (r+1) * (M-(r+1)) :=
    Nat.mul_le_mul_right _ slope.le
  have shift : M = r+1 + (M-(r+1)) := by omega
  generalize M-(r+1) = x at step shift
  rw [shift] at price
  nlinarith only [price, test, step, Nat.zero_le (d * x ^ 2), Nat.zero_le (d * (r+1) * x)]

/-- A list of at most L exceptional groups of at most m elements each suffices
to bound the population at a fixed support size. -/
theorem bound (U : Finset I) (B : Finset α) (H : α → Finset I)
    (G : Finset γ) (P : γ → Finset α) (a c t m L d r : ℕ)
    (hU : ∀ x ∈ B, H x ⊆ U) (ht : ∀ x ∈ B, (H x).card = t) (hac : a + c = t)
    (hG : G.card ≤ L) (hP : ∀ z ∈ G, P z ⊆ B) (hm : ∀ z ∈ G, (P z).card ≤ m)
    (cover : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → a < (H x ∩ H y).card →
      ∃ z ∈ G, x ∈ P z ∧ y ∈ P z)
    (gap : U.card * a + d = t^2)
    (test : U.card * c * (r+1) + U.card * (L * m^2 * c) < d * (r+1)^2) :
    B.card ≤ r := by
  apply cutoff _ test
  have h := (intersection_moment U B H t hU ht).trans
    (Nat.mul_le_mul_left _ (covered_pairs B H G P a c t m ht hac hP hm cover))
  rw [mul_pow, ← gap] at h
  have h' := Nat.mul_le_mul_left U.card
    (Nat.mul_le_mul_right c (Nat.mul_le_mul_right (m^2) hG))
  nlinarith only [h, h']

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Two distinct scalar equations recover the slope and the intercept. -/
private theorem solve {x y : F} {a b u v : V} (h : x ≠ y)
    (hx : a + x • b = u + x • v) (hy : a + y • b = u + y • v) :
    a = u ∧ b = v := by
  have hb : b = v := by
    have he : (x-y) • b = (x-y) • v := by
      simpa only [sub_smul, add_sub_add_left_eq_sub] using congrArg₂ (· - ·) hx hy
    simpa only [inv_smul_smul₀ (sub_ne_zero.mpr h)] using
      congrArg (fun w : V => (x-y)⁻¹ • w) he
  rw [hb] at hx
  exact ⟨add_right_cancel hx, hb⟩

variable [Fintype I] [Fintype V]

/-- Closed joint list condition, stated for any finite collection of pairs.
The two codewords must agree on a common set. -/
def JointCap (C : Submodule F (I → V)) (u v : I → V) (A L : ℕ) : Prop :=
  ∀ G : Finset ((I → V) × (I → V)), (∀ z ∈ G, z.1 ∈ C ∧ z.2 ∈ C ∧
    ∃ S : Finset I, A ≤ S.card ∧ ∀ i ∈ S, z.1 i = u i ∧ z.2 i = v i) → G.card ≤ L

/-- Ordinary bad scalar. Nonjointness is required on the same support, even
if more sites can be matched jointly elsewhere. -/
def Bad (C : Submodule F (I → V)) (u v : I → V) (t : ℕ) (x : F) : Prop :=
  ∃ f ∈ C, ∃ S : Finset I, t ≤ S.card ∧ (∀ i ∈ S, f i = u i + x • v i) ∧
    ∀ a ∈ C, ∀ b ∈ C, ∃ i ∈ S, ¬ (a i = u i ∧ b i = v i)

omit [Fintype V] in
private theorem line_size (B : Finset F) (H : F → Finset I) (f : F → I → V)
    (u v a b : I → V) (t : ℕ) (P : Finset F)
    (ht : ∀ x ∈ B, t ≤ (H x).card)
    (hits : ∀ x ∈ B, ∀ i ∈ H x, f x i = u i + x • v i)
    (miss : ∀ x ∈ B, ∃ i ∈ H x, ¬ (a i = u i ∧ b i = v i))
    (sub : P ⊆ B) (line : ∀ x ∈ P, f x = a + x • b) :
    P.card ≤ Fintype.card I - t + 1 := by
  classical
  by_cases empty : P = ∅
  · simp [empty]
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
  have : Nonempty I := ⟨(miss x (sub hx)).choose⟩
  choose! pick hp hne using miss
  have unique : ∀ y ∈ P, ∀ z ∈ P, pick y ∈ H z → y = z := by
    intro y hy z hz h
    by_contra bad
    apply hne y (sub hy)
    apply solve bad
    · simpa only [line y hy, Pi.add_apply, Pi.smul_apply] using hits y (sub hy) _ (hp y (sub hy))
    · simpa only [line z hz, Pi.add_apply, Pi.smul_apply] using hits z (sub hz) _ h
  have le : (P.erase x).card ≤ (univ \ H x).card := by
    apply card_le_card_of_injOn pick
    · intro y hy
      obtain ⟨hyx,hy'⟩ := mem_erase.mp hy
      exact mem_sdiff.mpr ⟨mem_univ _,fun h => hyx (unique y hy' x hx h)⟩
    · intro y hy z hz he
      apply unique y (mem_erase.mp hy).2 z (mem_erase.mp hz).2
      rw [he]
      exact hp z (sub (mem_erase.mp hz).2)
  rw [card_sdiff_of_subset (subset_univ _), card_univ] at le
  have := ht x (sub hx)
  have := card_erase_add_one hx
  omega

/-- A joint list cap implies an ordinary bad-scalar bound, with no
sampling, change of support, or restriction on the interleaving width. -/
theorem from_joint (C : Submodule F (I → V)) (u v : I → V) (B : Finset F)
    (a c t L d r : ℕ) (bad : ∀ x ∈ B, Bad C u v t x)
    (hlist : JointCap C u v (a+1) L) (hac : a + c = t)
    (gap : Fintype.card I * a + d = t^2)
    (test : Fintype.card I * c * (r+1) +
      Fintype.card I * (L * (Fintype.card I - t + 1)^2 * c) < d * (r+1)^2) :
    B.card ≤ r := by
  classical
  unfold Bad at bad
  choose! f hf S hs hit' miss using bad
  choose! H hH ht using fun x hx => exists_subset_card_eq (hs x hx)
  let G := univ.filter fun z : (I → V) × (I → V) => z.1 ∈ C ∧ z.2 ∈ C ∧
    ∃ W : Finset I, a+1 ≤ W.card ∧ ∀ i ∈ W, z.1 i = u i ∧ z.2 i = v i
  let P (z : (I → V) × (I → V)) := B.filter fun x => f x = z.1 + x • z.2
  apply bound univ B H G P a c t (Fintype.card I - t + 1) L d r
    (fun _ _ => subset_univ _) ht hac
    (hlist G (fun _ hz => (mem_filter.mp hz).2)) (fun _ _ => filter_subset _ _)
    _ _ (by rwa [card_univ]) (by rwa [card_univ])
  · intro z hz
    obtain ⟨ha,hb,_⟩ := (mem_filter.mp hz).2
    exact line_size B S f u v z.1 z.2 t (P z) hs hit'
      (fun x hx => miss x hx z.1 ha z.2 hb) (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2)
  · intro x hx y hy hxy large
    let b := (x-y)⁻¹ • (f x - f y)
    let p := f x - x • b
    have hb : b ∈ C := C.smul_mem _ (C.sub_mem (hf x hx) (hf y hy))
    have hp : p ∈ C := C.sub_mem (hf x hx) (C.smul_mem _ hb)
    have ex : f x = p + x • b := (sub_add_cancel _ _).symm
    have ey : f y = p + y • b := by
      have he : x • b - y • b = f x - f y := by
        rw [← sub_smul]
        exact smul_inv_smul₀ (sub_ne_zero.mpr hxy) _
      unfold p
      rw [sub_add_eq_add_sub, ← sub_sub_eq_add_sub, he, sub_sub_cancel]
    refine ⟨(p,b), mem_filter.mpr ⟨mem_univ _, hp,hb,H x ∩ H y,large,?_⟩,
      mem_filter.mpr ⟨hx, ex⟩, mem_filter.mpr ⟨hy, ey⟩⟩
    intro i hi
    apply solve hxy
    · simpa only [ex, Pi.add_apply, Pi.smul_apply] using hit' x hx i (hH x hx (mem_inter.mp hi).1)
    · simpa only [ey, Pi.add_apply, Pi.smul_apply] using hit' y hy i (hH y hy (mem_inter.mp hi).2)


/-- The BLS scalar field budget at tolerance 2^(-128). -/
def blsBudget : ℕ := 154095187621958656428822154526901524485

#print axioms from_joint

/-- Specialize the conversion to the pinned rate 1/2 joint list guarantee.
The joint list cap itself is an explicit hypothesis. -/
theorem half (hn : Fintype.card I = 2^30)
    (C : Submodule F (I → V)) (u v : I → V) (B : Finset F)
    (bad : ∀ x ∈ B, Bad C u v 883204920 x)
    (hlist : JointCap C u v 726479041 blsBudget) : B.card ≤ 2^108 := by
  apply from_joint C u v B 726479040 156725880 883204920 blsBudget 1204837440
    _ bad hlist (by decide)
  · rw [hn]
    decide
  · rw [hn]
    decide

#print axioms half

/-- Specialize the conversion to the pinned rate 1/4 joint list guarantee.
The joint list cap itself is an explicit hypothesis. -/
theorem quarter (hn : Fintype.card I = 2^30)
    (C : Submodule F (I → V)) (u v : I → V) (B : Finset F)
    (bad : ∀ x ∈ B, Bad C u v 717661070 x)
    (hlist : JointCap C u v 479665968 blsBudget) : B.card ≤ 2^108 := by
  apply from_joint C u v B 479665967 237995103 717661070 blsBudget 1076241092
    _ bad hlist (by decide)
  · rw [hn]
    decide
  · rw [hn]
    decide

#print axioms quarter

/-- Specialize the conversion to the pinned rate 1/8 joint list guarantee.
The joint list cap itself is an explicit hypothesis. -/
theorem eighth (hn : Fintype.card I = 2^30)
    (C : Submodule F (I → V)) (u v : I → V) (B : Finset F)
    (bad : ∀ x ∈ B, Bad C u v 583689519 x)
    (hlist : JointCap C u v 317295506 blsBudget) : B.card ≤ 2^108 := by
  apply from_joint C u v B 317295505 266394014 583689519 blsBudget 304750241
    _ bad hlist (by decide)
  · rw [hn]
    decide
  · rw [hn]
    decide

#print axioms eighth

/-- Specialize the conversion to the pinned rate 1/16 joint list guarantee.
The joint list cap itself is an explicit hypothesis. -/
theorem sixteenth (hn : Fintype.card I = 2^30)
    (C : Submodule F (I → V)) (u v : I → V) (B : Finset F)
    (bad : ∀ x ∈ B, Bad C u v 475978690 x)
    (hlist : JointCap C u v 210996451 blsBudget) : B.card ≤ 2^108 := by
  apply from_joint C u v B 210996450 264982240 475978690 blsBudget 253591300
    _ bad hlist (by decide)
  · rw [hn]
    decide
  · rw [hn]
    decide

#print axioms sixteenth

end ProximityGap.PairExcess
