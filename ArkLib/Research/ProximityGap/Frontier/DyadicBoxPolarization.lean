/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.NAry
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Choose
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Sums and intersections of short coefficient boxes

Pair each translate with the translate a half-period away. A sum and an
intersection control the overlap product, while their sizes are bounded
in the opposite direction after increasing the coefficient radius.
-/

set_option autoImplicit false
namespace ProximityGap.DyadicBoxPolarization

open Finset
variable {E : Type*} [AddCommGroup E] [DecidableEq E]

omit [DecidableEq E] in
private theorem pairs (A B S T : Finset E)
    (hs : ∀ x ∈ A, ∀ y ∈ B, x + y ∈ S)
    (hd : ∀ x ∈ A, ∀ y ∈ B, ∀ a ∈ A, ∀ b ∈ B, x + y = a + b → x - a ∈ T) :
    A.card * B.card ≤ S.card * T.card := by
  classical
  have aux (z : E) : ∃ a : E,
      (∃ x ∈ A, ∃ y ∈ B, x + y = z) → a ∈ A ∧ ∃ b ∈ B, a + b = z := by
    by_cases h : ∃ x ∈ A, ∃ y ∈ B, x + y = z
    · obtain ⟨a, ha, hb⟩ := h
      exact ⟨a, fun _ => ⟨ha, hb⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose r hr using aux
  rw [← card_product, ← card_product]
  apply card_le_card_of_injOn (fun p : E × E => (p.1 + p.2, p.1 - r (p.1 + p.2)))
  · rintro ⟨x,y⟩ h
    obtain ⟨hx, hy⟩ := mem_product.mp h
    obtain ⟨ha, b, hb, hab⟩ := hr (x + y) ⟨x, hx, y, hy, rfl⟩
    exact mem_product.mpr ⟨hs x hx y hy, hd x hx y hy _ ha _ hb hab.symm⟩
  · rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    change x + y = x' + y' at h₁
    change x - r (x + y) = x' - r (x' + y') at h₂
    rw [h₁] at h₂
    have : x = x' := sub_left_inj.mp h₂
    subst x'
    exact Prod.ext rfl (add_left_cancel h₁)

omit [DecidableEq E] in
private theorem unpairs (A B S T : Finset E)
    (h : ∀ z ∈ S, ∃ x y : E, x + y = z ∧ ∀ b ∈ T, x + b ∈ A ∧ y - b ∈ B) :
    S.card * T.card ≤ A.card * B.card := by
  classical
  choose! x y hxy using h
  rw [← card_product, ← card_product]
  apply card_le_card_of_injOn (fun p : E × E => (x p.1 + p.2, y p.1 - p.2))
  · rintro ⟨z,b⟩ hzb
    obtain ⟨hz, hb⟩ := mem_product.mp hzb
    exact mem_product.mpr ((hxy z hz).2 b hb)
  · rintro ⟨z,b⟩ hz ⟨w,c⟩ hw heq
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj heq
    change x z + b = x w + c at h₁
    change y z - b = y w - c at h₂
    have hzw : z = w := calc
      z = x z + y z := (hxy z (mem_product.mp hz).1).1.symm
      _ = (x z + b) + (y z - b) := by abel
      _ = (x w + c) + (y w - c) := by rw [h₁, h₂]
      _ = x w + y w := by abel
      _ = w := (hxy w (mem_product.mp hw).1).1
    subst w
    exact Prod.ext rfl (add_left_cancel h₁)

/-- Finite subsets with an additive radius. -/
structure Box (E : Type*) [AddCommGroup E] where
  atRadius : ℕ → Finset E
  zero : ∀ t, 0 ∈ atRadius t
  neg : ∀ {t x}, x ∈ atRadius t → -x ∈ atRadius t
  add : ∀ {t u x y}, x ∈ atRadius t → y ∈ atRadius u → x + y ∈ atRadius (t + u)

namespace Box

variable (A B V : Box E)

omit [DecidableEq E] in
theorem double {t : ℕ} {x : E} (hx : x ∈ A.atRadius t) :
    x ∈ A.atRadius (t + t) := by simpa using A.add hx (A.zero t)

omit [DecidableEq E] in
theorem diff {t : ℕ} {x y : E} (hx : x ∈ A.atRadius t) (hy : y ∈ A.atRadius t) :
    x - y ∈ A.atRadius (t + t) := by simpa [sub_eq_add_neg] using A.add hx (A.neg hy)

/-- Follow an additive automorphism. -/
def turn (f : E ≃+ E) : Box E where
  atRadius t := (A.atRadius t).image f
  zero t := mem_image.mpr ⟨0, A.zero t, map_zero f⟩
  neg := by
    intro t x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨-y, A.neg hy, map_neg f y⟩
  add := by
    intro t u x y hx hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨a + b, A.add ha hb, map_add f a b⟩

theorem mem_turn {f : E ≃+ E} {t : ℕ} {x : E} :
    x ∈ (A.turn f).atRadius t ↔ ∃ a ∈ A.atRadius t, f a = x := mem_image

/-- Pair by sums. -/
def plus : Box E where
  atRadius t := image₂ (· + ·) (A.atRadius t) (B.atRadius t)
  zero t := mem_image₂.mpr ⟨0, A.zero t, 0, B.zero t, zero_add _⟩
  neg := by
    intro t x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_image₂.mp hx
    exact mem_image₂.mpr ⟨-a, A.neg ha, -b, B.neg hb, by abel⟩
  add := by
    intro t u x y hx hy
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_image₂.mp hx
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_image₂.mp hy
    exact mem_image₂.mpr ⟨a + c, A.add ha hc, b + d, B.add hb hd, by abel⟩

/-- Pair by intersections. -/
def meet : Box E where
  atRadius t := A.atRadius t ∩ B.atRadius t
  zero t := mem_inter.mpr ⟨A.zero t, B.zero t⟩
  neg := by
    intro t x hx
    obtain ⟨ha, hb⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨A.neg ha, B.neg hb⟩
  add := by
    intro t u x y hx hy
    obtain ⟨ha, hb⟩ := mem_inter.mp hx
    obtain ⟨hc, hd⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨A.add ha hc, B.add hb hd⟩

/-- Sizes go in the reverse direction at twice the radius. -/
theorem size_step (t : ℕ) :
    ((A.plus B).atRadius t).card * ((A.meet B).atRadius t).card ≤
      (A.atRadius (t+t)).card * (B.atRadius (t+t)).card := by
  apply unpairs
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_image₂.mp hz
  refine ⟨x, y, rfl, ?_⟩
  intro b hb
  obtain ⟨ha, hc⟩ := mem_inter.mp hb
  exact ⟨A.add hx ha, B.diff hy hc⟩

/-- A family of powers of an additive automorphism. -/
structure Rotations (E : Type*) [AddCommGroup E] where
  op : ℕ → E ≃+ E
  start : ∀ x, op 0 x = x
  comp : ∀ a b x, op (a+b) x = op a (op b x)

variable (σ : Rotations E)

/-- Closure under rotation by a fixed exponent. -/
def Stable (d : ℕ) := ∀ t x, x ∈ A.atRadius t → σ.op d x ∈ A.atRadius t

theorem stable_plus {e : ℕ} (h : A.Stable σ (e+e)) :
    (A.plus (A.turn (σ.op e))).Stable σ e := by
  intro t z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_image₂.mp hz
  obtain ⟨u, hu, rfl⟩ := A.mem_turn.mp hy
  have hu' := h t u hu
  rw [σ.comp] at hu'
  exact mem_image₂.mpr ⟨_, hu', σ.op e x, A.mem_turn.mpr ⟨_, hx, rfl⟩,
    by rw [map_add, add_comm]⟩

theorem stable_meet {e : ℕ} (h : A.Stable σ (e+e)) :
    (A.meet (A.turn (σ.op e))).Stable σ e := by
  intro t z hz
  change z ∈ A.atRadius t ∩ (A.turn (σ.op e)).atRadius t at hz
  obtain ⟨hx, hy⟩ := mem_inter.mp hz
  obtain ⟨u, hu, rfl⟩ := A.mem_turn.mp hy
  have hu' := h t u hu
  rw [σ.comp] at hu'
  exact mem_inter.mpr ⟨hu', A.mem_turn.mpr ⟨_, hx, rfl⟩⟩

/-- The product of the overlap sizes through one period. -/
def mass (d t : ℕ) : ℕ :=
  ∏ a ∈ range d, ((A.turn (σ.op a)).atRadius t ∩ V.atRadius t).card

theorem paired (e a t : ℕ) :
    ((A.turn (σ.op a)).atRadius t ∩ V.atRadius t).card *
      ((A.turn (σ.op (a+e))).atRadius t ∩ V.atRadius t).card ≤
    (((A.plus (A.turn (σ.op e))).turn (σ.op a)).atRadius (t+t) ∩
      V.atRadius (t+t)).card *
    (((A.meet (A.turn (σ.op e))).turn (σ.op a)).atRadius (t+t) ∩
      V.atRadius (t+t)).card := by
  apply pairs
  · intro x hx y hy
    obtain ⟨hx, hv⟩ := mem_inter.mp hx
    obtain ⟨hy, hw⟩ := mem_inter.mp hy
    obtain ⟨u, hu, rfl⟩ := A.mem_turn.mp hx
    obtain ⟨v, hv', rfl⟩ := A.mem_turn.mp hy
    refine mem_inter.mpr ⟨?_, V.add hv hw⟩
    apply (mem_turn _).mpr
    refine ⟨u + σ.op e v, ?_, by rw [map_add, σ.comp]⟩
    exact mem_image₂.mpr ⟨u, A.double hu, σ.op e v, A.mem_turn.mpr
      ⟨_, A.double hv', rfl⟩, rfl⟩
  · intro x hx y hy z hz w hw heq
    obtain ⟨hx, hxv⟩ := mem_inter.mp hx
    obtain ⟨hz, hzv⟩ := mem_inter.mp hz
    obtain ⟨u, hu, rfl⟩ := A.mem_turn.mp hx
    obtain ⟨u', hu', rfl⟩ := A.mem_turn.mp hz
    obtain ⟨v, hv, rfl⟩ := A.mem_turn.mp (mem_inter.mp hy).1
    obtain ⟨v', hv', rfl⟩ := A.mem_turn.mp (mem_inter.mp hw).1
    refine mem_inter.mpr ⟨?_, V.diff hxv hzv⟩
    apply (mem_turn _).mpr
    refine ⟨u - u', ?_, map_sub _ _ _⟩
    apply mem_inter.mpr
    refine ⟨A.diff hu hu', A.mem_turn.mpr ⟨v' - v, A.diff hv' hv, ?_⟩⟩
    apply (σ.op a).injective
    rw [map_sub (σ.op a), map_sub (σ.op e), map_sub, ← σ.comp, ← σ.comp]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, heq, add_comm])

/-- The overlap product increases when each pair is replaced by a sum
and an intersection at twice the radius. -/
theorem mass_step (e t : ℕ) :
    A.mass V σ (e+e) t ≤
      (A.plus (A.turn (σ.op e))).mass V σ e (t+t) *
      (A.meet (A.turn (σ.op e))).mass V σ e (t+t) := by
  unfold mass
  rw [prod_range_add, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
  intro a _
  rw [Nat.add_comm e a]
  exact A.paired V σ e a t

#print axioms size_step
#print axioms mass_step

/-- Distinct short digit sums of rotations of every nonzero element. -/
def Separated (D Q : ℕ) : Prop :=
  ∀ x : E, x ≠ 0 → Function.Injective (fun c : Fin D → Fin Q =>
    ∑ i, (c i).val • σ.op i.val x)

omit [DecidableEq E] in
theorem widen {t u : ℕ} (htu : t ≤ u) : A.atRadius t ⊆ A.atRadius u := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le htu
  intro x hx
  simpa using A.add hx (A.zero a)

omit [DecidableEq E] in
theorem scale {t : ℕ} {x : E} (hx : x ∈ A.atRadius t) (q : ℕ) :
    q • x ∈ A.atRadius (q*t) := by
  induction q with
  | zero => simpa using A.zero 0
  | succ q ih =>
    rw [succ_nsmul, Nat.succ_mul]
    exact A.add ih hx

omit [DecidableEq E] in
theorem sum_mem {ι : Type*} (s : Finset ι) (f : ι → E) (r : ℕ)
    (hf : ∀ i, f i ∈ A.atRadius r) :
    (∑ i ∈ s, f i) ∈ A.atRadius (s.card * r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using A.zero 0
  | @insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    exact A.add (hf a) ih

omit [DecidableEq E] in
theorem all_turns (hs : A.Stable σ 1) {t : ℕ} {x : E} (hx : x ∈ A.atRadius t) (j : ℕ) :
    σ.op j x ∈ A.atRadius t := by
  induction j with
  | zero => rwa [σ.start]
  | succ j ih =>
    rw [Nat.add_comm, σ.comp]
    exact hs _ _ ih

/-- A nonzero invariant family contains a full set of short digit sums
after increasing the radius by the number of digits times the alphabet size. -/
theorem active {D Q t : ℕ} (hd : Separated σ D Q) (hs : A.Stable σ 1)
    {x : E} (hx : x ∈ A.atRadius t) (hne : x ≠ 0) :
    Q ^ D ≤ (A.atRadius (D * Q * t)).card := by
  let f (c : Fin D → Fin Q) := ∑ i, (c i).val • σ.op i.val x
  have hi : Function.Injective f := hd x hne
  have sub : univ.image f ⊆ A.atRadius (D * Q * t) := by
    intro y hy
    obtain ⟨c, _, rfl⟩ := mem_image.mp hy
    have hmem (i : Fin D) : (c i).val • σ.op i.val x ∈ A.atRadius (Q * t) :=
      A.widen (Nat.mul_le_mul_right t (c i).isLt.le)
        (A.scale (A.all_turns σ hs hx i.val) _)
    simpa [f, Nat.mul_assoc] using A.sum_mem univ _ _ hmem
  have := card_le_card sub
  simpa [card_image_of_injective _ hi, Fintype.card_fun] using this

#print axioms active

private def radius (d D Q t : ℕ) := d * (D * Q * (d * t))

private theorem basis_bound {t D Q w : ℕ} (hd : Separated σ D Q)
    (hs : A.Stable σ 1) (hv : (V.atRadius t).card ≤ Q^w) :
    (A.mass V σ 1 t)^D ≤ (A.atRadius (D * Q * t)).card ^ w := by
  unfold mass
  rw [prod_range_one]
  by_cases hx : ∃ x ∈ A.atRadius t, x ≠ 0
  · obtain ⟨x, hx, hne⟩ := hx
    have hb := A.active σ hd hs hx hne
    have hl : ((A.turn (σ.op 0)).atRadius t ∩ V.atRadius t).card ≤ Q^w :=
      (card_le_card inter_subset_right).trans hv
    refine (Nat.pow_le_pow_left hl D).trans ?_
    rw [← pow_mul, Nat.mul_comm w D, pow_mul]
    exact Nat.pow_le_pow_left hb w
  · have hsub : (A.turn (σ.op 0)).atRadius t ∩ V.atRadius t ⊆ ({0} : Finset E) := by
      intro z hz
      obtain ⟨x, hx', rfl⟩ := A.mem_turn.mp (mem_inter.mp hz).1
      rw [mem_singleton, σ.start]
      exact Classical.byContradiction fun hn => hx ⟨_, hx', hn⟩
    have hle := card_le_card hsub
    rw [card_singleton] at hle
    apply (Nat.pow_le_pow_left hle D).trans
    rw [one_pow]
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (card_pos.mpr ⟨0, A.zero _⟩).ne')

/-- Simultaneous induction on the number of pairings. The digit length
and the number of rotations are independent until the final application. -/
private theorem iterate (k D Q t w : ℕ) (hd : Separated σ D Q)
    (hs : A.Stable σ (2^k)) (hv : (V.atRadius (2^k*t)).card ≤ Q^w) :
    (A.mass V σ (2^k) t)^D ≤
      (A.atRadius (radius (2^k) D Q t)).card ^ (2^k*w) := by
  induction k generalizing A t with
  | zero =>
    simp only [pow_zero, one_mul, radius] at hs hv ⊢
    exact A.basis_bound V σ hd hs hv
  | succ k ih =>
    rw [pow_succ, Nat.mul_two] at hs hv ⊢
    let e := 2^k
    let B := A.turn (σ.op e)
    let b := radius e D Q (t+t)
    have hv' : (V.atRadius (e*(t+t))).card ≤ Q^w := by
      rw [Nat.mul_add]
      rw [Nat.add_mul] at hv
      exact hv
    have hp := ih (A.plus B) (t+t) (A.stable_plus σ hs) hv'
    have hm := ih (A.meet B) (t+t) (A.stable_meet σ hs) hv'
    have hsize := A.size_step B b
    have hb : (B.atRadius (b+b)).card = (A.atRadius (b+b)).card :=
      card_image_of_injective _ (σ.op e).injective
    rw [hb] at hsize
    have hr : radius (e+e) D Q t = b+b := by
      unfold b radius
      ring
    calc
      _ ≤ (((A.plus B).mass V σ e (t+t)) * ((A.meet B).mass V σ e (t+t)))^D :=
        Nat.pow_le_pow_left (A.mass_step V σ e t) D
      _ ≤ ((A.plus B).atRadius b).card ^ (e*w) *
          ((A.meet B).atRadius b).card ^ (e*w) := by
        rw [mul_pow]
        exact Nat.mul_le_mul hp hm
      _ ≤ ((A.atRadius (b+b)).card * (A.atRadius (b+b)).card) ^ (e*w) := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left hsize (e*w)
      _ = _ := by rw [mul_pow, hr, Nat.add_mul, pow_add]

/-- Product inequality for two finite families. No unique representation
by generators is assumed. -/
theorem overlap {D Q t w : ℕ} (hD : ∃ k : ℕ, D = 2^k)
    (hd : Separated σ D Q) (hs : A.Stable σ D)
    (hv : (V.atRadius (D*t)).card ≤ Q^w) :
    A.mass V σ D t ≤ (A.atRadius (D^3 * Q * t)).card ^ w := by
  obtain ⟨k, rfl⟩ := hD
  have h := A.iterate V σ k (2^k) Q t w hd hs hv
  have hr : radius (2^k) (2^k) Q t = (2^k)^3 * Q * t := by
    unfold radius
    ring
  rw [hr, Nat.mul_comm (2^k) w, pow_mul] at h
  exact (Nat.pow_le_pow_iff_left (pow_ne_zero k (by decide : (2:ℕ) ≠ 0))).mp h

#print axioms overlap

theorem many {D Q : ℕ} (hQ : 1 < Q) (hD : 0 < D) (hd : Separated σ D Q)
    {a : ℕ} {x : E} (hx : x ∈ A.atRadius Q) (hx' : x ≠ 0)
    (hy : σ.op a x ∈ V.atRadius Q) :
    Q ≤ ((A.turn (σ.op a)).atRadius (Q^2) ∩ V.atRadius (Q^2)).card := by
  let z : Fin D := ⟨0, hD⟩
  let u : Fin Q := ⟨0, Nat.zero_lt_of_lt hQ⟩
  let c (b : Fin Q) (i : Fin D) := if i = z then b else u
  let f (b : Fin Q) := σ.op a (b.val • x)
  have heq (b : Fin Q) : (∑ i, (c b i).val • σ.op i.val x) = b.val • x := by
    rw [sum_eq_single z]
    · simp [c, z, σ.start]
    · intro i _ hi
      simp [c, hi, u]
    · simp
  have hi : Function.Injective f := by
    intro b b' he
    have hbb : c b = c b' := hd x hx' (by
      exact (heq b).trans (((σ.op a).injective he).trans (heq b').symm))
    simpa [c] using congrFun hbb z
  have hsub : univ.image f ⊆
      (A.turn (σ.op a)).atRadius (Q^2) ∩ V.atRadius (Q^2) := by
    intro y hy'
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy'
    have hb : b.val * Q ≤ Q^2 := by rw [sq]; exact Nat.mul_le_mul_right Q b.isLt.le
    refine mem_inter.mpr ⟨A.mem_turn.mpr ⟨_, A.widen hb (A.scale hx b.val), rfl⟩, ?_⟩
    unfold f
    rw [map_nsmul]
    exact V.widen hb (V.scale hy b.val)
  simpa [card_image_of_injective _ hi] using card_le_card hsub

/-- Exponents below the half-period giving a nonzero common value at radius Q. -/
def hits (D Q : ℕ) : Finset ℕ := by
  classical
  exact (range D).filter (fun a =>
    ∃ x ∈ A.atRadius Q, x ≠ 0 ∧ σ.op a x ∈ V.atRadius Q)

theorem mem_hits {D Q a : ℕ} :
    a ∈ A.hits V σ D Q ↔ a < D ∧
      ∃ x ∈ A.atRadius Q, x ≠ 0 ∧ σ.op a x ∈ V.atRadius Q := by
  classical
  simp only [hits, mem_filter, mem_range]

theorem count_hits {D Q u v : ℕ} (hQ : 1 < Q) (hD : ∃ k : ℕ, D = 2^k)
    (hd : Separated σ D Q) (hs : A.Stable σ D)
    (hu : (A.atRadius (D^3*Q*Q^2)).card ≤ Q^u)
    (hv : (V.atRadius (D*Q^2)).card ≤ Q^v) :
    (A.hits V σ D Q).card ≤ u*v := by
  classical
  have hD' : 0 < D := by
    obtain ⟨k, rfl⟩ := hD
    exact Nat.pow_pos (by decide)
  apply (Nat.pow_le_pow_iff_right hQ).mp
  calc
    _ = ∏ _a ∈ A.hits V σ D Q, Q := by rw [prod_const]
    _ ≤ A.mass V σ D (Q^2) := by
      unfold hits mass
      rw [prod_filter]
      apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      intro a _
      split
      · next h =>
          obtain ⟨x, hx, hne, hy⟩ := h
          exact A.many V σ hQ hD' hd hx hne hy
      · exact card_pos.mpr ⟨0, mem_inter.mpr ⟨(A.turn (σ.op a)).zero _, V.zero _⟩⟩
    _ ≤ _ := by
      rw [pow_mul]
      exact (A.overlap V σ hD hd hs hv).trans (Nat.pow_le_pow_left hu _)

theorem two_halves {D Q u v : ℕ} (hQ : 1 < Q) (hD : ∃ k : ℕ, D = 2^k)
    (hd : Separated σ D Q) (hneg : ∀ x, σ.op D x = -x)
    (hu : (A.atRadius (D^3*Q*Q^2)).card ≤ Q^u)
    (hv : (V.atRadius (D*Q^2)).card ≤ Q^v) :
    (A.hits V σ (D+D) Q).card ≤ 2*(u*v) := by
  have hs : A.Stable σ D := fun _ x hx => by rw [hneg]; exact A.neg hx
  have hc := A.count_hits V σ hQ hD hd hs hu hv
  let S := A.hits V σ D Q
  have hsub : A.hits V σ (D+D) Q ⊆ S ∪ S.image (fun i => D+i) := by
    intro a ha
    obtain ⟨ha, x, hx, hn, hy⟩ := (A.mem_hits V σ).mp ha
    by_cases ha' : a < D
    · exact mem_union_left _ ((A.mem_hits V σ).mpr ⟨ha', x, hx, hn, hy⟩)
    · have he : D + (a-D) = a := by omega
      rw [← he, σ.comp, hneg] at hy
      apply mem_union_right
      apply mem_image.mpr
      exact ⟨a-D, (A.mem_hits V σ).mpr ⟨by omega, x, hx, hn, by simpa using V.neg hy⟩, he⟩
  rw [two_mul]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add hc (card_image_le.trans hc)))

#print axioms two_halves

variable {i : ℕ}

/-- Integer combinations of a fixed tuple with a common coefficient bound. -/
def intervals (X : Fin i → E) : Box E where
  atRadius t := (Fintype.piFinset (fun _ : Fin i => Icc (-(t : ℤ)) t)).image
    (fun b => ∑ j, b j • X j)
  zero t := mem_image.mpr ⟨fun _ => 0, by simp, by simp⟩
  neg := by
    intro t x hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨fun j => -(b j), Fintype.mem_piFinset.mpr ?_, ?_⟩
    · intro j
      have := mem_Icc.mp (Fintype.mem_piFinset.mp hb j)
      exact mem_Icc.mpr (by omega)
    · simp [neg_zsmul, sum_neg_distrib]
  add := by
    intro t u x y hx hy
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨fun j => b j + c j, Fintype.mem_piFinset.mpr ?_, ?_⟩
    · intro j
      have hbj := mem_Icc.mp (Fintype.mem_piFinset.mp hb j)
      have hcj := mem_Icc.mp (Fintype.mem_piFinset.mp hc j)
      exact mem_Icc.mpr (by omega)
    · simp [add_zsmul, sum_add_distrib]

theorem card_intervals (X : Fin i → E) (t : ℕ) :
    ((intervals X).atRadius t).card ≤ (2*t+1)^i := by
  have h : (Icc (-(t : ℤ)) t).card = 2*t+1 := by rw [Int.card_Icc]; omega
  apply card_image_le.trans
  rw [Fintype.card_piFinset_const, h]

theorem mem_intervals (X : Fin i → E) {t : ℕ} (b : Fin i → ℤ)
    (hb : ∀ j, -(t : ℤ) ≤ b j ∧ b j ≤ (t : ℤ)) :
    (∑ j, b j • X j) ∈ (intervals X).atRadius t :=
  mem_image.mpr ⟨b, Fintype.mem_piFinset.mpr (fun j => mem_Icc.mpr (hb j)), rfl⟩

private theorem radius_price {d q : ℕ} (hd : 0 < d) (hq : 3*d ≤ q)
    (a : ℕ) (ha : 0 < a) : 2*(d*a)+1 ≤ q*a := by
  have bound : 2*d+1 ≤ q := by omega
  calc
    _ ≤ 2*(d*a)+a := by omega
    _ = (2*d+1)*a := by ring
    _ ≤ _ := Nat.mul_le_mul_right a bound

/-- At most 24 i² exponents yield an overlap of two coefficient boxes,
even if the two coefficient vectors may differ. -/
theorem bounded_shifts (X Y : Fin i → E) {D Q : ℕ} (hQ : 3*D^3 ≤ Q)
    (hD : ∃ k : ℕ, D = 2^k) (hd : Separated σ D Q)
    (hneg : ∀ x, σ.op D x = -x) :
    ((intervals X).hits (intervals Y) σ (D+D) Q).card ≤ 24*i^2 := by
  have hp : 0 < D := by obtain ⟨k, rfl⟩ := hD; exact Nat.pow_pos (by decide)
  have hp' : 0 < D^3 := Nat.pow_pos hp
  have hQ' : 1 < Q := by omega
  have hq : 0 < Q := by omega
  have hle : D ≤ D^3 := Nat.le_self_pow (by decide) D
  have hu : ((intervals X).atRadius (D^3*Q*Q^2)).card ≤ Q^(4*i) := by
    apply (card_intervals X _).trans
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    convert radius_price hp' hQ (Q^3) (Nat.pow_pos hq) using 1 <;> ring
  have hv : ((intervals Y).atRadius (D*Q^2)).card ≤ Q^(3*i) := by
    apply (card_intervals Y _).trans
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    convert radius_price hp (by omega : 3*D ≤ Q) (Q^2) (Nat.pow_pos hq) using 1 <;> ring
  apply ((intervals X).two_halves (intervals Y) σ hQ' hD hd hneg hu hv).trans
  exact le_of_eq (by ring)

#print axioms bounded_shifts

end Box
end ProximityGap.DyadicBoxPolarization
