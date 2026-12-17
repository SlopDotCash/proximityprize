/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.MobiusSubgroupBound

/-! # Collisions after two rank drops in the quarter-rate construction

Two maps have the same zero and pole, and differ by a nonzero scale.
Bound their coincidences on arbitrary subsets of two cosets. The hypotheses
are on the original coordinates, before rescaling to roots of unity.
-/

set_option autoImplicit false

namespace ProximityGap.PlanarQuartetOverlap
open Finset

/-- Five rectangular interpolation profiles. The last two localize one map
to one of the four fibers on which the common roots are chosen. -/
inductive Profile
  | fullFull | fullPair | pairPair | fullSingle | pairSingle

structure Data where
  n : ℕ
  m : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  cap : ℕ

def profile : Profile → Data
  | .fullFull => ⟨2 ^ 30, 2 ^ 30, 1048576, 2048, 1024, 3143680⟩
  | .fullPair => ⟨2 ^ 30, 2 ^ 27, 524288, 4096, 256, 1570560⟩
  | .pairPair => ⟨2 ^ 27, 2 ^ 27, 262144, 1024, 512, 785408⟩
  | .fullSingle => ⟨2 ^ 30, 2 ^ 26, 419430, 5243, 160, 1245762⟩
  | .pairSingle => ⟨2 ^ 27, 2 ^ 26, 209715, 1311, 320, 623361⟩

private theorem checks (i : Profile) :
    let r := profile i
    0 < r.n ∧ 0 < r.m ∧ 0 < r.a ∧ 0 < r.c ∧ r.a ≤ r.n ∧
    r.a * r.c ≤ r.m ∧ r.a - 1 + r.n * (r.c - 1) < 2 ^ 40 ∧ r.a ≤ 2 ^ 40 ∧
    r.a * (r.a + (r.a - 1)) < r.b * (r.a * r.c) ∧
    r.a - 1 + r.n * (r.c - 1) + r.m * (r.b - 1) < r.a * (r.cap + 1) := by
  cases i <;> decide

variable {F : Type*} [Field F] {a b u v : F} {p : ℕ} [CharP F p]

/-- Bound the number of distinct coincident labels using any choice of
preimages in the two cosets. The second preimage need not be injective. -/
theorem collision (hp : p.Prime) (hchar : 2 ^ 40 ≤ p)
    (hab : a ≠ b) (hsq : b ^ 2 ≠ a ^ 2) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (i : Profile) {T : Type*} [Fintype T] (x y : T → F)
    (hi : Function.Injective x) (s t : F) (hs : s ≠ 0) (ht : t ≠ 0)
    (hx : ∀ z, (x z / s) ^ (profile i).n = 1)
    (hy : ∀ z, (y z / t) ^ (profile i).m = 1)
    (heq : ∀ z, u * (x z - a) * (y z - b) = v * (y z - a) * (x z - b)) :
    Fintype.card T ≤ (profile i).cap := by
  obtain ⟨hn,hm,ha,hc,han,hsize,he,hd,hgap,hcap⟩ := checks i
  let A := u*b - v*a
  let B := (v-u)*a*b
  let C := u-v
  let D := v*b - u*a
  have hdet : A*s * (t*D) - B * (t*C*s) ≠ 0 := by
    have eq : A*s * (t*D) - B * (t*C*s) = s*t*u*v*(a-b) ^ 2 := by
      dsimp [A,B,C,D]
      ring
    rw [eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs ht) hu) hv)
      (pow_ne_zero _ (sub_ne_zero.mpr hab))
  have hanti : A*s ≠ 0 ∨ t*D ≠ 0 := by
    by_cases h : A = 0
    · right
      apply mul_ne_zero ht
      intro hD
      have hz : u * (b ^ 2 - a ^ 2) = 0 := by
        dsimp [A,D] at h hD
        linear_combination b*h + a*hD
      exact mul_ne_zero hu (sub_ne_zero.mpr hsq) hz
    · exact Or.inl (mul_ne_zero h hs)
  have graph (z : T) : A*s * (x z / s) + B = (y z / t) * (t*C*s * (x z / s) + t*D) := by
    dsimp only [A,B,C,D]
    field_simp
    linear_combination -heq z
  have h := MobiusSubgroupBound.rectangular_graph_all_graded
    (B := (profile i).b) hp hn hm ha hc han hsize (he.trans_le hchar) (hd.trans hchar)
    hgap (fun z => x z / s) (fun z => y z / t)
    (fun _ _ eq => hi ((div_left_inj' hs).mp eq)) hx hy hdet
    (Or.inr (mul_ne_zero (mul_ne_zero ht (sub_ne_zero.mpr huv)) hs)) hanti graph
  exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_left (h.trans_lt hcap) (Nat.zero_le _))

/-- The scalar requested by a noncore site on a direction of scale u. -/
def label (a b u x : F) : F := u * (x-a) / (x-b)

theorem injective_off_pole (hab : a ≠ b) (hu : u ≠ 0) (S : Finset F)
    (hb : ∀ x ∈ S, x ≠ b) : Set.InjOn (label a b u) (S : Set F) := by
  intro x hx y hy he
  have h := (div_eq_div_iff (sub_ne_zero.mpr (hb x hx))
    (sub_ne_zero.mpr (hb y hy))).mp he
  have eq : u * (a-b) * (x-y) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (mul_ne_zero hu (sub_ne_zero.mpr hab)))

variable [DecidableEq F]

/-- A graph bound on actual image intersections, with no assumption on
which points of the cosets survive deletion. -/
theorem overlap (hp : p.Prime) (hchar : 2 ^ 40 ≤ p)
    (hab : a ≠ b) (hsq : b ^ 2 ≠ a ^ 2) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (i : Profile) (S T : Finset F)
    (s t : F) (hs : s ≠ 0) (ht : t ≠ 0)
    (hx : ∀ x ∈ S, x ≠ b ∧ (x / s) ^ (profile i).n = 1)
    (hy : ∀ y ∈ T, y ≠ b ∧ (y / t) ^ (profile i).m = 1) :
    (S.image (label a b u) ∩ T.image (label a b v)).card ≤ (profile i).cap := by
  let U := S.image (label a b u) ∩ T.image (label a b v)
  have left (z : ↥U) := mem_image.mp (mem_inter.mp z.property).1
  have right (z : ↥U) := mem_image.mp (mem_inter.mp z.property).2
  choose x hxs ex using left
  choose y hyt ey using right
  have inj : Function.Injective x := fun z w h => Subtype.ext
    ((ex z).symm.trans ((congrArg (label a b u) h).trans (ex w)))
  have h := collision hp hchar hab hsq hu hv huv i x y inj s t hs ht
    (fun z => (hx _ (hxs z)).2) (fun z => (hy _ (hyt z)).2) (fun z =>
      (div_eq_div_iff (sub_ne_zero.mpr (hx _ (hxs z)).1)
        (sub_ne_zero.mpr (hy _ (hyt z)).1)).mp ((ex z).trans (ey z).symm))
  simpa only [Fintype.card_coe, U] using h

/-- When one private map is restricted to a single fiber, its flags
against two full maps and nine two-fiber maps fit in half the root quota. -/
theorem flags (hab : a ≠ b) (hu : u ≠ 0) (S : Finset F) (hb : ∀ x ∈ S, x ≠ b)
    (others : ℕ → Finset F)
    (bound : ∀ i < 11, (others i ∩ S.image (label a b u)).card ≤
      if i < 2 then (profile .fullSingle).cap else (profile .pairSingle).cap) :
    (S.filter (fun x => label a b u x ∈ (range 11).biUnion others)).card ≤ 8101773 := by
  let R := S.filter (fun x => label a b u x ∈ (range 11).biUnion others)
  have hinj := (injective_off_pole hab hu S hb).mono (show (R : Set F) ⊆ S from
    fun _ hx => (mem_filter.mp hx).1)
  have sub : R.image (label a b u) ⊆ (range 11).biUnion others ∩ S.image (label a b u) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_inter.mpr ⟨(mem_filter.mp hx).2, mem_image_of_mem _ (mem_filter.mp hx).1⟩
  calc
    R.card = (R.image (label a b u)).card := (card_image_of_injOn hinj).symm
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ i ∈ range 11, (others i ∩ S.image (label a b u)).card := by
      rw [biUnion_inter]
      exact card_biUnion_le
    _ ≤ ∑ i ∈ range 11, if i < 2 then (profile .fullSingle).cap else
        (profile .pairSingle).cap := sum_le_sum (fun i hi => bound i (mem_range.mp hi))
    _ = 8101773 := by decide

/-- Upper cost for colliding with the next set in the union. Order the
full maps first, then the two-fiber maps, then the protected ones. -/
def cost (full ordinary j i : ℕ) : ℕ :=
  if ordinary ≤ i then 0 else if i < full then (profile .fullFull).cap
  else if j < full then (profile .fullPair).cap else (profile .pairPair).cap

private theorem count {α : Type*} [DecidableEq α] (S : ℕ → Finset α)
    (full ordinary n : ℕ) (h : ∀ i < n, ∀ j < i, (S j ∩ S i).card ≤ cost full ordinary j i) :
    ∑ i ∈ range n, (S i).card ≤ ((range n).biUnion S).card +
      ∑ i ∈ range n, ∑ j ∈ range i, cost full ordinary j i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have old := ih (fun i hi => h i (by omega))
    have added : (((range n).biUnion S) ∩ S n).card ≤ ∑ j ∈ range n, cost full ordinary j n := by
      rw [biUnion_inter]
      exact card_biUnion_le.trans (sum_le_sum (fun j hj => h n (by omega) j (mem_range.mp hj)))
    have total := card_union_add_card_inter ((range n).biUnion S) (S n)
    rw [sum_range_succ, sum_range_succ (f := fun i => ∑ j ∈ range i, cost full ordinary j i),
      range_add_one, biUnion_insert, union_comm (S n)]
    omega

/-- Quarter-rate total with four protected maps. -/
theorem quarter {α : Type*} [DecidableEq α] (S : ℕ → Finset α)
    (mass : 33 * 2 ^ 26 ≤ ∑ i ∈ range 12, (S i).card)
    (h : ∀ i < 12, ∀ j < i, (S j ∩ S i).card ≤ cost 2 8 j i) :
    2180820992 ≤ ((range 12).biUnion S).card := by
  have hsum := count S 2 8 12 h
  have eq : (∑ i ∈ range 12, ∑ j ∈ range i, cost 2 8 j i) = 33771520 := by decide
  rw [eq] at hsum
  omega

/-- Half-rate total for six unrestricted and seven single-coset maps. -/
theorem half {α : Type*} [DecidableEq α] (S : ℕ → Finset α)
    (mass : 17 * 2 ^ 27 ≤ ∑ i ∈ range 13, (S i).card)
    (h : ∀ i < 13, ∀ j < i, (S j ∩ S i).card ≤ cost 6 13 j i) :
    2152089088 ≤ ((range 13).biUnion S).card := by
  have hsum := count S 6 13 13 h
  have eq : (∑ i ∈ range 13, ∑ j ∈ range i, cost 6 13 j i) = 129612288 := by decide
  rw [eq] at hsum
  omega

#print axioms collision
#print axioms overlap
#print axioms flags
#print axioms quarter
#print axioms half

end ProximityGap.PlanarQuartetOverlap
