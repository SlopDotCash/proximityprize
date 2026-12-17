/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Tactic.Linarith

/-!
# Two counts of mismatched active coordinates

The first count bounds exact matches using the number of branches above
each coordinate pair. The second prices gaps to the next multiple of
the repetition factor in both orientations. The hypotheses are supplied by the collision curve and its cyclic
action in `docs/research/proximity-gap/apolar-orbit-weights.md`.
-/

set_option autoImplicit false

namespace ProximityGap.ApolarOrbitWeights

open Finset

variable {X Y J : Type*} [DecidableEq X] [DecidableEq Y]

/-- The union of the failed conditions in a row costs at most the sum
of the individual omissions. The common ambient set may be larger than
the original list of candidates. -/
theorem simultaneous (s : Finset X) (I : Finset J) (miss : J → Finset X) (b u : ℕ)
    (hb : b ≤ s.card + b / u) (hu : 1 ≤ u)
    (hm : ∀ i ∈ I, u * (miss i).card ≤ b)
    (hr : 100 * (I.card + 1) ≤ u) :
    99 * b ≤ 100 * (s \ I.biUnion miss).card := by
  have h₁ : u * (I.biUnion miss).card ≤ I.card * b := by
    calc
      _ ≤ u * ∑ i ∈ I, (miss i).card := Nat.mul_le_mul_left u card_biUnion_le
      _ = ∑ i ∈ I, u * (miss i).card := mul_sum _ _ _
      _ ≤ ∑ _ ∈ I, b := sum_le_sum hm
      _ = I.card * b := by simp
  have h₂ : s.card ≤ (s \ I.biUnion miss).card + (I.biUnion miss).card :=
    (card_le_card (show s ⊆ (s \ I.biUnion miss) ∪ I.biUnion miss from
      fun x hx => by simp only [mem_union, mem_sdiff]; tauto)).trans (card_union_le _ _)
  have h₃ := Nat.mul_div_le b u
  have h₄ := Nat.mul_le_mul_left u (show b ≤
      (s \ I.biUnion miss).card + (I.biUnion miss).card + b / u by omega)
  have h₅ := Nat.mul_le_mul_right b hr
  apply Nat.le_of_mul_le_mul_left _ hu
  nlinarith

/-- A word with few rotations preserving it has few matches across
any set on which all rotations act by bijections. -/
theorem exact_matches (r : ℕ) (U E : Finset Y) (I : Finset J)
    (move : J → Y → Y) (hmap : ∀ i ∈ I, Set.InjOn (move i) ↑E)
    (closed : ∀ i ∈ I, ∀ y ∈ E, move i y ∈ U)
    (hf : ∀ y ∈ U, (I.filter (fun i => y ∈ E.image (move i))).card ≤ r)
    : I.card * E.card ≤ U.card * r := by
  have hcount : I.card * E.card =
      ∑ y ∈ U, (I.filter fun i => y ∈ E.image (move i)).card := by
    calc
      _ = ∑ i ∈ I, (E.image (move i)).card := by
        rw [sum_congr (s₂ := I) rfl (g := fun _ => E.card)
          (fun i hi' => card_image_of_injOn (hmap i hi'))]
        simp
      _ = ∑ i ∈ I, ∑ y ∈ U, if y ∈ E.image (move i) then 1 else 0 := by
        refine sum_congr rfl fun i hi' => ?_
        have hsub : E.image (move i) ⊆ U := by
          intro y hy
          obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
          exact closed i hi' z hz
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
        simp
      _ = _ := by rw [sum_comm]; simp
  have h := sum_le_sum hf
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, ← hcount] at h
  exact h

/-- A mismatch counted at a fixed shift has a unique preimage. -/
theorem one_sided (Z : Finset X) (I : Finset J) (errors : Finset Y)
    (contributes : X → J → Prop) [∀ x j, Decidable (contributes x j)]
    (move : J → X → Y)
    (inj : ∀ j ∈ I, Set.InjOn (move j) ↑Z)
    (bad : ∀ z ∈ Z, ∀ j ∈ I, contributes z j → move j z ∈ errors) :
    (∑ z ∈ Z, (I.filter (contributes z)).card) ≤ I.card * errors.card := by
  calc
    _ = ∑ z ∈ Z, ∑ j ∈ I, if contributes z j then 1 else 0 := by simp
    _ = ∑ j ∈ I, (Z.filter fun z => contributes z j).card := by
      rw [sum_comm]
      simp
    _ ≤ ∑ _ ∈ I, errors.card := by
      refine sum_le_sum fun j hj => card_le_card_of_injOn (move j) ?_ ?_
      · intro z hz
        exact bad z (mem_filter.mp hz).1 j hj (mem_filter.mp hz).2
      · exact (inj j hj).mono (filter_subset _ _)
    _ = _ := by simp

/-- The price of a branch with word weights `x,y` and one-sided
mismatch counts `i,j`. Gaps round upwards to the same modulus.
If the first word is properly contained in the second, the excess
pays the drop in the rounding gap. -/
theorem branch_charge (x y i j dx dy r : ℕ)
    (bal : x + j = y + i) (ry : r ∣ y + dy)
    (minimal : ∀ z : ℕ, x ≤ z → r ∣ z → dx ≤ z - x) :
    dx ≤ j + dx*i + dy*j + (if i+j = 0 then dy else 0) := by
  by_cases hi : 1 ≤ i
  · have h := Nat.mul_le_mul_left dx hi
    omega
  have h := minimal (y + dy) (by omega) ry
  by_cases hj : 1 ≤ j
  · have h' := Nat.mul_le_mul_left dy hj
    omega
  rw [if_pos (by omega)]
  omega

/-- Sum the branch prices. A branch is a point of the normalization,
so different branches at the same coordinate pair remain different. -/
theorem sum_prices (Z : Finset J) (dx dy i j : J → ℕ)
    (hb : ∀ z ∈ Z, dx z ≤ j z + dx z*i z + dy z*j z +
      (if i z+j z = 0 then dy z else 0)) :
    (∑ z ∈ Z, dx z) ≤ (∑ z ∈ Z, j z) + (∑ z ∈ Z, dx z*i z) +
      (∑ z ∈ Z, dy z*j z) + ∑ z ∈ Z, (if i z+j z = 0 then dy z else 0) := by
  simpa only [sum_add_distrib] using sum_le_sum hb

/-- The genus penalty rules out a completely matching word of low
repetition on a saturated orbit of length 65536. -/
theorem saturated_orbit (b g : ℤ) (hb : 0 < b)
    (hg : 268435462*b+6 ≤ 6*g)
    (hs : 65536*b^2 ≤ 32768*(2*(b-1)^2 - 2*g + 65536*b)) : False := by
  nlinarith

/-- Cauchy--Schwarz after charging multiplicities to the genus defect.
The conclusion is in thousandths of the coordinate degree. -/
theorem matching_price (b m h p : ℤ) (hb : 44739245 ≤ b) (hm : 0 ≤ m)
    (choice : (h = 262144 ∧ p = 710) ∨ (h = 524288 ∧ p = 355))
    (hs : h^2*m^2 ≤ 17179869184*(2*b^2 + h*b)) :
    1000*m ≤ p*b := by
  by_contra hn
  have hpos : 0 ≤ b*(b-44739245) := mul_nonneg (by omega) (by omega)
  rcases choice with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hprod : 0 < (1000*m - 710*b)*(1000*m + 710*b) :=
      mul_pos (by omega) (by omega)
    nlinarith
  · have hprod : 0 < (1000*m - 355*b)*(1000*m + 355*b) :=
      mul_pos (by omega) (by omega)
    nlinarith

/-- The upward gap on a set of representatives of nonempty orbits
cannot be smaller than the global residue requires. -/
theorem rounding_gap (n g : ℕ) (hd : 32 ∣ n + g) :
    (805306375 ≤ n → n ≤ 805306376 → 24 ≤ g) ∧
    (805306377 ≤ n → n ≤ 805306380 → 20 ≤ g) := by
  constructor <;> intros <;> omega

/-- `x` and `y` are total gap weights divided by the orbit length,
with all inequalities scaled by one thousand. Apply the inequality
in both directions before selecting the larger total. -/
theorem mismatch_contradiction (x y m p u : ℚ) (hx : 0 ≤ x)
    (choice : (p = 710 ∧ u = 36 ∧ m ≤ 5 ∧ 24 ≤ y) ∨
      (p = 355 ∧ u = 71 ∧ m ≤ 9 ∧ 20 ≤ y))
    (h₁ : 999*x ≤ 1000*m + u*(x+y) + p*y)
    (h₂ : 999*y ≤ 1000*m + u*(x+y) + p*y) : False := by
  rcases choice with ⟨rfl,rfl,_,_⟩ | ⟨rfl,rfl,_,_⟩ <;> linarith

/-- A pure rotation of the second coordinate has an even stronger
mismatch price because every nonempty first word is full. -/
theorem kernel_order (n r m g : ℕ)
    (cases : (n = 805306374 ∧ r = 4 ∧ m = 0) ∨
      (805306375 ≤ n ∧ n ≤ 805306377 ∧ r = 16 ∧ m ≤ 6) ∨
      (805306378 ≤ n ∧ n ≤ 805306380 ∧ r = 32 ∧ m ≤ 9))
    (h : r ∣ n + g) : 100 * m < 99 * g := by
  rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨_,_,rfl,_⟩ | ⟨_,_,rfl,_⟩ <;> omega

/-- The coordinate-image genus inequality forces a high degree even
with only the initial family of 268435457 marked parameters. -/
theorem image_degree (b g : ℤ) (hb : 1 ≤ b)
    (hl : 268435453*b + 6 ≤ 6*g) (hu : g ≤ (b-1)^2) :
    44739245 ≤ b := by
  by_contra hn
  have hq : 0 ≤ b * (44739244-b) := mul_nonneg (by omega) (by omega)
  nlinarith

/-- Orders of a projection and its kernel give three power-image bounds. -/
theorem image_heights (b c h : ℕ) (hb : 44739245 ≤ b)
    (hd : h*c = 1073741824*b) :
    (c ≤ 4194304 → 11453246720 ≤ h) ∧
    (c ≤ 1048576 → 45812986880 ≤ h) ∧
    (44739246 ≤ b → c ≤ 65536 → 733007806464 ≤ h) := by
  have hprod (k : ℕ) (hc : c ≤ k) := Nat.mul_le_mul_left h hc
  refine ⟨fun hc => ?_,fun hc => ?_,fun hb' hc => ?_⟩
  · have := hprod 4194304 hc
    omega
  · have := hprod 1048576 hc
    omega
  · have := hprod 65536 hc
    omega

#print axioms image_degree
#print axioms image_heights
#print axioms simultaneous
#print axioms exact_matches
#print axioms one_sided
#print axioms branch_charge
#print axioms sum_prices
#print axioms saturated_orbit
#print axioms matching_price
#print axioms rounding_gap
#print axioms mismatch_contradiction
#print axioms kernel_order

end ProximityGap.ApolarOrbitWeights
