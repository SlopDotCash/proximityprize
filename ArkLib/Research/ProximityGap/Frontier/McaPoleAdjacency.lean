/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaAnchorLiftBase

/-! # Adjacency prices for the half-rate pole construction

Starting at the root, the five variable levels have prices 18, 17, 17,
17, 19. At the smaller child of a unit difference these prices receive
discounts of 4, 3, 4, 4 respectively on the four non-root levels.
Both the signature and mask recursions carry just one bit of context.
-/

set_option autoImplicit false
namespace ProximityGap.McaPoleAdjacency
open Finset QuotientSignatureCensus QuotientMaskSelections QuotientMaskBudget

def fee (d : ℕ) (prev : Bool) (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n = 1 then
    (if d = 5 then 18 else if d = 1 then 19 else 17) -
      prev.toNat * (if d = 3 then 3 else 4)
  else 70

/-- The first child has exactly one fewer occupied slot than its sibling. -/
def lower (a b : ℕ) : Bool := decide (b = a + 1)

def cost : (d : ℕ) → Bool → Mask d → ℕ
  | 0, _, _ => 0
  | d+1, prev, (_, l, r) =>
    let a := occ (root d l)
    let b := occ (root d r)
    let n := a - b + (b - a)
    fee d prev n + (cost d (lower a b) l + cost d (lower b a) r)

private def radix : ℕ := 2^256
private def stride : ℕ := 132
private def place (k : ℕ) := 131 + stride * k
private def limit : ℕ := radix ^ (place 69 + 1)

private def mergeMass (d : ℕ) (prev : Bool) (a b c e f : ℕ) : ℕ :=
  let u := a
  let v := 2 * radix * b
  let w := radix^2 * c
  let q := radix^stride
  u*u + v*v + w*w + 2*q^(fee d prev 1)*(e*v+2*radix*f*w) + 2*q^70*(u*w)

private def exactMass : ℕ → ℕ → Bool → ℕ
  | 0, x, _ => if x = 7 then 1 else 0
  | d+1, x, prev => mergeMass d prev
      (exactMass d x false) (exactMass d (x+1) false) (exactMass d (x+2) false)
      (exactMass d x true) (exactMass d (x+1) true)

private def packedPole : ℕ → ℕ → Bool → ℕ
  | 0, x, _ => if x = 7 then 1 else 0
  | d+1, x, prev => mergeMass d prev
      (packedPole d x false) (packedPole d (x+1) false) (packedPole d (x+2) false)
      (packedPole d x true) (packedPole d (x+1) true) % limit

private theorem packedPole_correct (d x : ℕ) (prev : Bool) :
    packedPole d x prev ≡ exactMass d x prev [MOD limit] := by
  induction d generalizing x prev with
  | zero => rfl
  | succ d ih =>
    rw [packedPole, exactMass]
    apply (Nat.mod_modEq _ _).trans
    dsimp only [mergeMass]
    have ha := ih x false
    have hb := (ih (x+1) false).mul_left (2 * radix)
    have hc := (ih (x+2) false).mul_left (radix^2)
    have he := ih x true
    have hf := (ih (x+1) true).mul_left (2 * radix)
    exact ((((ha.mul ha).add (hb.mul hb)).add (hc.mul hc)).add
      (((he.mul hb).add (hf.mul hc)).mul_left _)).add ((ha.mul hc).mul_left _)

private def unitGap (a b : Choice) := lower (occ a) (occ b)

private def gap (d : ℕ) (prev : Bool) (a b : Choice) : ℕ :=
  fee d prev ((occ a - occ b) + (occ b - occ a))

/-- Expand the three occupancy classes back to ordered pairs of choices. -/
private theorem merge_eq_sum (d : ℕ) (f : ℕ → Bool → ℕ) (x : ℕ) (prev : Bool) :
    mergeMass d prev (f x false) (f (x+1) false) (f (x+2) false)
      (f x true) (f (x+1) true) =
      ∑ a : Choice, ∑ b : Choice,
        (radix^(occ a) * radix^(occ b) * (radix^stride)^gap d prev a b) *
          (f (x+occ a) (unitGap a b) * f (x+occ b) (unitGap b a)) := by
  unfold mergeMass
  generalize radix = B
  generalize B^stride = q
  simp [Fin.sum_univ_four, gap, unitGap, lower, occ, fee]
  ring

/-- Descendant cost on the census layout, excluding the edge above the root. -/
private def tailCost : ℕ → Bool → (t : Tree) → Tail t → ℕ
  | 0, _, _, _ => 0
  | _+1, _, .leaf _ _, _ => 0
  | d+1, prev, .fork l r, c =>
    gap d prev c.1.1 c.2.1 + (tailCost d (unitGap c.1.1 c.2.1) l c.1.2 +
      tailCost d (unitGap c.2.1 c.1.1) r c.2.2)

private def weight (d : ℕ) (prev : Bool) (t : Tree) (c : Tail t) :=
  size t c + stride * tailCost d prev t c

open scoped Classical in
private theorem combine (d : ℕ) (prev : Bool) (t : Tree) (x y : ℕ) (a b : Choice) :
    (∑ l : Tail t, ∑ r : Tail t,
      if accepted t (x+occ a) (y+occ b) l && accepted t (x+occ b) (y+occ a) r then
        radix ^ weight (d+1) prev (.fork t t) ((a,l),(b,r)) else 0) =
    (radix^(occ a) * radix^(occ b) * (radix^stride)^gap d prev a b) *
      ((∑ l : Tail t, if accepted t (x+occ a) (y+occ b) l then radix ^ weight d (unitGap a b) t l else 0) *
       (∑ r : Tail t, if accepted t (x+occ b) (y+occ a) r then radix ^ weight d (unitGap b a) t r else 0)) := by
  rw [sum_mul, mul_sum]
  apply sum_congr rfl
  intro l _
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro r _
  cases accepted t (x+occ a) (y+occ b) l <;> cases accepted t (x+occ b) (y+occ a) r <;>
    simp [weight, size, tailCost, mul_add, pow_add, pow_mul]
  ac_rfl

private abbrev target (d : ℕ) := shape d (flat d 7) none

open scoped Classical in
/-- The second signature is unrestricted. Its inherited sum can therefore be
arbitrary in the induction, even though negation exchanges sibling occupancies. -/
private theorem exactMass_eq_sum (d x y : ℕ) (prev : Bool) :
    exactMass d x prev = ∑ c : Tail (target d),
      if accepted (target d) x y c then radix ^ weight d prev (target d) c else 0 := by
  induction d generalizing x y prev with
  | zero =>
    change (if x = 7 then 1 else 0) = ∑ _ : Unit,
      if decide (x = 7) && true then radix ^ (0 + stride * 0) else 0
    simp
  | succ d ih =>
    let t := target d
    change _ = ∑ c : (Choice × Tail t) × (Choice × Tail t),
      if accepted t (x + occ c.1.1) (y + occ c.2.1) c.1.2 &&
        accepted t (x + occ c.2.1) (y + occ c.1.1) c.2.2 then
          radix ^ weight (d+1) prev (.fork t t) c else 0
    rw [exactMass, merge_eq_sum]
    simp only [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    rw [sum_comm (s := (univ : Finset (Tail t)))]
    apply sum_congr rfl
    intro b _
    rw [combine, ← ih, ← ih]

private theorem cost_map (d : ℕ) (prev : Bool) (m : Mask d) :
    tailCost d prev (target d) (maskEquiv d (flat d 7) none m).2 = cost d prev m := by
  induction d generalizing prev with
  | zero => rfl
  | succ d ih =>
    rcases m with ⟨a,l,r⟩
    let e := maskEquiv d (flat d 7) none
    change gap d prev (e l).1 (e r).1 +
      (tailCost d (unitGap (e l).1 (e r).1) (target d) (e l).2 +
      tailCost d (unitGap (e r).1 (e l).1) (target d) (e r).2) = _
    simp only [e, root_map, ih]
    rfl

private def key (d : ℕ) (m : Mask d) := count d m + stride * cost d false m

open scoped Classical in
noncomputable def whole (d : ℕ) : Finset (Mask d) :=
  univ.filter fun m => (signatures d m).1 = flat d 7

open scoped Classical in
private theorem whole_mass (d : ℕ) :
    (∑ m ∈ whole d, radix ^ key d m) =
      exactMass d 0 false + 2 * radix * exactMass d 1 false + radix^2 * exactMass d 2 false := by
  let t := target d
  rw [whole, sum_filter]
  calc
    _ = ∑ z : Choice × Tail t, if fullAccepted t z then
        radix ^ (occ z.1 + weight d false t z.2) else 0 := by
      apply Fintype.sum_equiv (maskEquiv d (flat d 7) none)
      intro m
      have he : key d m = occ (root d m) +
          weight d false t (maskEquiv d (flat d 7) none m).2 := by
        unfold key weight
        rw [← cost_map, ← count_map d (flat d 7) none m, fullSize, root_map, add_assoc]
      simp only [he, t, target, fullAccepted, root_map, accepted_iff, fits, and_true, signatures]
    _ = ∑ a : Choice, radix^(occ a) * exactMass d (occ a) false := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro a _
      rw [exactMass_eq_sum d (occ a) (occ a)]
      simp [fullAccepted, pow_add, mul_sum, t]
    _ = _ := by
      simp [Fin.sum_univ_four, occ]
      ring

private def census : ℕ :=
  packedPole 6 0 false + 2 * radix * packedPole 6 1 false + radix^2 * packedPole 6 2 false

private def massAt (k : ℕ) := census / radix ^ place k % radix

noncomputable def band (s : Finset ℕ) : Finset (Mask 6) :=
  (whole 6).filter fun m => count 6 m = 131 ∧ cost 6 false m ∈ s

private theorem count_bound (d : ℕ) (m : Mask d) : count d m + 2 ≤ 4 * 2^d := by
  have ho (a : Choice) : occ a ≤ 2 := by unfold occ; split_ifs <;> decide
  induction d with
  | zero =>
    change occ m + 2 ≤ 4 * 2^0
    have := ho m
    omega
  | succ d ih =>
    rcases m with ⟨a,l,r⟩
    rw [count, pow_succ]
    have := ho a
    have hl := ih l
    have hr := ih r
    omega

set_option maxRecDepth 10000 in
open scoped Classical in
private theorem band_card {s : Finset ℕ} (hs : ∀ k ∈ s, k ≤ 69) :
    (band s).card = ∑ k ∈ s, massAt k := by
  have room : (whole 6).card < radix := by
    have h : (whole 6).card ≤ Fintype.card (Mask 6) := card_le_univ _
    rw [Fintype.card_congr (maskEquiv 6 (flat 6 7) none), card_masks] at h
    exact h.trans_lt (by decide +kernel)
  have h : census ≡ ∑ m ∈ whole 6, radix ^ key 6 m [MOD limit] := by
    rw [whole_mass]
    exact ((packedPole_correct 6 0 false).add ((packedPole_correct 6 1 false).mul_left _)).add
      ((packedPole_correct 6 2 false).mul_left _)
  have hm : (band s : Set (Mask 6)).MapsTo (cost 6 false) s := by
    intro m
    change m ∈ band s → cost 6 false m ∈ s
    rw [band, mem_filter]
    exact fun hx => hx.2.2
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro k hk
  have hdiv : radix ^ place k * radix ∣ limit := by
    rw [← pow_succ, limit]
    apply Nat.pow_dvd_pow
    have := hs k hk
    unfold place stride
    omega
  have hd : massAt k = (∑ m ∈ whole 6, radix ^ key 6 m) / radix ^ place k % radix := by
    unfold massAt
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
    exact congrArg (· / radix ^ place k) (h.of_dvd hdiv)
  rw [hd, digit_count _ _ _ _ room, band, filter_filter]
  apply congrArg Finset.card
  apply filter_congr
  intro m _
  have he : key 6 m = place k ↔ count 6 m = 131 ∧ cost 6 false m = k := by
    have := count_bound 6 m
    unfold key place stride
    omega
  rw [he]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hk⟩, h.2⟩⟩


def primary : Finset ℕ := (range 70).filter fun i =>
  i ≠ 53 ∧ i ≠ 55 ∧ i ≠ 57

def lowerBand : Finset ℕ := (range 68).filter fun i =>
  i ≠ 51 ∧ i ≠ 53 ∧ i ≠ 55 ∧ i ≠ 56 ∧ i ≠ 57 ∧ i ≠ 66

set_option maxRecDepth 10000 in
set_option maxHeartbeats 48000000 in
-- All three budgets use the same packed census.
theorem masses :
    (band primary).card = 86760049213658200505705942209282707739872 ∧
    (band {53}).card = 5528352360945206907837522227323240366080 ∧
    (band lowerBand).card = 36212123455340369842722243670659468557536 ∧
    (band {66}).card = 14640886041803200201353223894189267673088 := by
  rw [band_card (s := primary) (by
      intro i hi
      have := mem_range.mp (mem_filter.mp hi).1
      omega), band_card (s := {53}) (by simp),
    band_card (s := lowerBand) (by
      intro i hi
      have := mem_range.mp (mem_filter.mp hi).1
      omega), band_card (s := {66}) (by simp)]
  simp only [primary, lowerBand, sum_filter, sum_singleton, sum_range_succ, sum_range_zero]
  decide +kernel

#print axioms masses
end ProximityGap.McaPoleAdjacency
