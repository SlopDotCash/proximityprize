/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaAnchorLiftBase

/-! # Weighted sibling differences for half-rate failure

Count all root choices. A unit difference costs seven immediately above
the forced zero differences, two at the root and four elsewhere.
A double difference lies outside the range of interest.
-/

set_option autoImplicit false
namespace ProximityGap.McaPoleMass
open Finset QuotientSignatureCensus QuotientMaskSelections QuotientMaskBudget

def fee (d n : ℕ) : ℕ :=
  if n = 0 then 0 else if n = 1 then (if d = 1 then 7 else if d = 5 then 2 else 4) else 20

def cost : (d : ℕ) → Mask d → ℕ
  | 0, _ => 0
  | d+1, (_, l, r) =>
    let a := occ (root d l)
    let b := occ (root d r)
    fee d (a - b + (b - a)) + (cost d l + cost d r)

private def radix : ℕ := 2^256
private def stride : ℕ := 132
private def place (k : ℕ) := 131 + stride * k
private def limit : ℕ := radix ^ (place 19 + 1)

private def mergeMass (d a b c : ℕ) : ℕ :=
  let u := a
  let v := 2 * radix * b
  let w := radix^2 * c
  let q := radix^stride
  u*u + v*v + w*w + 2*q^(fee d 1)*v*(u+w) + 2*q^20*(u*w)

private def exactMass : ℕ → ℕ → ℕ
  | 0, x => if x = 7 then 1 else 0
  | d+1, x => mergeMass d (exactMass d x) (exactMass d (x+1)) (exactMass d (x+2))

private def packedPole : ℕ → ℕ → ℕ
  | 0, x => if x = 7 then 1 else 0
  | d+1, x =>
    mergeMass d (packedPole d x) (packedPole d (x+1)) (packedPole d (x+2)) % limit

private theorem packedPole_correct (d x : ℕ) : packedPole d x ≡ exactMass d x [MOD limit] := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [packedPole, exactMass]
    apply (Nat.mod_modEq _ _).trans
    dsimp only [mergeMass]
    have ha := ih x
    have hb := (ih (x+1)).mul_left (2 * radix)
    have hc := (ih (x+2)).mul_left (radix^2)
    exact ((((ha.mul ha).add (hb.mul hb)).add (hc.mul hc)).add
      ((hb.mul_left _).mul (ha.add hc))).add ((ha.mul hc).mul_left _)

private def gap (d : ℕ) (a b : Choice) : ℕ := fee d ((occ a - occ b) + (occ b - occ a))

/-- Expand the three occupancy classes back to ordered pairs of choices. -/
private theorem merge_eq_sum (d : ℕ) (f : ℕ → ℕ) (x : ℕ) :
    mergeMass d (f x) (f (x+1)) (f (x+2)) =
      ∑ a : Choice, ∑ b : Choice,
        (radix^(occ a) * radix^(occ b) * (radix^stride)^gap d a b) *
          (f (x+occ a) * f (x+occ b)) := by
  unfold mergeMass
  generalize radix = B
  generalize B^stride = q
  by_cases hd : d = 1
  · simp [Fin.sum_univ_four, gap, occ, fee, hd]
    ring
  by_cases he : d = 5 <;> simp [Fin.sum_univ_four, gap, occ, fee, hd, he] <;> ring

/-- Descendant cost on the census layout, excluding the edge above the root. -/
private def tailCost : ℕ → (t : Tree) → Tail t → ℕ
  | 0, _, _ => 0
  | _+1, .leaf _ _, _ => 0
  | d+1, .fork l r, c => gap d c.1.1 c.2.1 + (tailCost d l c.1.2 + tailCost d r c.2.2)

private def weight (d : ℕ) (t : Tree) (c : Tail t) := size t c + stride * tailCost d t c

open scoped Classical in
private theorem combine (d : ℕ) (t : Tree) (x y : ℕ) (a b : Choice) :
    (∑ l : Tail t, ∑ r : Tail t,
      if accepted t (x+occ a) (y+occ b) l && accepted t (x+occ b) (y+occ a) r then
        radix ^ weight (d+1) (.fork t t) ((a,l),(b,r)) else 0) =
    (radix^(occ a) * radix^(occ b) * (radix^stride)^gap d a b) *
      ((∑ l : Tail t, if accepted t (x+occ a) (y+occ b) l then radix ^ weight d t l else 0) *
       (∑ r : Tail t, if accepted t (x+occ b) (y+occ a) r then radix ^ weight d t r else 0)) := by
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
private theorem exactMass_eq_sum (d x y : ℕ) :
    exactMass d x = ∑ c : Tail (target d),
      if accepted (target d) x y c then radix ^ weight d (target d) c else 0 := by
  induction d generalizing x y with
  | zero =>
    change (if x = 7 then 1 else 0) = ∑ _ : Unit,
      if decide (x = 7) && true then radix ^ (0 + stride * 0) else 0
    simp
  | succ d ih =>
    let t := target d
    change _ = ∑ c : (Choice × Tail t) × (Choice × Tail t),
      if accepted t (x + occ c.1.1) (y + occ c.2.1) c.1.2 &&
        accepted t (x + occ c.2.1) (y + occ c.1.1) c.2.2 then
          radix ^ weight (d+1) (.fork t t) c else 0
    rw [exactMass, merge_eq_sum]
    simp only [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    rw [sum_comm (s := (univ : Finset (Tail t)))]
    apply sum_congr rfl
    intro b _
    rw [combine, ← ih, ← ih]

private theorem cost_map (d : ℕ) (m : Mask d) :
    tailCost d (target d) (maskEquiv d (flat d 7) none m).2 = cost d m := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rcases m with ⟨a,l,r⟩
    let e := maskEquiv d (flat d 7) none
    change gap d (e l).1 (e r).1 +
      (tailCost d (target d) (e l).2 + tailCost d (target d) (e r).2) = _
    simp only [e, root_map, ih]
    rfl

private def key (d : ℕ) (m : Mask d) := count d m + stride * cost d m

open scoped Classical in
noncomputable def whole (d : ℕ) : Finset (Mask d) :=
  univ.filter fun m => (signatures d m).1 = flat d 7

open scoped Classical in
private theorem whole_mass (d : ℕ) :
    (∑ m ∈ whole d, radix ^ key d m) =
      exactMass d 0 + 2 * radix * exactMass d 1 + radix^2 * exactMass d 2 := by
  let t := target d
  rw [whole, sum_filter]
  calc
    _ = ∑ z : Choice × Tail t, if fullAccepted t z then
        radix ^ (occ z.1 + weight d t z.2) else 0 := by
      apply Fintype.sum_equiv (maskEquiv d (flat d 7) none)
      intro m
      have he : key d m = occ (root d m) +
          weight d t (maskEquiv d (flat d 7) none m).2 := by
        unfold key weight
        rw [← cost_map, ← count_map d (flat d 7) none m, fullSize, root_map, add_assoc]
      simp only [he, t, target, fullAccepted, root_map, accepted_iff, fits, and_true, signatures]
    _ = ∑ a : Choice, radix^(occ a) * exactMass d (occ a) := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro a _
      rw [exactMass_eq_sum d (occ a) (occ a)]
      simp [fullAccepted, pow_add, mul_sum, t]
    _ = _ := by
      simp [Fin.sum_univ_four, occ]
      ring

private def census : ℕ :=
  packedPole 6 0 + 2 * radix * packedPole 6 1 + radix^2 * packedPole 6 2

private def massAt (k : ℕ) := census / radix ^ place k % radix

noncomputable def band (s : Finset ℕ) : Finset (Mask 6) :=
  (whole 6).filter fun m => count 6 m = 131 ∧ cost 6 m ∈ s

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
private theorem band_card {s : Finset ℕ} (hs : ∀ k ∈ s, k ≤ 19) :
    (band s).card = ∑ k ∈ s, massAt k := by
  have room : (whole 6).card < radix := by
    have h : (whole 6).card ≤ Fintype.card (Mask 6) := card_le_univ _
    rw [Fintype.card_congr (maskEquiv 6 (flat 6 7) none), card_masks] at h
    exact h.trans_lt (by decide +kernel)
  have h : census ≡ ∑ m ∈ whole 6, radix ^ key 6 m [MOD limit] := by
    rw [whole_mass]
    exact ((packedPole_correct 6 0).add ((packedPole_correct 6 1).mul_left _)).add
      ((packedPole_correct 6 2).mul_left _)
  have hm : (band s : Set (Mask 6)).MapsTo (cost 6) s := by
    intro m
    change m ∈ band s → cost 6 m ∈ s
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
  have he : key 6 m = place k ↔ count 6 m = 131 ∧ cost 6 m = k := by
    have := count_bound 6 m
    unfold key place stride
    omega
  rw [he]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hk⟩, h.2⟩⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
-- The kernel computes both bands of the truncated bivariate generating function.
theorem two_masses :
    (band (range 17)).card = 38354145794695107825885773332065708414176 ∧
    (band {17, 19}).card = 69721873651525764515415753901416370786304 := by
  rw [band_card (s := range 17) (by intro k hk; rw [mem_range] at hk; omega),
    band_card (s := {17, 19}) (by simp)]
  simp only [sum_range_succ, sum_range_zero, zero_add,
    sum_insert (show (17 : ℕ) ∉ ({19} : Finset ℕ) by decide), sum_singleton]
  decide +kernel

#print axioms two_masses
end ProximityGap.McaPoleMass
