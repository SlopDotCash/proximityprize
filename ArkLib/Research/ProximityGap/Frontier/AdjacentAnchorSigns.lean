/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AdjacentAnchorList

/-!
# A field-independent certificate for the 16-anchor list

A finite collection of integer labels suffices. The two coordinates of each
label are a phase modulo 256 and a multiset of leaves after the inverse-pair
tree expansion. In particular the input does not assume any equality of
locator values in a prime field or any extension of it.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.AdjacentAnchorList
open Finset Code TwoAnchorListWitness ReservedFiberList SignedReciprocalLists

abbrev Site := Fin 128
abbrev Tag := ℕ × Multiset ℕ

/-- Expand an inverse pair by the product law until an odd index is reached. -/
def expand : ℕ → ℕ → Multiset ℕ
  | 0, j => {j}
  | d + 1, j =>
    if j % 2 = 0 then expand d (j / 2) + expand d (64 - j / 2) else {j}

/-- Six steps suffice even at the exceptional antipode. -/
def leaves (j : Site) : Multiset ℕ := expand 6 (min j.val (128 - j.val))

/-- A chart describes the normalized exponents at a single anchor.
Only the exponent congruence for the inverse change is needed. -/
structure Chart (a : Site) where
  shift : Site → Site
  inverse : ℕ
  odd : Odd inverse
  coord : ∀ t : Site, t.val ≡ a.val + inverse * (shift t).val [MOD 128]

def tag {a : Site} (c : Chart a) (S : Finset Site) : Tag :=
  ((∑ t ∈ S, (c.shift t).val) % 256, ∑ t ∈ S, leaves (c.shift t))

variable {F : Type} [Field F]

/-- Multiplicative evaluation of a multiset, including repeated leaves. -/
def leafProduct (x : F) (m : Multiset ℕ) : F :=
  (m.map (fun j => weight (x ^ 64) (x ^ j))).prod

private theorem leafProduct_add (x : F) (u v : Multiset ℕ) :
    leafProduct x (u + v) = leafProduct x u * leafProduct x v := by
  simp [leafProduct]

private theorem nonzero_of_half {x : F} (hx : x ^ 128 = -1) : x ≠ 0 := by
  intro h
  simp [h] at hx

private theorem turned {x : F} (hx : x ^ 128 = -1) (j : ℕ) (hj : j ≤ 128) :
    x ^ (128 - j) = -(x ^ j)⁻¹ := by
  apply mul_right_cancel₀ (pow_ne_zero j (nonzero_of_half hx))
  rw [← pow_add, Nat.sub_add_cancel hj, hx, neg_mul,
    inv_mul_cancel₀ (pow_ne_zero _ (nonzero_of_half hx))]

private theorem expand_value {x : F} (hx : x ^ 128 = -1) (d j : ℕ) (hj : j ≤ 64) :
    leafProduct x (expand d j) = weight (x ^ 64) (x ^ j) := by
  induction d generalizing j with
  | zero => simp [expand, leafProduct]
  | succ d ih =>
    rw [expand]
    split
    · rename_i he
      have hi : (x ^ 64) ^ 2 = -1 := by rw [← pow_mul]; exact hx
      have hv : x ^ (64 - j / 2) = x ^ 64 / x ^ (j / 2) := by
        apply (eq_div_iff (pow_ne_zero _ (nonzero_of_half hx))).mpr
        rw [← pow_add, Nat.sub_add_cancel (by omega : j / 2 ≤ 64)]
      rw [leafProduct_add, ih _ (by omega), ih _ (by omega), hv,
        double_weight _ _ hi (pow_ne_zero _ (nonzero_of_half hx)), ← pow_mul,
        show j / 2 * 2 = j by omega]
    · simp [leafProduct]

theorem leaves_value {x : F} (hx : x ^ 128 = -1) (j : Site) :
    leafProduct x (leaves j) = weight (x ^ 64) (x ^ j.val) := by
  rw [leaves, expand_value hx 6 _ (by omega)]
  rcases le_total j.val (128 - j.val) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, turned hx _ (by omega), reverse_weight]

private theorem sum_leaves {x : F} (hx : x ^ 128 = -1) (b : Site → Site) (S : Finset Site) :
    leafProduct x (∑ t ∈ S, leaves (b t)) = ∏ t ∈ S, weight (x ^ 64) (x ^ (b t).val) := by
  induction S using Finset.induction_on with
  | empty => simp [leafProduct]
  | @insert j S hj ih =>
    rw [sum_insert hj, prod_insert hj, leafProduct_add, leaves_value hx, ih]

/-- The integer tag determines the product, including its sign. -/
theorem signed_product {x : F} (hx : x ^ 128 = -1) {a : Site} (c : Chart a)
    (S : Finset Site) (hs : S.card = 9) :
    (∏ j ∈ S, (1 - (x ^ (c.shift j).val) ^ 2)) =
      (-(x ^ 64)) ^ 9 * x ^ (tag c S).1 * leafProduct x (tag c S).2 := by
  have hi : (x ^ 64) ^ 2 = -1 := by rw [← pow_mul]; exact hx
  have ht : x ^ 256 = 1 := by
    rw [show 256 = 128 * 2 by decide, pow_mul, hx, neg_one_sq]
  rw [signed_locator S (fun j => x ^ (c.shift j).val) _ hi
    (fun _ _ => pow_ne_zero _ (nonzero_of_half hx)), hs, prod_pow_eq_pow_sum]
  simp only [tag, sum_leaves hx, pow_eq_pow_of_modEq (Nat.mod_modEq _ _) ht]

/-- Evaluate one integer label in the local coordinate system. -/
def readTag (z x : F) (u : Tag) : F :=
  z ^ 9 * ((-(x ^ 64)) ^ 9 * x ^ u.1 * leafProduct x u.2)

theorem at_anchor {x : F} (hx : x ^ 128 = -1) (q : Site ↪ F)
    (hq : ∀ t : Site, q t = (x ^ 2) ^ t.val) (a : Site) (c : Chart a)
    (S : Finset Site) (hs : S.card = 9) :
    (locator q S).eval (q a) = readTag (q a) (x ^ c.inverse) (tag c S) := by
  have hy : (x ^ c.inverse) ^ 128 = -1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hx, c.odd.neg_one_pow]
  have hq128 : (x ^ 2) ^ 128 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hx, neg_one_sq]
  have he (t : Site) : q a - q t = q a * (1 - ((x ^ c.inverse) ^ (c.shift t).val) ^ 2) := by
    rw [mul_sub, mul_one, hq t, hq a, pow_eq_pow_of_modEq (c.coord t) hq128, pow_add]
    congr 2
    rw [← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm 2, Nat.mul_assoc]
  simp only [locator, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  rw [prod_congr rfl (fun t _ => he t), prod_mul_distrib, prod_const, hs,
    signed_product hy c S hs, readTag]

private theorem at_zero {x : F} (hx : x ^ 128 = -1) (q : Site ↪ F)
    (hq : ∀ t : Site, q t = (x ^ 2) ^ t.val) (S : Finset Site) (hs : S.card = 9)
    (phase : (∑ t ∈ S, t.val) ≡ 3 [MOD 128]) :
    (locator q S).eval 0 = -((x ^ 2) ^ 3) := by
  have hq128 : (x ^ 2) ^ 128 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hx, neg_one_sq]
  simp only [locator, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C,
    zero_sub, hq]
  rw [prod_neg, hs, prod_pow_eq_pow_sum, pow_eq_pow_of_modEq phase hq128]
  norm_num

/-- Pure integer data. Multiple labels are allowed to give one field value. -/
structure Census (r : Allocation) where
  reserve : Finset Site
  chart : ∀ i : Site, Chart i
  palette : Site → Finset Tag
  family : Finset (Finset Site)
  hits : Finset Site → Finset Site
  anchors : reserve.card = 16
  empty : ∀ i ∉ reserve, palette i = ∅
  shape : ∀ S ∈ family, S.card = 9 ∧ Disjoint S reserve
  phase : ∀ S ∈ family, (∑ t ∈ S, t.val) ≡ 3 [MOD 128]
  serves : ∀ S ∈ family, (hits S).Nonempty ∧ hits S ⊆ reserve
  tags : ∀ S ∈ family, ∀ i ∈ hits S, tag (chart i) S ∈ palette i
  perAnchor : ∀ i, (palette i).card ≤ r.perFibre
  total : ∑ i ∈ reserve, (palette i).card ≤ r.total
  counts : ∀ j ∈ range 17,
    (∑ i ∈ reserve, (family.filter fun S => (hits S).card = j ∧ i ∈ hits S).card) =
      r.bins[j]?.getD 0

/-- The same census over the integers works for every field and generator. -/
theorem census_to_certificate {r : Allocation} (d : Census r) (g : Fˣ)
    (hg : orderOf g = 8388608 * 128) :
    Nonempty (Certificate r (cyclicLabels (M := 128) (s := 8388608) (by decide) g hg)) := by
  classical
  let x : F := (g : F) ^ 4194304
  have hroot : IsPrimitiveRoot (g : F) (2 * 536870912) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hg)
  have hx : x ^ 128 = -1 := by
    unfold x
    rw [← pow_mul]
    have hsq : ((g : F) ^ (4194304 * 128 : ℕ)) ^ 2 = 1 := by
      rw [← pow_mul]
      exact hroot.pow_eq_one
    refine (sq_eq_one_iff.mp hsq).resolve_left ?_
    intro he
    have h := hroot.pow_inj (show 4194304 * 128 < (2 * 536870912 : ℕ) by decide)
      (show 0 < (2 * 536870912 : ℕ) by decide) (he.trans (pow_zero _).symm)
    exact (by decide : (4194304 * 128 : ℕ) ≠ 0) h
  let q := cyclicLabels (M := 128) (s := 8388608) (by decide) g hg
  have hq (i : Site) : q i = (x ^ 2) ^ i.val := by
    change (g : F) ^ (8388608 * i.val) = (((g : F) ^ 4194304) ^ 2) ^ i.val
    rw [← pow_mul, ← pow_mul, ← Nat.mul_assoc]
  let pal (i : Site) := (d.palette i).image (readTag (q i) (x ^ (d.chart i).inverse))
  have bound (i : Site) : (pal i).card ≤ (d.palette i).card := card_image_le
  refine ⟨{
    reserve := d.reserve
    palette := pal
    family := d.family
    c := -((x ^ 2) ^ 3)
    hits := d.hits
    anchors := d.anchors
    empty := ?_
    shape := d.shape
    constant := fun S h => at_zero hx q hq S (d.shape S h).1 (d.phase S h)
    serves := d.serves
    values := ?_
    perAnchor := fun i => (bound i).trans (d.perAnchor i)
    total := (sum_le_sum (fun i _ => bound i)).trans d.total
    counts := d.counts
  }⟩
  · intro i hi
    simp [pal,d.empty i hi]
  · intro S hS i hi
    exact mem_image.mpr ⟨tag (d.chart i) S, d.tags S hS i hi,
      (at_anchor hx q hq i (d.chart i) S (d.shape S hS).1).symm⟩

/-- Strict overflow from the combinatorial census alone. -/
theorem first_prime_from_census {I : Type} [Fintype I] [DecidableEq F] [Fintype F]
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2 ^ 30)
    (hq : Fintype.card F = ArkLib.ProximityGap.PrizeShapePrimeP30.P)
    (width : ℕ) (hw : 0 < width) (d : Census first) :
    ((Fintype.card F / 2 ^ 128 : ℕ) : ℕ∞) <
      Lambda (interleavedCodeSet (κ := Fin width) (ReedSolomon.code D 67108864 :
        Set (I → F))) ((989855731 : ℝ) / 1073741824) :=
  first_prime_failure D hn hq width hw (census_to_certificate d)

/-- Strict overflow from the combinatorial census alone. -/
theorem second_prime_from_census {I : Type} [Fintype I] [DecidableEq F] [Fintype F]
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2 ^ 30)
    (hq : Fintype.card F = ArkLib.ProximityGap.PrizeShapePrimeP30Second.P)
    (width : ℕ) (hw : 0 < width) (d : Census second) :
    ((Fintype.card F / 2 ^ 128 : ℕ) : ℕ∞) <
      Lambda (interleavedCodeSet (κ := Fin width) (ReedSolomon.code D 67108864 :
        Set (I → F))) ((989855740 : ℝ) / 1073741824) :=
  second_prime_failure D hn hq width hw (census_to_certificate d)

#print axioms second_prime_from_census
#print axioms first_prime_from_census
#print axioms census_to_certificate
#print axioms leaves_value
#print axioms signed_product
#print axioms at_anchor
end ProximityGap.AdjacentAnchorList
