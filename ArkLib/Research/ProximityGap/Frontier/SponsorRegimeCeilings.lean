/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SponsorRegimeCeilingsFamily
import ArkLib.Research.ProximityGap.Frontier.SponsorRegimeTwoAnchor
import ArkLib.Research.ProximityGap.Frontier.SponsorRegimeBracketV2

/-! # Rate-1/2 sponsor ceilings with a partial second anchor (fields with fewer than 2^255 elements)

`AnchoredHalfRateSponsorList` lists, for every field with `|F| < 2^256`, more than
`⌊|F| / 2^128⌋` codewords of `RS[D, 2^29]` (smooth `D`, `|D| = 2^30`) in one closed ball of
radius `524,288,001` errors: one full anchor fiber over `1`, the common roots on the fiber over
`-1`. This file moves the roots to the fiber over `ζ^64` and uses the fiber over `-1` as a
second, partial anchor.

* The family is the flat depth-2 block family of `SponsorRegimeCeilingsFamily`: its members have
  one locator value at `1` per exponent-sum class modulo `512` (`member_weight`).
* At `-1` the locator value of a member is fixed by its exponent-sum class, one sign, and the
  vector of nine d-triples (`locator_neg_one_eq`); the members of cost at most `4` therefore take
  at most `2 * 225037 = 450074` values there (`card_palette`).
* `SponsorRegimeTwoAnchor.locator_list_lower_pq` gives every member the whole fiber over `1` and
  `⌊h / 450074⌋` sites of the fiber over `-1`. At `h = 2^22` this is `9` sites.

Main statements (every finite field with `|F| < 2^255`, every smooth domain of length `2^30`,
every positive interleaving width):

* `sponsor255_list_failure`: the closed ball of radius `524,287,992` errors contains more than
  `⌊|F| / 2^128⌋` codewords;
* `sponsor255_first_failure_le`: the operational list answer at rate `1/2` is at most
  `524,287,992`;
* `sponsor255_mca_fail`: the line-MCA error at `524,287,992` errors exceeds `2^-128`.

The range `|F| < 2^255` contains the BLS12-381 scalar field. For `2^255 <= |F| < 2^256` the
family is too small for the same palette (the count `2^135.24` is below `256 (2^128 + 2^125)`).
-/

namespace ProximityGap.SponsorRegimeCeilings

open Code CoreDefinitions Finset Polynomial ProximityPrize
open scoped BigOperators NNReal ENNReal

set_option maxRecDepth 20000

/-! ## 1. Locator values of the block exponents -/

section Field

variable {F : Type} [Field F]

open SignedReciprocalLists

/-- The fourteen block values, written through `x = ω^c`, `κ = ω^64` and `ι = ω^128`. -/
def blockVals (ι κ x : F) : Fin 14 → F :=
  ![x ^ 4, -(x ^ 4)⁻¹, x ^ 2, -(x ^ 2)⁻¹, ι / x ^ 2, -(ι / x ^ 2)⁻¹, x, -x⁻¹, ι / x, -(ι / x)⁻¹,
    κ / x, -(κ / x)⁻¹, κ * x, -(κ * x)⁻¹]

theorem pow_roleExp {ω : F} (hω : ω ^ 256 = -1) {c : ℕ} (hc : c ≤ 31) (k : Fin 14) :
    ω ^ roleExp c k = blockVals (ω ^ 128) (ω ^ 64) (ω ^ c) k := by
  have hne := AnchoredHalfRateSponsorList.ne_zero_of_pow_eq_neg_one hω
  have hsplit (a b : ℕ) (hab : b ≤ a) : ω ^ (a - b) = ω ^ a / ω ^ b := by
    rw [eq_div_iff (pow_ne_zero _ hne), ← pow_add, Nat.sub_add_cancel hab]
  have h2 : (ω ^ c) ^ 2 = ω ^ (2 * c) := by rw [← pow_mul, Nat.mul_comm]
  have h4 : (ω ^ c) ^ 4 = ω ^ (4 * c) := by rw [← pow_mul, Nat.mul_comm]
  have e4 : ω ^ (128 - 2 * c) = ω ^ 128 / (ω ^ c) ^ 2 := by rw [h2, hsplit _ _ (by omega)]
  have e8 : ω ^ (128 - c) = ω ^ 128 / ω ^ c := hsplit _ _ (by omega)
  have e10 : ω ^ (64 - c) = ω ^ 64 / ω ^ c := hsplit _ _ (by omega)
  have e12 : ω ^ (64 + c) = ω ^ 64 * ω ^ c := pow_add _ _ _
  fin_cases k
  · show ω ^ (4 * c) = (ω ^ c) ^ 4
    rw [h4]
  · show ω ^ (256 - 4 * c) = -((ω ^ c) ^ 4)⁻¹
    rw [h4]
    exact AnchoredHalfRateSponsorList.pow_complement hω (by omega)
  · show ω ^ (2 * c) = (ω ^ c) ^ 2
    rw [h2]
  · show ω ^ (256 - 2 * c) = -((ω ^ c) ^ 2)⁻¹
    rw [h2]
    exact AnchoredHalfRateSponsorList.pow_complement hω (by omega)
  · exact e4
  · show ω ^ (128 + 2 * c) = -(ω ^ 128 / (ω ^ c) ^ 2)⁻¹
    rw [← e4]
    exact AnchoredHalfRateSponsorList.pow_complement hω (by omega)
  · rfl
  · show ω ^ (256 - c) = -(ω ^ c)⁻¹
    exact AnchoredHalfRateSponsorList.pow_complement hω (by omega)
  · exact e8
  · show ω ^ (128 + c) = -(ω ^ 128 / ω ^ c)⁻¹
    rw [← e8]
    exact AnchoredHalfRateSponsorList.pow_complement hω (by omega)
  · exact e10
  · show ω ^ (192 + c) = -(ω ^ 64 / ω ^ c)⁻¹
    rw [← e10]
    exact AnchoredHalfRateSponsorList.pow_complement hω (by omega)
  · exact e12
  · show ω ^ (192 - c) = -(ω ^ 64 * ω ^ c)⁻¹
    rw [← e12]
    exact AnchoredHalfRateSponsorList.pow_complement hω (by omega)

/-- The four leaf weights of a block. -/
def leaf (ι κ x : F) : Fin 4 → F :=
  ![weight ι x, weight ι (ι / x), weight ι (κ / x), weight ι (κ * x)]

/-- Leaf exponents of the weight of each role at the anchor `1`. -/
def aExp : Fin 14 → Fin 4 → ℕ :=
  ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 1, 1],
    ![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 0],
    ![0, 0, 0, 1], ![0, 0, 0, 1]]

/-- Own-leaf exponents of the weight of each role at the anchor `-1`. -/
def bExp : Fin 14 → Fin 4 → ℕ :=
  ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 0, 1, 1], ![1, 1, 0, 0], ![1, 1, 0, 0],
    ![0, 1, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 1],
    ![0, 0, 1, 0], ![0, 0, 1, 0]]

/-- The roles of the pair `P` see the sibling block's root at the anchor `-1`. -/
def pExp : Fin 14 → ℕ := ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem weight_neg (ι z : F) : weight ι (-z) = -weight ι z := by
  simp only [weight, inv_neg]
  ring

section Units

variable {ι κ : F} (hι : ι ^ 2 = -1) (hκ : κ ^ 2 = ι)
include hι

theorem iota_ne_zero : ι ≠ 0 := by
  rintro rfl
  norm_num at hι

theorem iota_inv : ι⁻¹ = -ι := by
  apply inv_eq_of_mul_eq_one_right
  linear_combination -hι

include hκ in
theorem kappa_ne_zero : κ ≠ 0 := by
  rintro rfl
  exact iota_ne_zero hι (by rw [← hκ]; ring)

include hκ in
theorem kappa_inv : κ⁻¹ = -(ι * κ) := by
  apply inv_eq_of_mul_eq_one_right
  linear_combination (-ι) * hκ - hι

end Units

/-- The weights of the block values at the anchor `1`, as leaf monomials. -/
theorem weight_blockVals (ι κ x : F) (hι : ι ^ 2 = -1) (hκ : κ ^ 2 = ι) (hx : x ≠ 0)
    (k : Fin 14) : weight ι (blockVals ι κ x k) = ∏ j, leaf ι κ x j ^ aExp k j := by
  have hκ0 := kappa_ne_zero hι hκ
  have d2 : weight ι (x ^ 2) = weight ι x * weight ι (ι / x) := (double_weight ι x hι hx).symm
  have q1 : ι / (κ / x) = κ * x := by
    rw [← hκ]; field_simp
  have q2 : (κ / x) ^ 2 = ι / x ^ 2 := by rw [div_pow, hκ]
  have dC : weight ι (ι / x ^ 2) = weight ι (κ / x) * weight ι (κ * x) := by
    rw [← q2, ← double_weight ι (κ / x) hι (div_ne_zero hκ0 hx), q1]
  have d4 : weight ι (x ^ 4) = weight ι (x ^ 2) * weight ι (ι / x ^ 2) := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, ← double_weight ι (x ^ 2) hι (pow_ne_zero 2 hx)]
  fin_cases k
  · show weight ι (x ^ 4) = _
    rw [d4, d2, dC]; simp [leaf, aExp, Fin.prod_univ_four]; ring
  · show weight ι (-(x ^ 4)⁻¹) = _
    rw [reverse_weight, d4, d2, dC]; simp [leaf, aExp, Fin.prod_univ_four]; ring
  · show weight ι (x ^ 2) = _
    rw [d2]; simp [leaf, aExp, Fin.prod_univ_four]
  · show weight ι (-(x ^ 2)⁻¹) = _
    rw [reverse_weight, d2]; simp [leaf, aExp, Fin.prod_univ_four]
  · show weight ι (ι / x ^ 2) = _
    rw [dC]; simp [leaf, aExp, Fin.prod_univ_four]
  · show weight ι (-(ι / x ^ 2)⁻¹) = _
    rw [reverse_weight, dC]; simp [leaf, aExp, Fin.prod_univ_four]
  · show weight ι x = _
    simp [leaf, aExp, Fin.prod_univ_four]
  · show weight ι (-x⁻¹) = _
    rw [reverse_weight]; simp [leaf, aExp, Fin.prod_univ_four]
  · show weight ι (ι / x) = _
    simp [leaf, aExp, Fin.prod_univ_four]
  · show weight ι (-(ι / x)⁻¹) = _
    rw [reverse_weight]; simp [leaf, aExp, Fin.prod_univ_four]
  · show weight ι (κ / x) = _
    simp [leaf, aExp, Fin.prod_univ_four]
  · show weight ι (-(κ / x)⁻¹) = _
    rw [reverse_weight]; simp [leaf, aExp, Fin.prod_univ_four]
  · show weight ι (κ * x) = _
    simp [leaf, aExp, Fin.prod_univ_four]
  · show weight ι (-(κ * x)⁻¹) = _
    rw [reverse_weight]; simp [leaf, aExp, Fin.prod_univ_four]

/-- The weights of the shifted block values (the anchor `-1`), with `ν^2 = κ`. -/
theorem weight_shift (ι κ ν x : F) (hι : ι ^ 2 = -1) (hκ : κ ^ 2 = ι) (hν : ν ^ 2 = κ)
    (hx : x ≠ 0) (k : Fin 14) :
    weight ι (ι * blockVals ι κ x k) =
      (-1) ^ (k.val % 2) * (∏ j, leaf ι κ x j ^ bExp k j) * (∏ j, leaf ι κ (ν / x) j) ^ pExp k := by
  have hκ0 := kappa_ne_zero hι hκ
  have hν0 : ν ≠ 0 := by
    rintro rfl
    exact hκ0 (by rw [← hν]; ring)
  have hιi := iota_inv hι
  have hκi := kappa_inv hι hκ
  have h4 : ν ^ 4 = ι := by rw [show ν ^ 4 = (ν ^ 2) ^ 2 by ring, hν, hκ]
  have d2 : weight ι (x ^ 2) = weight ι x * weight ι (ι / x) := (double_weight ι x hι hx).symm
  have q1 : ι / (κ / x) = κ * x := by
    rw [← hκ]; field_simp
  have q2 : (κ / x) ^ 2 = ι / x ^ 2 := by rw [div_pow, hκ]
  have dC : weight ι (ι / x ^ 2) = weight ι (κ / x) * weight ι (κ * x) := by
    rw [← q2, ← double_weight ι (κ / x) hι (div_ne_zero hκ0 hx), q1]
  have root : weight ι ((ν / x) ^ 4) = ∏ j, leaf ι κ (ν / x) j := by
    have := weight_blockVals ι κ (ν / x) hι hκ (div_ne_zero hν0 hx) 0
    rw [show blockVals ι κ (ν / x) 0 = (ν / x) ^ 4 from rfl] at this
    rw [this]
    simp only [aExp, Fin.prod_univ_four]
    simp
  fin_cases k
  · show weight ι (ι * x ^ 4) = _
    rw [show ι * x ^ 4 = -((ν / x) ^ 4)⁻¹ by
      rw [div_pow, h4, inv_div, div_eq_mul_inv, hιi]; ring, reverse_weight, root]
    simp [bExp, pExp, Fin.prod_univ_four]
  · show weight ι (ι * -(x ^ 4)⁻¹) = _
    rw [show ι * -(x ^ 4)⁻¹ = -((ν / x) ^ 4) by rw [div_pow, h4]; ring, weight_neg, root]
    simp [bExp, pExp, Fin.prod_univ_four]
  · show weight ι (ι * x ^ 2) = _
    rw [show ι * x ^ 2 = -(ι / x ^ 2)⁻¹ by rw [inv_div, div_eq_mul_inv, hιi]; ring,
      reverse_weight, dC]
    simp [bExp, pExp, leaf, Fin.prod_univ_four]
  · show weight ι (ι * -(x ^ 2)⁻¹) = _
    rw [show ι * -(x ^ 2)⁻¹ = -(ι / x ^ 2) by ring, weight_neg, dC]
    simp [bExp, pExp, leaf, Fin.prod_univ_four]
  · show weight ι (ι * (ι / x ^ 2)) = _
    rw [show ι * (ι / x ^ 2) = -(x ^ 2)⁻¹ by linear_combination (x ^ 2)⁻¹ * hι,
      reverse_weight, d2]
    simp [bExp, pExp, leaf, Fin.prod_univ_four]
  · show weight ι (ι * -(ι / x ^ 2)⁻¹) = _
    rw [show ι * -(ι / x ^ 2)⁻¹ = -(x ^ 2) by
      rw [inv_div, div_eq_mul_inv, hιi]; linear_combination (x ^ 2) * hι, weight_neg, d2]
    simp [bExp, pExp, leaf, Fin.prod_univ_four]
  · show weight ι (ι * x) = _
    rw [show ι * x = -(ι / x)⁻¹ by rw [inv_div, div_eq_mul_inv, hιi]; ring, reverse_weight]
    simp [bExp, pExp, leaf, Fin.prod_univ_four]
  · show weight ι (ι * -x⁻¹) = _
    rw [show ι * -x⁻¹ = -(ι / x) by ring, weight_neg]
    simp [bExp, pExp, leaf, Fin.prod_univ_four]
  · show weight ι (ι * (ι / x)) = _
    rw [show ι * (ι / x) = -x⁻¹ by linear_combination x⁻¹ * hι, reverse_weight]
    simp [bExp, pExp, leaf, Fin.prod_univ_four]
  · show weight ι (ι * -(ι / x)⁻¹) = _
    rw [show ι * -(ι / x)⁻¹ = -x by
      rw [inv_div, div_eq_mul_inv, hιi]; linear_combination x * hι, weight_neg]
    simp [bExp, pExp, leaf, Fin.prod_univ_four]
  · show weight ι (ι * (κ / x)) = _
    rw [show ι * (κ / x) = -(κ * x)⁻¹ by rw [mul_inv, hκi]; ring, reverse_weight]
    simp [bExp, pExp, leaf, Fin.prod_univ_four]
  · show weight ι (ι * -(κ / x)⁻¹) = _
    rw [show ι * -(κ / x)⁻¹ = -(κ * x) by
      rw [inv_div, div_eq_mul_inv, hκi]; linear_combination (κ * x) * hι, weight_neg]
    simp [bExp, pExp, leaf, Fin.prod_univ_four]
  · show weight ι (ι * (κ * x)) = _
    rw [show ι * (κ * x) = -(κ / x)⁻¹ by rw [inv_div, div_eq_mul_inv, hκi]; ring, reverse_weight]
    simp [bExp, pExp, leaf, Fin.prod_univ_four]
  · show weight ι (ι * -(κ * x)⁻¹) = _
    rw [show ι * -(κ * x)⁻¹ = -(κ / x) by
      rw [mul_inv, hκi]; linear_combination (κ * x⁻¹) * hι, weight_neg]
    simp [bExp, pExp, leaf, Fin.prod_univ_four]

theorem aSum_three : ∀ s : Fin 272, ∀ j : Fin 4, ∑ k ∈ allowed s, aExp k j = 3 := by
  decide +kernel

/-- Every state of a block has the same weight product at the anchor `1`. -/
theorem block_weight (ι κ x : F) (hι : ι ^ 2 = -1) (hκ : κ ^ 2 = ι) (hx : x ≠ 0) (s : Fin 272) :
    ∏ k ∈ allowed s, weight ι (blockVals ι κ x k) = ∏ j, leaf ι κ x j ^ 3 := by
  rw [prod_congr rfl (fun k _ => weight_blockVals ι κ x hι hκ hx k), prod_comm]
  apply prod_congr rfl
  intro j _
  rw [prod_pow_eq_pow_sum, aSum_three s j]

/-- The weight product of a state at the anchor `-1`. -/
theorem block_shift (ι κ ν x : F) (hι : ι ^ 2 = -1) (hκ : κ ^ 2 = ι) (hν : ν ^ 2 = κ)
    (hx : x ≠ 0) (s : Fin 272) :
    ∏ k ∈ allowed s, weight ι (ι * blockVals ι κ x k) =
      (-1) ^ (∑ k ∈ allowed s, k.val % 2) *
        (∏ j, leaf ι κ x j ^ (∑ k ∈ allowed s, bExp k j)) *
        (∏ j, leaf ι κ (ν / x) j) ^ (∑ k ∈ allowed s, pExp k) := by
  rw [prod_congr rfl (fun k _ => weight_shift ι κ ν x hι hκ hν hx k), prod_mul_distrib,
    prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, prod_comm]
  congr 2
  apply prod_congr rfl
  intro j _
  rw [prod_pow_eq_pow_sum]

/-- `-1 - z^2 = -z * weight ι (ι z)`. -/
theorem neg_one_factor (ι z : F) (hι : ι ^ 2 = -1) (hz : z ≠ 0) :
    -1 - z ^ 2 = (-z) * weight ι (ι * z) := by
  have hι0 := iota_ne_zero hι
  have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  have hii : ι * ι⁻¹ = 1 := mul_inv_cancel₀ hι0
  unfold weight
  rw [mul_inv]
  linear_combination (z * z⁻¹) * hii + hzz - z ^ 2 * hι

end Field

/-! ## 2. Member products -/

theorem member_prod {M : Type} [CommMonoid M] (f : Fin 9 × Fin 2 → Fin 272) (G : ℕ → M) :
    ∏ i ∈ member f, G i.val =
      (∏ b, ∏ k ∈ allowed (f b), G (roleExp (blockParam b) k)) * G 192 := by
  simp only [member, roles, prod_map, prod_disjSum, prod_sigma, prod_singleton]
  rfl

theorem pSum_eq : ∀ s : Fin 272, ∑ k ∈ allowed s, pExp k = typeP (typeOf s) := by
  decide +kernel

/-- Own-leaf exponent sums at the anchor `-1`, through the type of the state. -/
def bType (j : Fin 4) (t : Fin 17) : ℕ :=
  if j.val < 2 then typeC2 t + (3 - typeP t - typeC1 t) else typeC1 t + (3 - typeP t - typeC2 t)

theorem bSum_eq : ∀ s : Fin 272, ∀ j : Fin 4, ∑ k ∈ allowed s, bExp k j = bType j (typeOf s) := by
  decide +kernel

/-- Leaf exponents at the anchor `-1`, as a function of the d-triple. -/
def eExp (j : Fin 4) (side : Fin 2) (v : Fin 5 × Fin 5 × Fin 5) : ℕ :=
  if side = 0 then (if j.val < 2 then 7 - v.1.val - v.2.2.val else 3 + v.1.val - v.2.2.val)
  else (if j.val < 2 then 3 + v.2.2.val - v.2.1.val else v.2.1.val + v.2.2.val - 1)

theorem eSide : ∀ t1 t2 : Fin 17, ∀ j : Fin 4,
    bType j t1 + typeP t2 = eExp j 0 (tripOf t1 t2) ∧
    bType j t2 + typeP t1 = eExp j 1 (tripOf t1 t2) := by decide +kernel

/-- The d-triple vector of an assignment. -/
def dvec (f : Fin 9 × Fin 2 → Fin 272) (i : Fin 9) : Fin 5 × Fin 5 × Fin 5 :=
  tripOf (typeOf (f (i, 0))) (typeOf (f (i, 1)))

/-- The sign class of an assignment. -/
def sgn (f : Fin 9 × Fin 2 → Fin 272) : ℕ := ∑ b, ∑ k ∈ allowed (f b), k.val % 2

/-- The sibling block. -/
def sibEquiv : Fin 9 × Fin 2 ≃ Fin 9 × Fin 2 := Equiv.prodCongr (Equiv.refl _) (Equiv.swap 0 1)

theorem exps_eq (f : Fin 9 × Fin 2 → Fin 272) (b : Fin 9 × Fin 2) (j : Fin 4) :
    (∑ k ∈ allowed (f b), bExp k j) + (∑ k ∈ allowed (f (sibEquiv b)), pExp k) =
      eExp j b.2 (dvec f b.1) := by
  rcases b with ⟨i, s⟩
  rw [bSum_eq, pSum_eq]
  fin_cases s
  · exact (eSide _ _ j).1
  · exact (eSide _ _ j).2

section Field2

variable {F : Type} [Field F]

open SignedReciprocalLists

/-- The common weight product at the anchor `1`. -/
noncomputable def memberWeight (ω : F) : F :=
  (∏ b : Fin 9 × Fin 2, ∏ j, leaf (ω ^ 128) (ω ^ 64) (ω ^ blockParam b) j ^ 3) *
    weight (ω ^ 128) (ω ^ 192)

theorem roots_of {ω : F} (hω : ω ^ 256 = -1) :
    (ω ^ 128) ^ 2 = -1 ∧ (ω ^ 64) ^ 2 = ω ^ 128 ∧ (ω ^ 32) ^ 2 = ω ^ 64 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [← pow_mul]
  · exact hω

theorem member_weight {ω : F} (hω : ω ^ 256 = -1) (f : Fin 9 × Fin 2 → Fin 272) :
    ∏ i ∈ member f, weight (ω ^ 128) (ω ^ i.val) = memberWeight ω := by
  have hne := AnchoredHalfRateSponsorList.ne_zero_of_pow_eq_neg_one hω
  obtain ⟨hι, hκ, -⟩ := roots_of hω
  rw [member_prod f (fun n => weight (ω ^ 128) (ω ^ n)), memberWeight]
  congr 1
  apply prod_congr rfl
  intro b _
  rw [prod_congr rfl (fun k _ => by rw [pow_roleExp hω (blockParam_range b).2 k])]
  exact block_weight _ _ _ hι hκ (pow_ne_zero _ hne) (f b)

/-- Exact signed locator value at `1` of a member. -/
theorem locator_one {ω : F} (hω : ω ^ 256 = -1) (f : Fin 9 × Fin 2 → Fin 272) :
    ∏ i ∈ member f, (1 - (ω ^ i.val) ^ 2) =
      (-(ω ^ 128)) ^ (member f).card * ω ^ (∑ i ∈ member f, i.val) * memberWeight ω := by
  have hne := AnchoredHalfRateSponsorList.ne_zero_of_pow_eq_neg_one hω
  obtain ⟨hι, -, -⟩ := roots_of hω
  rw [signed_locator (member f) (fun i => ω ^ i.val) (ω ^ 128) hι
    (fun i _ => pow_ne_zero _ hne), prod_pow_eq_pow_sum, member_weight hω]

/-- The candidate locator values at `-1`: label `ρ`, sign `σ`, d-triple vector `v`. -/
noncomputable def negVal (ω : F) (ρ σ : ℕ) (v : Fin 9 → Fin 5 × Fin 5 × Fin 5) : F :=
  (-1) ^ 129 * ω ^ ρ * (-1) ^ σ *
    (∏ b : Fin 9 × Fin 2, ∏ j, leaf (ω ^ 128) (ω ^ 64) (ω ^ blockParam b) j ^ eExp j b.2 (v b.1)) *
    weight (ω ^ 128) (ω ^ 128 * ω ^ 192)

theorem sib_root {ω : F} (hω : ω ^ 256 = -1) (b : Fin 9 × Fin 2) :
    ω ^ 32 / ω ^ blockParam b = ω ^ blockParam (sibEquiv b) := by
  have hne := AnchoredHalfRateSponsorList.ne_zero_of_pow_eq_neg_one hω
  rcases b with ⟨i, s⟩
  have hs := blockParam_sib i
  rw [div_eq_iff (pow_ne_zero _ hne), ← pow_add]
  fin_cases s
  · show ω ^ 32 = ω ^ (blockParam (i, 1) + blockParam (i, 0))
    rw [hs]
  · show ω ^ 32 = ω ^ (blockParam (i, 0) + blockParam (i, 1))
    rw [Nat.add_comm, hs]

theorem member_shift {ω : F} (hω : ω ^ 256 = -1) (f : Fin 9 × Fin 2 → Fin 272) :
    ∏ i ∈ member f, weight (ω ^ 128) (ω ^ 128 * ω ^ i.val) =
      (-1) ^ sgn f *
        (∏ b : Fin 9 × Fin 2, ∏ j, leaf (ω ^ 128) (ω ^ 64) (ω ^ blockParam b) j ^
          eExp j b.2 (dvec f b.1)) * weight (ω ^ 128) (ω ^ 128 * ω ^ 192) := by
  have hne := AnchoredHalfRateSponsorList.ne_zero_of_pow_eq_neg_one hω
  obtain ⟨hι, hκ, hν⟩ := roots_of hω
  set L : Fin 9 × Fin 2 → Fin 4 → F := fun b j => leaf (ω ^ 128) (ω ^ 64) (ω ^ blockParam b) j
  rw [member_prod f (fun n => weight (ω ^ 128) (ω ^ 128 * ω ^ n))]
  congr 1
  have hblock (b : Fin 9 × Fin 2) :
      ∏ k ∈ allowed (f b), weight (ω ^ 128) (ω ^ 128 * ω ^ roleExp (blockParam b) k) =
        (-1) ^ (∑ k ∈ allowed (f b), k.val % 2) * (∏ j, L b j ^ (∑ k ∈ allowed (f b), bExp k j)) *
          (∏ j, L (sibEquiv b) j) ^ (∑ k ∈ allowed (f b), pExp k) := by
    rw [prod_congr rfl (fun k _ => by rw [pow_roleExp hω (blockParam_range b).2 k]),
      block_shift _ _ (ω ^ 32) _ hι hκ hν (pow_ne_zero _ hne) (f b), sib_root hω b]
  rw [prod_congr rfl (fun b _ => hblock b), prod_mul_distrib, prod_mul_distrib,
    prod_pow_eq_pow_sum]
  have hre : ∏ b, (∏ j, L (sibEquiv b) j) ^ (∑ k ∈ allowed (f b), pExp k) =
      ∏ b, (∏ j, L b j) ^ (∑ k ∈ allowed (f (sibEquiv b)), pExp k) := by
    rw [← Equiv.prod_comp sibEquiv (fun b => (∏ j, L b j) ^
      (∑ k ∈ allowed (f (sibEquiv b)), pExp k))]
    apply prod_congr rfl
    intro b _
    congr 2
    rcases b with ⟨i, s⟩
    fin_cases s <;> rfl
  rw [hre, mul_assoc, ← prod_mul_distrib]
  unfold sgn
  congr 1
  apply prod_congr rfl
  intro b _
  rw [← prod_pow, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [← pow_add, exps_eq f b j]

/-- Exact locator value at `-1` of a member. -/
theorem locator_neg_one {ω : F} (hω : ω ^ 256 = -1) (f : Fin 9 × Fin 2 → Fin 272)
    (hcard : (member f).card = 129) :
    ∏ i ∈ member f, (-1 - (ω ^ i.val) ^ 2) =
      negVal ω (∑ i ∈ member f, i.val) (sgn f) (dvec f) := by
  have hne := AnchoredHalfRateSponsorList.ne_zero_of_pow_eq_neg_one hω
  obtain ⟨hι, -, -⟩ := roots_of hω
  rw [prod_congr rfl (fun i _ => neg_one_factor (ω ^ 128) (ω ^ i.val) hι (pow_ne_zero _ hne)),
    prod_mul_distrib, prod_neg, hcard, prod_pow_eq_pow_sum, member_shift hω, negVal]
  ring

end Field2

/-! ## 3. The palette at `-1` -/

section Field3

variable {F : Type} [Field F]

/-- Locator values at `-1` allowed for the label class `ρ`. -/
noncomputable def palette [DecidableEq F] (ω : F) (ρ : ℕ) : Finset F :=
  ((univ : Finset (Fin 2)) ×ˢ Dball).image fun x => negVal ω ρ x.1.val x.2

theorem card_palette [DecidableEq F] (ω : F) (ρ : ℕ) : (palette ω ρ).card ≤ 450074 := by
  unfold palette
  refine card_image_le.trans ?_
  rw [card_product, card_univ, Fintype.card_fin, card_Dball]

theorem neg_pow_mod {ω : F} (hω : ω ^ 256 = -1) (n : ℕ) : ω ^ n = ω ^ (n % 512) := by
  have h512 : ω ^ 512 = 1 := by rw [show 512 = 256 * 2 by rfl, pow_mul, hω]; norm_num
  conv_lhs => rw [← Nat.mod_add_div n 512, pow_add, pow_mul, h512, one_pow, mul_one]

theorem negVal_mem [DecidableEq F] {ω : F} (hω : ω ^ 256 = -1) (f : Fin 9 × Fin 2 → Fin 272)
    (hcost : famCost f ≤ 4) (ρ : ℕ) (hρ : (∑ i ∈ member f, i.val) % 512 = ρ) :
    negVal ω (∑ i ∈ member f, i.val) (sgn f) (dvec f) ∈ palette ω ρ := by
  unfold palette
  refine mem_image.mpr ⟨(⟨sgn f % 2, Nat.mod_lt _ (by decide)⟩, dvec f), ?_, ?_⟩
  · refine mem_product.mpr ⟨mem_univ _, mem_Dball.mpr ?_⟩
    rw [famCost_eq] at hcost
    exact hcost
  · simp only [negVal]
    rw [neg_pow_mod hω (∑ i ∈ member f, i.val), hρ, neg_one_pow_eq_pow_mod_two (n := sgn f)]

end Field3

/-! ## 4. The lifted list on cyclic and smooth domains -/

section Lift

variable {F : Type} [Field F]

/-- On the cyclic domain of order `512 m`, grouped into 256 fibers of size `2m`: whenever
`256 B` is below the family size, the interleaved code of dimension `128 (2m)` has more than `B`
codewords in a closed ball of radius `125 (2m) + 1 - ⌊2m / 450074⌋` errors. -/
theorem cyclic_failure [DecidableEq F] {m B width : ℕ} (hm : 0 < m) (hw : 0 < width)
    (g : Fˣ) (hg : orderOf g = (2 * m) * 256)
    (hB : 256 * B < 51421584063013983279802427472414605574144) :
    (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code (ReservedFiberList.cyclicDomain g hg) (128 * (2 * m)) :
        Set (Fin 256 × Fin (2 * m) → F)))
      (((125 * (2 * m) + 1 - (2 * m) / 450074 : ℕ) : ℝ) / ((2 * m) * 256 : ℕ)) := by
  classical
  obtain ⟨hω, hω512⟩ := AnchoredHalfRateSponsorList.half_turn (F := F) g hm hg
  set ω : F := (g : F) ^ m with hωdef
  obtain ⟨ρ, hρ⟩ := quotient_class B hB
  set family := members.filter fun S => (∑ i ∈ S, i.val) % 512 = ρ with hfam
  have hs : 0 < 2 * m := by omega
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, hs⟩⟩
  let a := ReservedFiberList.cyclicLabels hs g hg
  have label (i : Fin 256) : a i = (ω ^ i.val) ^ 2 := by
    change (g : F) ^ ((2 * m) * i.val) = (((g : F) ^ m) ^ i.val) ^ 2
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have evalLoc (S : Finset (Fin 256)) (x : F) :
      (TwoAnchorListWitness.locator a S).eval x = ∏ i ∈ S, (x - (ω ^ i.val) ^ 2) := by
    simp only [TwoAnchorListWitness.locator, eval_prod, eval_sub, eval_X, eval_C, label]
  have hpow (S : Finset (Fin 256)) (hS : S ∈ family) : ω ^ (∑ i ∈ S, i.val) = ω ^ ρ := by
    have hr := (mem_filter.mp hS).2
    rw [← Nat.mod_add_div (∑ i ∈ S, i.val) 512, pow_add, pow_mul, hω512, one_pow, mul_one, hr]
  have hmem (S : Finset (Fin 256)) (hS : S ∈ family) :
      ∃ f, S = member f ∧ S.card = 129 ∧ famCost f ≤ 4 := by
    obtain ⟨f, hSf, hsize, hcost⟩ := mem_members (mem_filter.mp hS).1
    exact ⟨f, hSf, by rw [hSf, card_member, hsize], hcost⟩
  let p : Fin 256 := 0
  let q : Fin 256 := 128
  let r : Fin 256 := 64
  have hshape (S : Finset (Fin 256)) (hS : S ∈ family) :
      S.card = 128 + 1 ∧ p ∉ S ∧ q ∉ S ∧ r ∉ S := by
    obtain ⟨f, rfl, hcard, -⟩ := hmem S hS
    refine ⟨hcard, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact (mem_member_val h).1 rfl
    · exact (mem_member_val h).2.2 rfl
    · exact (mem_member_val h).2.1 rfl
  have hconst (S : Finset (Fin 256)) (hS : S ∈ family) :
      (TwoAnchorListWitness.locator a S).eval 0 = (-1) ^ 129 * (ω ^ ρ) ^ 2 := by
    obtain ⟨f, -, hcard, -⟩ := hmem S hS
    rw [evalLoc, AnchoredHalfRateSponsorList.locator_zero, hcard, hpow S hS]
  have hap : a p = 1 := by rw [label]; simp [p]
  have haq : a q = -1 := by
    rw [label]
    show (ω ^ 128) ^ 2 = -1
    rw [← pow_mul]
    exact hω
  have hpv (S : Finset (Fin 256)) (hS : S ∈ family) :
      (TwoAnchorListWitness.locator a S).eval (a p) =
        (-(ω ^ 128)) ^ 129 * ω ^ ρ * memberWeight ω := by
    obtain ⟨f, hSe, hcard, -⟩ := hmem S hS
    have hS' := hS
    rw [hSe] at hS' hcard
    rw [hap, evalLoc, hSe, locator_one hω, hcard, hpow _ hS']
  have hqv (S : Finset (Fin 256)) (hS : S ∈ family) :
      (TwoAnchorListWitness.locator a S).eval (a q) ∈ palette ω ρ := by
    obtain ⟨f, hSe, hcard, hcost⟩ := hmem S hS
    have hS' := hS
    rw [hSe] at hS' hcard
    have hr : (∑ i ∈ member f, i.val) % 512 = ρ := (mem_filter.mp hS').2
    rw [haq, evalLoc, hSe, locator_neg_one hω f hcard]
    exact negVal_mem hω f hcost ρ hr
  have hcap : (palette ω ρ).card * ((2 * m) / 450074) ≤ Fintype.card (Fin (2 * m)) := by
    rw [Fintype.card_fin]
    calc (palette ω ρ).card * ((2 * m) / 450074) ≤ 450074 * ((2 * m) / 450074) :=
          Nat.mul_le_mul_right _ (card_palette ω ρ)
      _ ≤ 2 * m := Nat.mul_div_le _ _
  have hlow := SponsorRegimeTwoAnchor.locator_list_lower_pq
    (ReservedFiberList.cyclicDomain g hg) a
    (fun i => Units.ne_zero (g ^ ((2 * m) * i.val))) (ReservedFiberList.cyclicDomain_pow hs g hg)
    p q r (by decide) (by decide) (by decide)
    ((-(ω ^ 128)) ^ 129 * ω ^ ρ * memberWeight ω) (palette ω ρ) family
    ((-1) ^ 129 * (ω ^ ρ) ^ 2) 128 ((2 * m) / 450074) (by decide) hshape hconst hpv hqv hcap
  simp only [Fintype.card_prod, Fintype.card_fin] at hlow
  have hg9 : (2 * m) / 450074 ≤ 2 * m := Nat.div_le_self _ _
  have hnum : 256 * (2 * m) - ((128 + 1) * (2 * m) + (2 * m - 1) + 2 * m + (2 * m) / 450074) =
      125 * (2 * m) + 1 - (2 * m) / 450074 := by omega
  rw [hnum, show 256 * (2 * m) = (2 * m) * 256 from Nat.mul_comm _ _] at hlow
  have hpop : (B : ℕ∞) < family.card := by exact_mod_cast hρ
  let rep (x : F) : Fin width → F := fun _ => x
  have hrep : Function.Injective rep := fun x y he => congrFun he ⟨0, hw⟩
  exact lt_of_lt_of_le (hpop.trans_le hlow) (Lambda_le_of_injective_comp (e := rep) hrep
    (C := (ReedSolomon.code (ReservedFiberList.cyclicDomain g hg) (128 * (2 * m)) :
      Set (Fin 256 × Fin (2 * m) → F)))
    (D := interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code (ReservedFiberList.cyclicDomain g hg) (128 * (2 * m)) :
        Set (Fin 256 × Fin (2 * m) → F)))
    (fun _ h _ => h) _)

/-- Every smooth domain of length `512 m` over a finite field. -/
theorem smooth_failure [Finite F] [DecidableEq F] {I : Type} [Fintype I]
    (D : I ↪ F) [ReedSolomon.Smooth D] {m B width : ℕ} (hm : 0 < m) (hw : 0 < width)
    (hn : Fintype.card I = (2 * m) * 256)
    (hB : 256 * B < 51421584063013983279802427472414605574144) :
    (B : ℕ∞) < Lambda (ListInterpolationBoundary.words D (128 * (2 * m)) width)
      (((125 * (2 * m) + 1 - (2 * m) / 450074 : ℕ) : ℝ) / Fintype.card I) := by
  classical
  obtain ⟨sites, hsite⟩ := SmoothDomainMcaEquivalence.coset_equiv D
  let H := ReedSolomon.Smooth.H D
  let _ : Fintype H := Fintype.ofEquiv I sites
  have hc : Nat.card H = (2 * m) * 256 := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_congr sites, hn]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  have ho : orderOf g = (2 * m) * 256 := hg.trans hc
  have hu : orderOf g.val = (2 * m) * 256 :=
    (orderOf_injective H.subtype Subtype.val_injective g).trans ho
  let A := Fin 256 × Fin (2 * m)
  let idx : A ≃ Fin ((2 * m) * 256) := (Equiv.prodComm _ _).trans finProdFinEquiv
  let point (j : A) : H := g ^ (idx j).val
  let powers : A ≃ H := Equiv.ofBijective point ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun j t he => idx.injective (Fin.ext ((IsPrimitiveRoot.iff_orderOf.mpr ho).pow_inj
      (idx j).isLt (idx t).isLt he)),
     by rw [← Nat.card_eq_fintype_card (α := H), hc, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin]; ring⟩)
  let e := sites.trans powers.symm
  have scale (j : I) :
      D j = (ReedSolomon.Smooth.a D : F) * ReservedFiberList.cyclicDomain g.val hu (e j) := by
    rw [hsite]
    apply congrArg (_ * ·)
    have h : sites j = point (e j) := (powers.apply_symm_apply (sites j)).symm
    exact congrArg (fun x : H => ((x : Fˣ) : F)) h
  rw [hn]
  exact (cyclic_failure hm hw g.val hu hB).trans_le
    (SmoothSignedListProfile.list_le_of_scale e (ReedSolomon.Smooth.a D) scale
      (128 * (2 * m)) width _)

end Lift

/-! ## 5. The sponsor regime with `|F| < 2^255` -/

section Sponsor

variable {F I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I]

/-- The class size certified here: `2^127 + 2^124`. -/
def bigList : ℕ := 2 ^ 127 + 2 ^ 124

theorem big_room : 256 * bigList < 51421584063013983279802427472414605574144 := by
  unfold bigList; norm_num

omit [Field F] [DecidableEq F] in
theorem budget_le (field : Fintype.card F < 2 ^ 255) : Fintype.card F / 2 ^ 128 ≤ bigList := by
  unfold bigList; omega

/-- **Rate `1/2`, class size.** On every smooth domain of length `2^30` over a finite field, at
every positive width, the closed ball of radius `524,287,992` errors contains more than
`2^127 + 2^124` codewords of `RS[D, 2^29]`. -/
theorem sponsor255_big_list (D : I ↪ F) [ReedSolomon.Smooth D]
    (hn : Fintype.card I = 2 ^ 30) (width : ℕ) (hw : 0 < width) :
    (bigList : ℕ∞) <
      Lambda (ListInterpolationBoundary.words D (2 ^ 29) width) ((524287992 : ℝ) / 2 ^ 30) := by
  have h := smooth_failure D (m := 2097152) (B := bigList) (width := width) (by norm_num) hw
    (by rw [hn]; norm_num) big_room
  rw [hn] at h
  norm_num at h ⊢
  exact h

/-- **Sponsor regime below `2^255`, rate `1/2`.** Every smooth domain of length `2^30` over a
field with `|F| < 2^255`, every positive width: the closed ball of radius `524,287,992` errors
contains more than `⌊|F| / 2^128⌋` codewords of `RS[D, 2^29]`. -/
theorem sponsor255_list_failure (D : I ↪ F) [ReedSolomon.Smooth D]
    (hn : Fintype.card I = 2 ^ 30) (field : Fintype.card F < 2 ^ 255) (width : ℕ)
    (hw : 0 < width) :
    ((Fintype.card F / 2 ^ 128 : ℕ) : ℕ∞) <
      Lambda (ListInterpolationBoundary.words D (2 ^ 29) width) ((524287992 : ℝ) / 2 ^ 30) :=
  lt_of_le_of_lt (by exact_mod_cast budget_le field) (sponsor255_big_list D hn width hw)

/-- The same statement in the prize contract form. -/
theorem sponsor255_prize_failure (D : I ↪ F) [ReedSolomon.Smooth D]
    (hn : Fintype.card I = 2 ^ 30) (field : Fintype.card F < 2 ^ 255) (width : ℕ)
    [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) * Fintype.card F <
      (Lambda (ListInterpolationBoundary.words D (prizeDimension (ι := I) 0) width)
        (gridPt (ι := I) 524287992 : ℝ) : ℝ≥0∞) := by
  have bad := sponsor255_list_failure D hn field width (NeZero.pos width)
  rw [← RankExecutable.prizeBudget] at bad
  have hdim : prizeDimension (ι := I) 0 = 2 ^ 29 := by
    simp only [prizeDimension, prizeDenominator, hn]
    norm_num
  have hgrid : (gridPt (ι := I) 524287992 : ℝ) = (524287992 : ℝ) / 2 ^ 30 := by
    simp only [gridPt, NNReal.coe_div, NNReal.coe_natCast, hn]
    norm_num
  rw [hdim, hgrid]
  apply lt_of_not_ge
  intro safe
  exact bad.not_ge ((ListSupportRank.lambda_le_floor_iff (K := F) _ _ _).mp safe)

/-- The operational list answer at rate `1/2` is at most `524,287,992` for every field with
`|F| < 2^255` and every positive width. -/
theorem sponsor255_first_failure_le (D : I ↪ F) [ReedSolomon.Smooth D] [DecidableEq I]
    (hn : Fintype.card I = 2 ^ 30) (field : Fintype.card F < 2 ^ 255) (width : ℕ)
    [NeZero width] :
    ∃ e : Fin (Fintype.card I + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := I) 0) width = some e ∧ e.val ≤ 524287992 := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [hn]; positivity)
  have fail := sponsor255_prize_failure D hn field width
  have room : 524287992 ≤ Fintype.card I := by rw [hn]; norm_num
  have cert := RankReview.listAnswer_correct D (prizeThreshold : ℝ≥0)
    (prizeDimension (ι := I) 0) width (Nat.div_le_self _ _)
    (gridPt (ι := I) 524287992) (gridPt_le_one room)
  cases ans : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := I) 0) width with
  | none => rw [ans] at cert; exact (fail.not_ge (cert.mpr trivial)).elim
  | some e =>
    refine ⟨e, rfl, ?_⟩
    rw [ans] at cert
    have cutoff := le_of_not_gt fun h => fail.not_ge (cert.mpr h)
    change (e.val : ℝ≥0) / Fintype.card I ≤ ((524287992 : ℕ) : ℝ≥0) / Fintype.card I at cutoff
    exact_mod_cast (div_le_div_iff_of_pos_right (show (0 : ℝ≥0) < Fintype.card I by
      exact_mod_cast Fintype.card_pos)).mp cutoff

/-- Scalar list (width one) of more than `2^127 + 2^124` codewords at agreement `549,453,832`. -/
theorem sponsor255_scalar_list (D : I ↪ F) [ReedSolomon.Smooth D]
    (hn : Fintype.card I = 2 ^ 30) :
    (bigList : ℕ∞) < Lambda (ReedSolomon.code D (2 ^ 29) : Set (I → F))
      (((Fintype.card I - 549453832 : ℕ) : ℝ) / (Fintype.card I : ℝ)) := by
  have h := smooth_failure D (m := 2097152) (B := bigList) (width := 1) (by norm_num)
    one_pos (by rw [hn]; norm_num) big_room
  have hk : 128 * (2 * 2097152) = 2 ^ 29 := by norm_num
  have ht : 125 * (2 * 2097152) + 1 - (2 * 2097152) / 450074 = Fintype.card I - 549453832 := by
    rw [hn]; norm_num
  rw [hk, ht] at h
  refine h.trans_le (Lambda_le_of_injective_comp (ι := I) (A := Fin 1 → F) (B := F)
    (C := ListInterpolationBoundary.words D (2 ^ 29) 1)
    (D := (ReedSolomon.code D (2 ^ 29) : Set (I → F)))
    (e := fun x => x 0) ?_ ?_ _)
  · intro x y hxy
    funext i
    rw [Subsingleton.elim i 0]
    exact hxy
  · intro c hc
    exact hc 0

/-- The counting step of `SameDomainListMca.from_list` for every `q < 2^255`. -/
theorem count_room {q G : ℕ} (hq : q < 2 ^ 255)
    (h : (bigList + 1) * (q + 1) ≤ G * (q + 1 + bigList * (2 ^ 29 - 1))) :
    q / 2 ^ 128 < G := by
  by_contra! hG
  have hB1 : q / 2 ^ 128 * 2 ^ 128 ≤ q := Nat.div_mul_le_self q _
  have hB2 : q / 2 ^ 128 < 2 ^ 127 := by omega
  generalize q / 2 ^ 128 = B at hB1 hB2 hG
  have h1 := h.trans (Nat.mul_le_mul_right (q + 1 + bigList * (2 ^ 29 - 1)) hG)
  have hB3 : B * (q + 1) ≤ (2 ^ 127 - 1) * (q + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hB2)
  unfold bigList at h1
  norm_num at h1 hB1 hB3
  nlinarith

/-- **Rate-`1/2` line-MCA failure at `524,287,992` errors** on every smooth domain of length
`2^30` over a field with `|F| < 2^255`. -/
theorem sponsor255_mca_fail [DecidableEq I] [Nonempty I] (D : I ↪ F) [ReedSolomon.Smooth D]
    (hn : Fintype.card I = 2 ^ 30) (field : Fintype.card F < 2 ^ 255) :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      (ReedSolomon.code D (2 ^ 29) : Set (I → F)) (gridPt (ι := I) 524287992) := by
  classical
  have hδ : (1 - gridPt (ι := I) 524287992) * (Fintype.card I : ℝ≥0) ≤
      ((549453832 : ℕ) : ℝ≥0) := by
    have hle : gridPt (ι := I) 524287992 ≤ 1 := gridPt_le_one (by rw [hn]; norm_num)
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_sub hle, NNReal.coe_one]
    simp only [gridPt, NNReal.coe_div, NNReal.coe_natCast, hn]
    norm_num
  obtain ⟨u, v, hcount⟩ := SameDomainListMca.from_list D (gridPt (ι := I) 524287992)
    (k := 2 ^ 29) (t := 549453832) (L := bigList) (by norm_num) (by norm_num)
    (by rw [hn]; norm_num) hδ (sponsor255_scalar_list D hn)
  let C := (ReedSolomon.code D (2 ^ 29) : Set (I → F))
  let G := univ.filter (mcaEvent (F := F) C (gridPt (ι := I) 524287992) u v)
  have hrate := MCAWitnessSpread.epsMCA_ge_card_div_of_mcaEvent_set C
    (gridPt (ι := I) 524287992) (![u, v] : WordStack F (Fin 2) I) G
    (fun γ hγ => (mem_filter.mp hγ).2)
  rw [SponsorRegimeBracket.threshold_eq]
  apply lt_of_not_ge
  intro hle
  have hsmall := (BoundarySecurityBudget.count_ratio_le_iff Fintype.card_pos
    (by positivity)).1 (hrate.trans hle)
  exact (count_room field hcount).not_ge hsmall

end Sponsor

/-! ## 6. Prize fields `ZMod p` with `p < 2^255` -/

section Prize

variable {p : ℕ} [Fact p.Prime]

/-- List answer at rate `1/2` for every prime `p < 2^255` and every smooth `D` of length `2^30`. -/
theorem zmod255_list_ceiling (hp : p < 2 ^ 255) (D : Fin (2 ^ 30) ↪ ZMod p)
    [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) 0)
        width = some e ∧ e.val ≤ 524287992 :=
  sponsor255_first_failure_le D (Fintype.card_fin _) (by rwa [ZMod.card]) width

/-- Line-MCA failure at rate `1/2`, every positive width, every prime `p < 2^255`. -/
theorem zmod255_mca_fail (hp : p < 2 ^ 255) (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D]
    (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := ZMod p)
      ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) 0) :
        Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width))
      (gridPt (ι := Fin (2 ^ 30)) 524287992) := by
  rw [epsMCA_interleaved_eq, SponsorRegimeBracketV2.prizeDimension_zero]
  exact sponsor255_mca_fail D (Fintype.card_fin _) (by rwa [ZMod.card])

/-- The MCA answer at rate `1/2` is at most `524,287,992` for every prime `p < 2^255`. -/
theorem zmod255_mca_ceiling [SampleableType (ZMod p)] (hp : p < 2 ^ 255)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) 0) =
        some e ∧ e.val ≤ 524287992 := by
  have hfail := zmod255_mca_fail hp D 1
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError] at hfail
  exact SponsorRegimeBracket.mca_le_of_fail D (by rw [Fintype.card_fin]; norm_num) hfail

/-- The BLS12-381 scalar field is in the range. -/
theorem bls_lt : BlsScalarSubgroup.P < 2 ^ 255 := by
  unfold BlsScalarSubgroup.P; norm_num

/-- **Sponsor-regime improvement on `P_BLS ≤ p < 2^255`.** For every prime in this range and
every smooth domain of length `2^30`, both rate-`1/2` answers are at most `524,287,992`, below the
`524,288,001` of `SponsorRegimeBracketV2.bls_bracket_v2`. -/
theorem bls255_half_ceilings [SampleableType (ZMod p)] (hhi : p < 2 ^ 255)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) 0)
        width = some e ∧ e.val ≤ 524287992) ∧
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) 0) =
        some e ∧ e.val ≤ 524287992) :=
  ⟨zmod255_list_ceiling hhi D width, zmod255_mca_ceiling hhi D⟩

/-- **Rate-`1/2` bracket on `P_BLS ≤ p < 2^255`.** Both answers exist; the list answer lies in
`[343,717,678; 524,287,992]` and the line-MCA answer in `[332,922,881; 524,287,992]` (floors from
`SponsorRegimeBracketV2.bls_bracket_v2`, ceilings from this file). -/
theorem bls255_half_bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 255)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) 0)
        width = some e ∧ SponsorRegimeBracketV2.blsListFloor 0 ≤ e.val ∧ e.val ≤ 524287992) ∧
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) 0) =
        some e ∧ SponsorRegimeBracket.blsMcaFloor 0 ≤ e.val ∧ e.val ≤ 524287992) := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  have hhi' : p < 2 ^ 256 := hhi.trans (by norm_num)
  obtain ⟨⟨e, he, hfl, -⟩, ⟨e', he', hfl', -⟩⟩ :=
    SponsorRegimeBracketV2.bls_bracket_v2 hlo hhi' D 0 width
  obtain ⟨f, hf, hle⟩ := zmod255_list_ceiling hhi D width
  obtain ⟨f', hf', hle'⟩ := zmod255_mca_ceiling hhi D
  have h1 : e = f := Option.some_injective _ (he.symm.trans hf)
  have h2 : e' = f' := Option.some_injective _ (he'.symm.trans hf')
  exact ⟨⟨e, he, hfl, h1 ▸ hle⟩, ⟨e', he', hfl', h2 ▸ hle'⟩⟩

/-- Non-vacuity on the explicit order-`2^30` domain of the BLS12-381 scalar field. -/
theorem domain30_half_bracket (width : ℕ) [NeZero width] :
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer SponsorRegimeBracket.domain30 (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 0) width = some e ∧
      SponsorRegimeBracketV2.blsListFloor 0 ≤ e.val ∧ e.val ≤ 524287992) ∧
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer SponsorRegimeBracket.domain30 (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 0) = some e ∧
      SponsorRegimeBracket.blsMcaFloor 0 ≤ e.val ∧ e.val ≤ 524287992) :=
  bls255_half_bracket le_rfl bls_lt SponsorRegimeBracket.domain30 width

/-- The improvement over the version-2 bracket: `9` errors at rate `1/2`. -/
theorem improvement : SponsorRegimeBracketV2.listCeiling 0 = 524287992 + 9 ∧
    SponsorRegimeBracketV2.mcaCeiling 0 = 524287992 + 9 := by decide

end Prize

end ProximityGap.SponsorRegimeCeilings

#print axioms ProximityGap.SponsorRegimeCeilings.member_weight
#print axioms ProximityGap.SponsorRegimeCeilings.locator_neg_one
#print axioms ProximityGap.SponsorRegimeCeilings.card_palette
#print axioms ProximityGap.SponsorRegimeCeilings.cyclic_failure
#print axioms ProximityGap.SponsorRegimeCeilings.smooth_failure
#print axioms ProximityGap.SponsorRegimeCeilings.sponsor255_list_failure
#print axioms ProximityGap.SponsorRegimeCeilings.sponsor255_prize_failure
#print axioms ProximityGap.SponsorRegimeCeilings.sponsor255_first_failure_le
#print axioms ProximityGap.SponsorRegimeCeilings.sponsor255_mca_fail
#print axioms ProximityGap.SponsorRegimeCeilings.zmod255_mca_ceiling
#print axioms ProximityGap.SponsorRegimeCeilings.bls255_half_ceilings
#print axioms ProximityGap.SponsorRegimeCeilings.bls255_half_bracket
#print axioms ProximityGap.SponsorRegimeCeilings.domain30_half_bracket
