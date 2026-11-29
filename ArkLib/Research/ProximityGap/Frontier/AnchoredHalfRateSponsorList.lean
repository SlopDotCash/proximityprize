/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CarbonListConstHalfBase256

/-! # One-anchor rate-1/2 list failure in the sponsor regime, by triple blocks

Index the order-256 quotient by exponents `j`, with labels `ζ^j`. The 254 exponents other
than `0` and `128` form the root pair `{64, 192}` and 42 blocks
`{2c, 256-2c, c, 256-c, 128-c, 128+c}`, one for each `c < 64` of 2-adic valuation `0`, `2`
or `4`. A block takes one of ten states: one exponent from each of its three inverse pairs
(eight orientations), both child pairs, or the parent pair. The root takes one exponent.

With `ω^256 = -1` and `ι = ω^128`, the doubling identity for the signed weights
`ι (x⁻¹ - x)` makes the product of the weights over a member independent of all
choices. Hence the locator value at `1` of a member of size 129 depends only on its
exponent sum modulo `512`, and its product only on the sum modulo `256`.

The members of size 129 are counted exactly as one base-`2^150` digit of
`(1 + 8B + B^2)^42`: there are `217,086,736,916,601,413,743,052,182,360,046,649,429,240`
of them, more than `512 (2^128 - 1)`. Pigeonholing the exponent sum modulo `512` leaves
more than `B` members with a common product and a common anchor value for every
`B < 2^128`. Lifting through `TwoAnchorListWitness.locator_list_lower`, with the whole
anchor fiber over `1` and the common vanisher on the fiber over `-1`, gives a closed ball
of radius `125 h + 1` containing more than `B` codewords of `RS[256 h, 128 h]`.

At `n = 2^30` (`h = 2^22`) this is `524,288,001` errors for every field with
`|F| < 2^256`, at every interleaving width. The same bound was proved earlier by
`CarbonListConstHalfBase256.rate_half_finite_failure` with a different certificate (the
squared locator and a windowed tree census); this file gives an independent proof with a
direct signed identity and an exact count, and records the agreement in
`agrees_with_base256`.
-/

namespace ProximityGap.AnchoredHalfRateSponsorList

open Code Finset Polynomial ProximityPrize
open scoped BigOperators NNReal ENNReal

/-! ## 1. Exponent roles on the order-256 quotient -/

/-- The 42 block parameters: the odd `c < 64`, then the `c < 64` with `c ≡ 4 (mod 8)`,
then `16` and `48`. -/
def blockParam (t : Fin 42) : ℕ :=
  if t.val < 32 then 2 * t.val + 1
  else if t.val < 40 then 8 * (t.val - 32) + 4
  else 32 * (t.val - 40) + 16

theorem blockParam_range : ∀ t : Fin 42, 1 ≤ blockParam t ∧ blockParam t ≤ 63 := by decide

/-- The six exponents of block `c`: the parent pair `2c, 256 - 2c` and the child pairs
`c, 256 - c` and `128 - c, 128 + c`. -/
def roleExp (c : ℕ) (k : Fin 6) : ℕ :=
  ![2 * c, 256 - 2 * c, c, 256 - c, 128 - c, 128 + c] k

/-- Exponent roles: six in each block and the two orientations of the root pair. -/
abbrev Role := (Σ _ : Fin 42, Fin 6) ⊕ Fin 2

/-- The exponent of a role. -/
def roleNat : Role → ℕ
  | .inl x => roleExp (blockParam x.1) x.2
  | .inr r => 64 + 128 * r.val

/-- Block index of a block parameter. -/
def blockIndex (c : ℕ) : ℕ :=
  if c % 2 = 1 then (c - 1) / 2 else if c % 8 = 4 then 32 + (c - 4) / 8 else 40 + (c - 16) / 32

/-- Recover a role from its exponent. -/
def decodeNat (j : ℕ) : Role :=
  if (if j < 128 then j else 256 - j) = 64 then .inr (if 128 < j then 1 else 0)
  else if (if j < 128 then j else 256 - j) % 4 = 2 ∨ (if j < 128 then j else 256 - j) % 16 = 8 ∨
      (if j < 128 then j else 256 - j) % 64 = 32 then
    .inl ⟨⟨blockIndex ((if j < 128 then j else 256 - j) / 2) % 42, Nat.mod_lt _ (by decide)⟩,
      if 128 < j then 1 else 0⟩
  else if (if j < 128 then j else 256 - j) < 64 then
    .inl ⟨⟨blockIndex (if j < 128 then j else 256 - j) % 42, Nat.mod_lt _ (by decide)⟩,
      if 128 < j then 3 else 2⟩
  else
    .inl ⟨⟨blockIndex (128 - (if j < 128 then j else 256 - j)) % 42, Nat.mod_lt _ (by decide)⟩,
      if 128 < j then 5 else 4⟩

theorem decode_block : ∀ t : Fin 42, ∀ k : Fin 6,
    decodeNat (roleExp (blockParam t) k) = .inl ⟨t, k⟩ := by decide

theorem decode_root : ∀ r : Fin 2, decodeNat (64 + 128 * r.val) = .inr r := by decide

theorem decode_roleNat (ρ : Role) : decodeNat (roleNat ρ) = ρ := by
  rcases ρ with ⟨t, k⟩ | r
  · exact decode_block t k
  · exact decode_root r

theorem roleNat_injective : Function.Injective roleNat :=
  Function.LeftInverse.injective decode_roleNat

theorem block_bounds : ∀ t : Fin 42, ∀ k : Fin 6,
    0 < roleExp (blockParam t) k ∧ roleExp (blockParam t) k < 256 ∧
      roleExp (blockParam t) k ≠ 128 := by decide

theorem roleNat_bounds (ρ : Role) : 0 < roleNat ρ ∧ roleNat ρ < 256 ∧ roleNat ρ ≠ 128 := by
  rcases ρ with ⟨t, k⟩ | r
  · exact block_bounds t k
  · have hr := r.isLt
    simp only [roleNat]
    omega

/-- The exponent embedding into the quotient indices. -/
def enc : Role ↪ Fin 256 :=
  ⟨fun ρ => ⟨roleNat ρ, (roleNat_bounds ρ).2.1⟩,
    fun _ _ h => roleNat_injective (congrArg Fin.val h)⟩

/-! ## 2. The triple-block family and its exact size -/

/-- Roles selected by the ten states of a block: one exponent of each inverse pair
(states `0` to `7`), both child pairs (state `8`), or the parent pair (state `9`). -/
def allowed : Fin 10 → Finset (Fin 6) :=
  ![{0, 2, 4}, {1, 2, 4}, {0, 3, 4}, {1, 3, 4}, {0, 2, 5}, {1, 2, 5}, {0, 3, 5}, {1, 3, 5},
    {2, 3, 4, 5}, {0, 1}]

/-- Size of a state minus two. -/
def wt (x : Fin 10) : ℕ := if x.val < 8 then 1 else if x.val = 8 then 2 else 0

theorem card_allowed : ∀ x : Fin 10, (allowed x).card = wt x + 2 := by decide

theorem allowed_injective : Function.Injective allowed := by decide

/-- Selected roles of the member with root orientation `b` and block states `f`. -/
def roles (b : Fin 2) (f : Fin 42 → Fin 10) : Finset Role :=
  (univ.sigma fun t => allowed (f t)).disjSum {b}

/-- A member of the triple-block family, as a set of quotient indices. -/
def member (b : Fin 2) (f : Fin 42 → Fin 10) : Finset (Fin 256) := (roles b f).map enc

/-- Total weight of a block-state assignment. It is kept irreducible so that elaboration
never tries to evaluate it on the `10^42` assignments. -/
@[irreducible] def totalWt {K : ℕ} (f : Fin K → Fin 10) : ℕ := ∑ t, wt (f t)

theorem totalWt_eq {K : ℕ} (f : Fin K → Fin 10) : totalWt f = ∑ t, wt (f t) := by
  unfold totalWt
  rfl

theorem card_member (b : Fin 2) (f : Fin 42 → Fin 10) :
    (member b f).card = 85 + totalWt f := by
  rw [totalWt_eq]
  simp only [member, roles, card_map, card_disjSum, card_sigma, card_allowed, card_singleton,
    sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  omega

theorem mem_member_val {b : Fin 2} {f : Fin 42 → Fin 10} {i : Fin 256} (h : i ∈ member b f) :
    0 < i.val ∧ i.val ≠ 128 := by
  obtain ⟨ρ, -, rfl⟩ := mem_map.mp h
  exact ⟨(roleNat_bounds ρ).1, (roleNat_bounds ρ).2.2⟩

theorem member_injective :
    Function.Injective fun x : Fin 2 × (Fin 42 → Fin 10) => member x.1 x.2 := by
  rintro ⟨b, f⟩ ⟨b', f'⟩ h
  have hr : roles b f = roles b' f' := map_injective enc h
  have hb : b = b' := by
    have := congrArg (fun R => (Sum.inr b : Role) ∈ R) hr
    simpa [roles] using this
  have hf : f = f' := by
    funext t
    apply allowed_injective
    ext k
    have := congrArg (fun R => (Sum.inl ⟨t, k⟩ : Role) ∈ R) hr
    simpa [roles] using this
  rw [hb, hf]

/-- Number of block-state assignments of total weight `d`. -/
@[irreducible] def stateCount (K d : ℕ) : ℕ :=
  (univ.filter fun f : Fin K → Fin 10 => totalWt f = d).card

theorem block_polynomial (B : ℕ) : ∑ x : Fin 10, B ^ wt x = 1 + 8 * B + B ^ 2 := by
  simp [Fin.sum_univ_succ, wt]
  ring

/-- The assignment counts are the base-`B` digits of the `K`-th power of the block
polynomial `1 + 8X + X^2`. -/
theorem stateCount_digit (K d B : ℕ) (hB : 10 ^ K < B) :
    stateCount K d = (1 + 8 * B + B ^ 2) ^ K / B ^ d % B := by
  classical
  have hcard : (univ : Finset (Fin K → Fin 10)).card < B := by simpa using hB
  have hdig := QuotientSignatureCensus.digit_count (univ : Finset (Fin K → Fin 10))
    (fun f => totalWt f) B d hcard
  have hsum : (∑ f : Fin K → Fin 10, B ^ totalWt f) = (1 + 8 * B + B ^ 2) ^ K := by
    rw [← block_polynomial, Finset.sum_pow', Fintype.piFinset_univ]
    apply sum_congr rfl
    intro f _
    rw [prod_pow_eq_pow_sum, totalWt_eq]
  unfold stateCount
  rw [← hdig, hsum]

theorem stateCount_value : stateCount 42 44 = 108543368458300706871526091180023324714620 := by
  rw [stateCount_digit 42 44 (2 ^ 150) (by decide)]
  decide

/-- Block-state assignments of total weight `d`. It is irreducible, like `members`, and all
unfolding happens in lemmas that are generic in `K` and `d`, so that elaboration never
evaluates `Finset.univ` on the `10^42` concrete assignments. -/
@[irreducible] noncomputable def weightSet (K d : ℕ) : Finset (Fin K → Fin 10) :=
  univ.filter fun f => totalWt f = d

theorem mem_weightSet {K d : ℕ} {f : Fin K → Fin 10} : f ∈ weightSet K d ↔ totalWt f = d := by
  unfold weightSet
  simp

theorem card_weightSet (K d : ℕ) : (weightSet K d).card = stateCount K d := by
  unfold weightSet stateCount
  rfl

/-- The members with 129 roots. -/
@[irreducible] noncomputable def members : Finset (Finset (Fin 256)) :=
  ((univ : Finset (Fin 2)) ×ˢ weightSet 42 44).image fun x => member x.1 x.2

theorem card_members : members.card = 217086736916601413743052182360046649429240 := by
  unfold members
  rw [card_image_of_injective _ member_injective, card_product, card_univ, Fintype.card_fin,
    card_weightSet, stateCount_value]

theorem mem_members {S : Finset (Fin 256)} (h : S ∈ members) :
    ∃ b f, S = member b f ∧ S.card = 129 := by
  simp only [members, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
    Prod.exists] at h
  obtain ⟨b, f, hf, hS⟩ := h
  exact ⟨b, f, hS.symm, by rw [← hS, card_member, mem_weightSet.mp hf]⟩

/-! ## 3. The signed locator of a member -/

section Field

variable {F : Type} [Field F]

open SignedReciprocalLists

theorem ne_zero_of_pow_eq_neg_one {ω : F} (hω : ω ^ 256 = -1) : ω ≠ 0 := by
  rintro rfl
  norm_num at hω

/-- Complementary exponents: `ω^a = -(ω^b)⁻¹` when `a + b = 256` and `ω^256 = -1`. -/
theorem pow_complement {ω : F} (hω : ω ^ 256 = -1) {a b : ℕ} (hab : a + b = 256) :
    ω ^ a = -(ω ^ b)⁻¹ := by
  have hne : ω ^ b ≠ 0 := pow_ne_zero _ (ne_zero_of_pow_eq_neg_one hω)
  have h : ω ^ a * ω ^ b = -1 := by rw [← pow_add, hab, hω]
  field_simp
  linear_combination h

/-- The six exponents of a block, written through one square root `x = ω^c`. -/
def blockVals (ι x : F) : Fin 6 → F := ![x ^ 2, -(x ^ 2)⁻¹, x, -x⁻¹, ι / x, -(ι / x)⁻¹]

theorem block_weight_vals (ι x : F) (hι : ι ^ 2 = -1) (hx : x ≠ 0) (k : Fin 6) :
    weight ι (blockVals ι x k) =
      ![weight ι x * weight ι (ι / x), weight ι x * weight ι (ι / x), weight ι x, weight ι x,
        weight ι (ι / x), weight ι (ι / x)] k := by
  have hd := double_weight ι x hι hx
  fin_cases k
  · exact hd.symm
  · exact (reverse_weight ι (x ^ 2)).trans hd.symm
  · rfl
  · exact reverse_weight ι x
  · rfl
  · exact reverse_weight ι (ι / x)

/-- Every state of a block has the same signed weight product. -/
theorem block_weight (ι x : F) (hι : ι ^ 2 = -1) (hx : x ≠ 0) (s : Fin 10) :
    ∏ k ∈ allowed s, weight ι (blockVals ι x k) = weight ι (x ^ 2) ^ 2 := by
  rw [prod_congr rfl (fun k _ => block_weight_vals ι x hι hx k), ← double_weight ι x hι hx]
  fin_cases s <;> simp [allowed] <;> ring

theorem pow_roleExp {ω : F} (hω : ω ^ 256 = -1) {c : ℕ} (hc : c ≤ 63) (k : Fin 6) :
    ω ^ roleExp c k = blockVals (ω ^ 128) (ω ^ c) k := by
  have hne := ne_zero_of_pow_eq_neg_one hω
  have h4 : ω ^ (128 - c) = ω ^ 128 / ω ^ c := by
    rw [eq_div_iff (pow_ne_zero _ hne), ← pow_add, Nat.sub_add_cancel (by omega)]
  fin_cases k
  · show ω ^ (2 * c) = (ω ^ c) ^ 2
    rw [← pow_mul, Nat.mul_comm]
  · show ω ^ (256 - 2 * c) = -((ω ^ c) ^ 2)⁻¹
    rw [← pow_mul]
    exact pow_complement hω (by omega)
  · rfl
  · show ω ^ (256 - c) = -(ω ^ c)⁻¹
    exact pow_complement hω (by omega)
  · exact h4
  · show ω ^ (128 + c) = -(ω ^ 128 / ω ^ c)⁻¹
    rw [← h4]
    exact pow_complement hω (by omega)

/-- The common signed weight product of the family. -/
noncomputable def memberWeight (ω : F) : F :=
  (∏ t : Fin 42, weight (ω ^ 128) (ω ^ (2 * blockParam t)) ^ 2) * weight (ω ^ 128) (ω ^ 64)

/-- The signed weight product does not depend on the member. -/
theorem member_weight {ω : F} (hω : ω ^ 256 = -1) (b : Fin 2) (f : Fin 42 → Fin 10) :
    ∏ i ∈ member b f, weight (ω ^ 128) (ω ^ i.val) = memberWeight ω := by
  have hne := ne_zero_of_pow_eq_neg_one hω
  have hι : (ω ^ 128) ^ 2 = -1 := by rw [← pow_mul]; exact hω
  rw [member, prod_map, roles, prod_disjSum, prod_sigma, prod_singleton, memberWeight]
  congr 1
  · apply prod_congr rfl
    intro t _
    have hc := blockParam_range t
    rw [show 2 * blockParam t = blockParam t * 2 from Nat.mul_comm _ _, pow_mul,
      ← block_weight (ω ^ 128) (ω ^ blockParam t) hι (pow_ne_zero _ hne) (f t)]
    apply prod_congr rfl
    intro k _
    rw [← pow_roleExp hω hc.2 k]
    rfl
  · fin_cases b
    · rfl
    · show weight (ω ^ 128) (ω ^ 192) = weight (ω ^ 128) (ω ^ 64)
      rw [pow_complement hω (show 192 + 64 = 256 by rfl), reverse_weight]

/-- Exact signed locator value at `1` of a member. -/
theorem locator_one {ω : F} (hω : ω ^ 256 = -1) (b : Fin 2) (f : Fin 42 → Fin 10) :
    ∏ i ∈ member b f, (1 - (ω ^ i.val) ^ 2) =
      (-(ω ^ 128)) ^ (member b f).card * ω ^ (∑ i ∈ member b f, i.val) * memberWeight ω := by
  have hne := ne_zero_of_pow_eq_neg_one hω
  have hι : (ω ^ 128) ^ 2 = -1 := by rw [← pow_mul]; exact hω
  rw [signed_locator (member b f) (fun i => ω ^ i.val) (ω ^ 128) hι
    (fun i _ => pow_ne_zero _ hne), prod_pow_eq_pow_sum, member_weight hω]

/-- Locator constant term of any root set. -/
theorem locator_zero (ω : F) (S : Finset (Fin 256)) :
    ∏ i ∈ S, (0 - (ω ^ i.val) ^ 2) = (-1) ^ S.card * (ω ^ (∑ i ∈ S, i.val)) ^ 2 := by
  simp only [zero_sub, prod_neg, prod_pow, prod_pow_eq_pow_sum]

end Field

/-! ## 4. Pigeonhole on the exponent sum modulo 512 -/

theorem quotient_family (B : ℕ) (hB : B < 2 ^ 128) :
    ∃ ρ : ℕ, B < (members.filter fun S => (∑ i ∈ S, i.val) % 512 = ρ).card := by
  have hB' : B < 340282366920938463463374607431768211456 := by simpa using hB
  obtain ⟨ρ, -, hρ⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := members) (t := range 512) (f := fun S => (∑ i ∈ S, i.val) % 512) (n := B)
    (fun S _ => mem_range.mpr (Nat.mod_lt _ (by decide)))
    (by rw [card_range, card_members]; omega)
  exact ⟨ρ, hρ⟩

/-! ## 5. The lifted list on cyclic and smooth domains -/

section Lift

variable {F : Type} [Field F]

/-- If `g` has order `512 m`, then `g^m` has order `512` and its half turn is `-1`. -/
theorem half_turn (g : Fˣ) {m : ℕ} (hm : 0 < m) (hg : orderOf g = (2 * m) * 256) :
    ((g : F) ^ m) ^ 256 = -1 ∧ ((g : F) ^ m) ^ 512 = 1 := by
  have hfull : ((g : F) ^ m) ^ 512 = 1 := by
    have h1 : g ^ (m * 512) = 1 := by
      rw [show m * 512 = (2 * m) * 256 by ring, ← hg]
      exact pow_orderOf_eq_one g
    rw [← pow_mul]
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val h1
  refine ⟨?_, hfull⟩
  have hsq : (((g : F) ^ m) ^ 256) ^ 2 = 1 := by rw [← pow_mul]; exact hfull
  have hne : ((g : F) ^ m) ^ 256 ≠ 1 := by
    intro h1
    have hu : g ^ (m * 256) = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, pow_mul, Units.val_one]
      exact h1)
    have hdvd := orderOf_dvd_of_pow_eq_one hu
    rw [hg] at hdvd
    have := Nat.le_of_dvd (by positivity) hdvd
    omega
  exact (sq_eq_one_iff.mp hsq).resolve_left hne

/-- On the cyclic domain of order `512 m`, grouped into 256 fibers of size `2m`, every budget
`B < 2^128` is exceeded at `125 (2m) + 1` errors, at every positive interleaving width. -/
theorem cyclic_failure {m B width : ℕ} (hm : 0 < m) (hw : 0 < width)
    (g : Fˣ) (hg : orderOf g = (2 * m) * 256) (hB : B < 2 ^ 128) :
    (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code (ReservedFiberList.cyclicDomain g hg) (128 * (2 * m)) :
        Set (Fin 256 × Fin (2 * m) → F)))
      (((125 * (2 * m) + 1 : ℕ) : ℝ) / ((2 * m) * 256 : ℕ)) := by
  classical
  obtain ⟨hω, hω512⟩ := half_turn (F := F) g hm hg
  set ω : F := (g : F) ^ m with hωdef
  obtain ⟨ρ, hρ⟩ := quotient_family B hB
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
  have hmem (S : Finset (Fin 256)) (hS : S ∈ family) : ∃ b f, S = member b f ∧ S.card = 129 :=
    mem_members (mem_filter.mp hS).1
  let p : Fin 256 := 0
  let q : Fin 256 := 128
  have hpq : p ≠ q := by decide
  have hshape (S : Finset (Fin 256)) (hS : S ∈ family) : S.card = 128 + 1 ∧ p ∉ S ∧ q ∉ S := by
    obtain ⟨b, f, rfl, hcard⟩ := hmem S hS
    refine ⟨hcard, fun h => ?_, fun h => ?_⟩
    · exact absurd (mem_member_val h).1 (by decide)
    · exact (mem_member_val h).2 rfl
  have hconst (S : Finset (Fin 256)) (hS : S ∈ family) :
      (TwoAnchorListWitness.locator a S).eval 0 = (-1) ^ 129 * (ω ^ ρ) ^ 2 := by
    obtain ⟨b, f, -, hcard⟩ := hmem S hS
    rw [evalLoc, locator_zero, hcard, hpow S hS]
  have hap : a p = 1 := by rw [label]; simp [p]
  have hanchor (S : Finset (Fin 256)) (hS : S ∈ family) :
      (TwoAnchorListWitness.locator a S).eval (a p) ∈
          ({(-(ω ^ 128)) ^ 129 * ω ^ ρ * memberWeight ω} : Finset F) ∨
        (TwoAnchorListWitness.locator a S).eval (a q) ∈ (∅ : Finset F) := by
    left
    obtain ⟨b, f, hSe, hcard⟩ := hmem S hS
    have hS' := hS
    rw [hSe] at hS' hcard
    rw [mem_singleton, hap, evalLoc, hSe, locator_one hω, hcard, hpow _ hS']
  have hlow := TwoAnchorListWitness.locator_list_lower (ReservedFiberList.cyclicDomain g hg) a
    (fun i => Units.ne_zero (g ^ ((2 * m) * i.val))) (ReservedFiberList.cyclicDomain_pow hs g hg)
    p q hpq
    ({(-(ω ^ 128)) ^ 129 * ω ^ ρ * memberWeight ω} : Finset F) (∅ : Finset F) family
    ((-1) ^ 129 * (ω ^ ρ) ^ 2) 128 (2 * m) (by decide) hshape hconst hanchor
    (by simp) (by simp) (by simp; omega)
  simp only [Fintype.card_prod, Fintype.card_fin] at hlow
  have hnum : 256 * (2 * m) - ((128 + 1) * (2 * m) + (2 * m - 1) + 2 * m) =
      125 * (2 * m) + 1 := by omega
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

/-- Every smooth domain of length `512 m` over a finite field: every budget `B < 2^128` is
exceeded at `125 (2m) + 1` errors by the interleaved code of dimension `256 m`, at every
positive width. -/
theorem smooth_failure [Finite F] [DecidableEq F] {I : Type} [Fintype I]
    (D : I ↪ F) [ReedSolomon.Smooth D] {m B width : ℕ} (hm : 0 < m) (hw : 0 < width)
    (hn : Fintype.card I = (2 * m) * 256) (hB : B < 2 ^ 128) :
    (B : ℕ∞) < Lambda (ListInterpolationBoundary.words D (128 * (2 * m)) width)
      (((125 * (2 * m) + 1 : ℕ) : ℝ) / Fintype.card I) := by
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

/-! ## 6. The sponsor regime: `n = 2^30`, `|F| < 2^256`, budget `⌊|F| / 2^128⌋` -/

section Sponsor

variable {F I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I]

omit [DecidableEq F] [Fintype I] in
/-- The order-`2^30` cyclic subgroup, as 256 fibers of size `2^22`: the closed ball of
radius `524,288,001` errors contains more than `⌊|F| / 2^128⌋` codewords of the
dimension-`2^29` code, at every positive width, whenever `|F| < 2^256`. -/
theorem cyclic_sponsor_failure (field : Fintype.card F < 2 ^ 256) (g : Fˣ)
    (hg : orderOf g = 4194304 * 256) (width : ℕ) (hw : 0 < width) :
    ((Fintype.card F / 2 ^ 128 : ℕ) : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code (ReservedFiberList.cyclicDomain g hg) (2 ^ 29) :
        Set (Fin 256 × Fin 4194304 → F))) ((524288001 : ℝ) / 2 ^ 30) := by
  have hB := (SmoothPrizeCapacityTable.prize_budget Fintype.card_pos field).1
  have h := cyclic_failure (F := F) (m := 2097152) (by decide) hw g hg hB
  norm_num at h ⊢
  exact h

/-- **Sponsor regime, rate `1/2`.** On every smooth domain of length `2^30` over a field
with fewer than `2^256` elements, at every positive interleaving width, the closed ball of
relative radius `524288001 / 2^30` contains more than `⌊|F| / 2^128⌋` codewords of
`RS[D, 2^29]`. -/
theorem sponsor_list_failure (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2 ^ 30)
    (field : Fintype.card F < 2 ^ 256) (width : ℕ) (hw : 0 < width) :
    ((Fintype.card F / 2 ^ 128 : ℕ) : ℕ∞) <
      Lambda (ListInterpolationBoundary.words D (2 ^ 29) width) ((524288001 : ℝ) / 2 ^ 30) := by
  have hB := (SmoothPrizeCapacityTable.prize_budget Fintype.card_pos field).1
  have h := smooth_failure D (m := 2097152) (by decide) hw (by rw [hn]; norm_num) hB
  rw [hn] at h
  norm_num at h ⊢
  exact h

/-- The same statement in the prize contract form: `ε* |F| < Λ` at the grid point
`524,288,001`, for the exact prize dimension `n / 2`. -/
theorem sponsor_prize_failure (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2 ^ 30)
    (field : Fintype.card F < 2 ^ 256) (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) * Fintype.card F <
      (Lambda (ListInterpolationBoundary.words D (prizeDimension (ι := I) 0) width)
        (gridPt (ι := I) 524288001 : ℝ) : ℝ≥0∞) := by
  have bad := sponsor_list_failure D hn field width (NeZero.pos width)
  rw [← RankExecutable.prizeBudget] at bad
  have hdim : prizeDimension (ι := I) 0 = 2 ^ 29 := by
    simp only [prizeDimension, prizeDenominator, hn]
    norm_num
  have hgrid : (gridPt (ι := I) 524288001 : ℝ) = (524288001 : ℝ) / 2 ^ 30 := by
    simp only [gridPt, NNReal.coe_div, NNReal.coe_natCast, hn]
    norm_num
  rw [hdim, hgrid]
  apply lt_of_not_ge
  intro safe
  exact bad.not_ge ((ListSupportRank.lambda_le_floor_iff (K := F) _ _ _).mp safe)

/-- The operational list answer at rate `1/2` on a smooth domain of length `2^30` is at most
`524,288,001` for every field with `|F| < 2^256` and every positive width. -/
theorem sponsor_first_failure_le (D : I ↪ F) [ReedSolomon.Smooth D] [DecidableEq I]
    (hn : Fintype.card I = 2 ^ 30) (field : Fintype.card F < 2 ^ 256) (width : ℕ)
    [NeZero width] :
    ∃ e : Fin (Fintype.card I + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := I) 0) width = some e ∧ e.val ≤ 524288001 := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [hn]; positivity)
  have fail := sponsor_prize_failure D hn field width
  have room : 524288001 ≤ Fintype.card I := by rw [hn]; norm_num
  have cert := RankReview.listAnswer_correct D (prizeThreshold : ℝ≥0)
    (prizeDimension (ι := I) 0) width (Nat.div_le_self _ _)
    (gridPt (ι := I) 524288001) (gridPt_le_one room)
  cases ans : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := I) 0) width with
  | none => rw [ans] at cert; exact (fail.not_ge (cert.mpr trivial)).elim
  | some e =>
    refine ⟨e, rfl, ?_⟩
    rw [ans] at cert
    have cutoff := le_of_not_gt fun h => fail.not_ge (cert.mpr h)
    change (e.val : ℝ≥0) / Fintype.card I ≤ ((524288001 : ℕ) : ℝ≥0) / Fintype.card I at cutoff
    exact_mod_cast (div_le_div_iff_of_pos_right (show (0 : ℝ≥0) < Fintype.card I by
      exact_mod_cast Fintype.card_pos)).mp cutoff

/-- Cross-check: the earlier certificate `CarbonListConstHalfBase256.rate_half_finite_failure`
gives the identical prize-form statement at `n = 2^30`. -/
theorem agrees_with_base256 (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2 ^ 30)
    (field : Fintype.card F < 2 ^ 256) (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) * Fintype.card F <
      (Lambda (ListInterpolationBoundary.words D (prizeDimension (ι := I) 0) width)
        (gridPt (ι := I) 524288001 : ℝ) : ℝ≥0∞) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [hn]; positivity)
  obtain ⟨m, -, hm, fail⟩ := CarbonListConstHalfBase256.rate_half_finite_failure D width
    (by rw [hn]; norm_num) field
  have hm' : m = 4194304 := by rw [hn] at hm; omega
  subst hm'
  exact fail

end Sponsor

end ProximityGap.AnchoredHalfRateSponsorList

#print axioms ProximityGap.AnchoredHalfRateSponsorList.card_members
#print axioms ProximityGap.AnchoredHalfRateSponsorList.member_weight
#print axioms ProximityGap.AnchoredHalfRateSponsorList.locator_one
#print axioms ProximityGap.AnchoredHalfRateSponsorList.quotient_family
#print axioms ProximityGap.AnchoredHalfRateSponsorList.cyclic_failure
#print axioms ProximityGap.AnchoredHalfRateSponsorList.smooth_failure
#print axioms ProximityGap.AnchoredHalfRateSponsorList.cyclic_sponsor_failure
#print axioms ProximityGap.AnchoredHalfRateSponsorList.sponsor_list_failure
#print axioms ProximityGap.AnchoredHalfRateSponsorList.sponsor_prize_failure
#print axioms ProximityGap.AnchoredHalfRateSponsorList.sponsor_first_failure_le
#print axioms ProximityGap.AnchoredHalfRateSponsorList.agrees_with_base256
