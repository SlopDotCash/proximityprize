/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.QuotientSignatureCensus
import Mathlib.Data.Nat.Bitwise
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

/-! # A flat block family on the order-256 quotient, with exact counts

Index the order-256 quotient by exponents. The 252 exponents of 18 blocks and the exponent
`192` avoid `0` (anchor `1`), `128` (anchor `-1`) and `64` (common roots). Block `(i, s)` has parameter
`c = 2i + 1` (`i < 8`) or `c = 8` (`i = 8`) on side `0`, and `32 - c` on side `1`; its fourteen
exponents are

`4c, 256-4c | 2c, 256-2c | 128-2c, 128+2c | c, 256-c | 128-c, 128+c | 64-c, 192+c | 64+c, 192-c`,

the reciprocal pairs `P, C1, C2, G11, G12, G21, G22` of a depth-2 subtree of the halving tree.
A block state chooses a set of these exponents whose pair multiplicities satisfy
`x_P + x_C + x_G = 3` along each of the four root-to-bottom paths; there are 272 states.

A member chooses one state per block and contains `192`; its size is `129` when the block sizes
add up to `128`. The cost of the sibling pair `i` is read from a table indexed by the
d-triple `(x_C1 - x_C2 of side 0, x_C1 - x_C2 of side 1, x_P(side 0) - x_P(side 1))`.

This file proves, by exact counts evaluated in the kernel:

* `card_chosen`: exactly `51421584063013983279802427472414605574144` (about `2^135.24`)
  block assignments have size `128` and total cost at most `4`;
* `card_Dball`: exactly `225037` vectors of nine d-triples have total cost at most `4`;
* `quotient_class`: some exponent-sum class modulo `512` holds more than `B` members whenever
  `256 B` is below the count (every member has an even exponent sum).

The locator identities and the lift to Reed–Solomon lists are in
`SponsorRegimeCeilings.lean`.
-/

namespace ProximityGap.SponsorRegimeCeilings

open Finset

set_option maxRecDepth 20000

/-! ## 1. Blocks, roles and the exponent embedding -/

/-- Side-0 parameter of the sibling pair `i`: `1, 3, ..., 15`, then `8`. -/
def pairParam (i : Fin 9) : ℕ := if i.val < 8 then 2 * i.val + 1 else 8

/-- Parameter of block `(i, s)`: `pairParam i` on side `0`, `32 - pairParam i` on side `1`. -/
def blockParam (b : Fin 9 × Fin 2) : ℕ := if b.2 = 0 then pairParam b.1 else 32 - pairParam b.1

theorem blockParam_range : ∀ b : Fin 9 × Fin 2, 1 ≤ blockParam b ∧ blockParam b ≤ 31 := by
  decide

theorem blockParam_sib (i : Fin 9) : blockParam (i, 1) + blockParam (i, 0) = 32 := by
  revert i; decide

/-- The fourteen exponents of a block with parameter `c`. -/
def roleExp (c : ℕ) (k : Fin 14) : ℕ :=
  ![4 * c, 256 - 4 * c, 2 * c, 256 - 2 * c, 128 - 2 * c, 128 + 2 * c, c, 256 - c, 128 - c,
    128 + c, 64 - c, 192 + c, 64 + c, 192 - c] k

/-- Exponent roles: fourteen per block, and the top exponent `192`. -/
abbrev Role := (Σ _ : Fin 9 × Fin 2, Fin 14) ⊕ Unit

/-- The exponent of a role. -/
def roleNat : Role → ℕ
  | .inl x => roleExp (blockParam x.1) x.2
  | .inr _ => 192

/-- Exponent to role (non-role exponents map to the top role). -/
def decodeList : List Role := [
  .inr (), .inl ⟨(0, 0), 6⟩, .inl ⟨(0, 0), 2⟩, .inl ⟨(1, 0), 6⟩, .inl ⟨(0, 0), 0⟩, .inl ⟨(2, 0), 6⟩, .inl ⟨(1, 0), 2⟩, .inl ⟨(3, 0), 6⟩,
  .inl ⟨(8, 0), 6⟩, .inl ⟨(4, 0), 6⟩, .inl ⟨(2, 0), 2⟩, .inl ⟨(5, 0), 6⟩, .inl ⟨(1, 0), 0⟩, .inl ⟨(6, 0), 6⟩, .inl ⟨(3, 0), 2⟩, .inl ⟨(7, 0), 6⟩,
  .inl ⟨(8, 0), 2⟩, .inl ⟨(7, 1), 6⟩, .inl ⟨(4, 0), 2⟩, .inl ⟨(6, 1), 6⟩, .inl ⟨(2, 0), 0⟩, .inl ⟨(5, 1), 6⟩, .inl ⟨(5, 0), 2⟩, .inl ⟨(4, 1), 6⟩,
  .inl ⟨(8, 1), 6⟩, .inl ⟨(3, 1), 6⟩, .inl ⟨(6, 0), 2⟩, .inl ⟨(2, 1), 6⟩, .inl ⟨(3, 0), 0⟩, .inl ⟨(1, 1), 6⟩, .inl ⟨(7, 0), 2⟩, .inl ⟨(0, 1), 6⟩,
  .inl ⟨(8, 0), 0⟩, .inl ⟨(0, 1), 10⟩, .inl ⟨(7, 1), 2⟩, .inl ⟨(1, 1), 10⟩, .inl ⟨(4, 0), 0⟩, .inl ⟨(2, 1), 10⟩, .inl ⟨(6, 1), 2⟩, .inl ⟨(3, 1), 10⟩,
  .inl ⟨(8, 1), 10⟩, .inl ⟨(4, 1), 10⟩, .inl ⟨(5, 1), 2⟩, .inl ⟨(5, 1), 10⟩, .inl ⟨(5, 0), 0⟩, .inl ⟨(6, 1), 10⟩, .inl ⟨(4, 1), 2⟩, .inl ⟨(7, 1), 10⟩,
  .inl ⟨(8, 1), 2⟩, .inl ⟨(7, 0), 10⟩, .inl ⟨(3, 1), 2⟩, .inl ⟨(6, 0), 10⟩, .inl ⟨(6, 0), 0⟩, .inl ⟨(5, 0), 10⟩, .inl ⟨(2, 1), 2⟩, .inl ⟨(4, 0), 10⟩,
  .inl ⟨(8, 0), 10⟩, .inl ⟨(3, 0), 10⟩, .inl ⟨(1, 1), 2⟩, .inl ⟨(2, 0), 10⟩, .inl ⟨(7, 0), 0⟩, .inl ⟨(1, 0), 10⟩, .inl ⟨(0, 1), 2⟩, .inl ⟨(0, 0), 10⟩,
  .inr (), .inl ⟨(0, 0), 12⟩, .inl ⟨(0, 1), 4⟩, .inl ⟨(1, 0), 12⟩, .inl ⟨(7, 1), 0⟩, .inl ⟨(2, 0), 12⟩, .inl ⟨(1, 1), 4⟩, .inl ⟨(3, 0), 12⟩,
  .inl ⟨(8, 0), 12⟩, .inl ⟨(4, 0), 12⟩, .inl ⟨(2, 1), 4⟩, .inl ⟨(5, 0), 12⟩, .inl ⟨(6, 1), 0⟩, .inl ⟨(6, 0), 12⟩, .inl ⟨(3, 1), 4⟩, .inl ⟨(7, 0), 12⟩,
  .inl ⟨(8, 1), 4⟩, .inl ⟨(7, 1), 12⟩, .inl ⟨(4, 1), 4⟩, .inl ⟨(6, 1), 12⟩, .inl ⟨(5, 1), 0⟩, .inl ⟨(5, 1), 12⟩, .inl ⟨(5, 1), 4⟩, .inl ⟨(4, 1), 12⟩,
  .inl ⟨(8, 1), 12⟩, .inl ⟨(3, 1), 12⟩, .inl ⟨(6, 1), 4⟩, .inl ⟨(2, 1), 12⟩, .inl ⟨(4, 1), 0⟩, .inl ⟨(1, 1), 12⟩, .inl ⟨(7, 1), 4⟩, .inl ⟨(0, 1), 12⟩,
  .inl ⟨(8, 1), 0⟩, .inl ⟨(0, 1), 8⟩, .inl ⟨(7, 0), 4⟩, .inl ⟨(1, 1), 8⟩, .inl ⟨(3, 1), 0⟩, .inl ⟨(2, 1), 8⟩, .inl ⟨(6, 0), 4⟩, .inl ⟨(3, 1), 8⟩,
  .inl ⟨(8, 1), 8⟩, .inl ⟨(4, 1), 8⟩, .inl ⟨(5, 0), 4⟩, .inl ⟨(5, 1), 8⟩, .inl ⟨(2, 1), 0⟩, .inl ⟨(6, 1), 8⟩, .inl ⟨(4, 0), 4⟩, .inl ⟨(7, 1), 8⟩,
  .inl ⟨(8, 0), 4⟩, .inl ⟨(7, 0), 8⟩, .inl ⟨(3, 0), 4⟩, .inl ⟨(6, 0), 8⟩, .inl ⟨(1, 1), 0⟩, .inl ⟨(5, 0), 8⟩, .inl ⟨(2, 0), 4⟩, .inl ⟨(4, 0), 8⟩,
  .inl ⟨(8, 0), 8⟩, .inl ⟨(3, 0), 8⟩, .inl ⟨(1, 0), 4⟩, .inl ⟨(2, 0), 8⟩, .inl ⟨(0, 1), 0⟩, .inl ⟨(1, 0), 8⟩, .inl ⟨(0, 0), 4⟩, .inl ⟨(0, 0), 8⟩,
  .inr (), .inl ⟨(0, 0), 9⟩, .inl ⟨(0, 0), 5⟩, .inl ⟨(1, 0), 9⟩, .inl ⟨(0, 1), 1⟩, .inl ⟨(2, 0), 9⟩, .inl ⟨(1, 0), 5⟩, .inl ⟨(3, 0), 9⟩,
  .inl ⟨(8, 0), 9⟩, .inl ⟨(4, 0), 9⟩, .inl ⟨(2, 0), 5⟩, .inl ⟨(5, 0), 9⟩, .inl ⟨(1, 1), 1⟩, .inl ⟨(6, 0), 9⟩, .inl ⟨(3, 0), 5⟩, .inl ⟨(7, 0), 9⟩,
  .inl ⟨(8, 0), 5⟩, .inl ⟨(7, 1), 9⟩, .inl ⟨(4, 0), 5⟩, .inl ⟨(6, 1), 9⟩, .inl ⟨(2, 1), 1⟩, .inl ⟨(5, 1), 9⟩, .inl ⟨(5, 0), 5⟩, .inl ⟨(4, 1), 9⟩,
  .inl ⟨(8, 1), 9⟩, .inl ⟨(3, 1), 9⟩, .inl ⟨(6, 0), 5⟩, .inl ⟨(2, 1), 9⟩, .inl ⟨(3, 1), 1⟩, .inl ⟨(1, 1), 9⟩, .inl ⟨(7, 0), 5⟩, .inl ⟨(0, 1), 9⟩,
  .inl ⟨(8, 1), 1⟩, .inl ⟨(0, 1), 13⟩, .inl ⟨(7, 1), 5⟩, .inl ⟨(1, 1), 13⟩, .inl ⟨(4, 1), 1⟩, .inl ⟨(2, 1), 13⟩, .inl ⟨(6, 1), 5⟩, .inl ⟨(3, 1), 13⟩,
  .inl ⟨(8, 1), 13⟩, .inl ⟨(4, 1), 13⟩, .inl ⟨(5, 1), 5⟩, .inl ⟨(5, 1), 13⟩, .inl ⟨(5, 1), 1⟩, .inl ⟨(6, 1), 13⟩, .inl ⟨(4, 1), 5⟩, .inl ⟨(7, 1), 13⟩,
  .inl ⟨(8, 1), 5⟩, .inl ⟨(7, 0), 13⟩, .inl ⟨(3, 1), 5⟩, .inl ⟨(6, 0), 13⟩, .inl ⟨(6, 1), 1⟩, .inl ⟨(5, 0), 13⟩, .inl ⟨(2, 1), 5⟩, .inl ⟨(4, 0), 13⟩,
  .inl ⟨(8, 0), 13⟩, .inl ⟨(3, 0), 13⟩, .inl ⟨(1, 1), 5⟩, .inl ⟨(2, 0), 13⟩, .inl ⟨(7, 1), 1⟩, .inl ⟨(1, 0), 13⟩, .inl ⟨(0, 1), 5⟩, .inl ⟨(0, 0), 13⟩,
  .inr (), .inl ⟨(0, 0), 11⟩, .inl ⟨(0, 1), 3⟩, .inl ⟨(1, 0), 11⟩, .inl ⟨(7, 0), 1⟩, .inl ⟨(2, 0), 11⟩, .inl ⟨(1, 1), 3⟩, .inl ⟨(3, 0), 11⟩,
  .inl ⟨(8, 0), 11⟩, .inl ⟨(4, 0), 11⟩, .inl ⟨(2, 1), 3⟩, .inl ⟨(5, 0), 11⟩, .inl ⟨(6, 0), 1⟩, .inl ⟨(6, 0), 11⟩, .inl ⟨(3, 1), 3⟩, .inl ⟨(7, 0), 11⟩,
  .inl ⟨(8, 1), 3⟩, .inl ⟨(7, 1), 11⟩, .inl ⟨(4, 1), 3⟩, .inl ⟨(6, 1), 11⟩, .inl ⟨(5, 0), 1⟩, .inl ⟨(5, 1), 11⟩, .inl ⟨(5, 1), 3⟩, .inl ⟨(4, 1), 11⟩,
  .inl ⟨(8, 1), 11⟩, .inl ⟨(3, 1), 11⟩, .inl ⟨(6, 1), 3⟩, .inl ⟨(2, 1), 11⟩, .inl ⟨(4, 0), 1⟩, .inl ⟨(1, 1), 11⟩, .inl ⟨(7, 1), 3⟩, .inl ⟨(0, 1), 11⟩,
  .inl ⟨(8, 0), 1⟩, .inl ⟨(0, 1), 7⟩, .inl ⟨(7, 0), 3⟩, .inl ⟨(1, 1), 7⟩, .inl ⟨(3, 0), 1⟩, .inl ⟨(2, 1), 7⟩, .inl ⟨(6, 0), 3⟩, .inl ⟨(3, 1), 7⟩,
  .inl ⟨(8, 1), 7⟩, .inl ⟨(4, 1), 7⟩, .inl ⟨(5, 0), 3⟩, .inl ⟨(5, 1), 7⟩, .inl ⟨(2, 0), 1⟩, .inl ⟨(6, 1), 7⟩, .inl ⟨(4, 0), 3⟩, .inl ⟨(7, 1), 7⟩,
  .inl ⟨(8, 0), 3⟩, .inl ⟨(7, 0), 7⟩, .inl ⟨(3, 0), 3⟩, .inl ⟨(6, 0), 7⟩, .inl ⟨(1, 0), 1⟩, .inl ⟨(5, 0), 7⟩, .inl ⟨(2, 0), 3⟩, .inl ⟨(4, 0), 7⟩,
  .inl ⟨(8, 0), 7⟩, .inl ⟨(3, 0), 7⟩, .inl ⟨(1, 0), 3⟩, .inl ⟨(2, 0), 7⟩, .inl ⟨(0, 0), 1⟩, .inl ⟨(1, 0), 7⟩, .inl ⟨(0, 0), 3⟩, .inl ⟨(0, 0), 7⟩]
/-- Decoding of exponents. -/
def decodeNat (j : ℕ) : Role := decodeList.getD j (.inr ())

theorem decode_roleNat : ∀ ρ : Role, decodeNat (roleNat ρ) = ρ := by decide

theorem roleNat_injective : Function.Injective roleNat :=
  Function.LeftInverse.injective decode_roleNat

theorem roleNat_bounds : ∀ ρ : Role,
    roleNat ρ < 256 ∧ roleNat ρ ≠ 0 ∧ roleNat ρ ≠ 64 ∧ roleNat ρ ≠ 128 := by decide

/-- The exponent embedding into the quotient indices. -/
def enc : Role ↪ Fin 256 :=
  ⟨fun ρ => ⟨roleNat ρ, (roleNat_bounds ρ).1⟩,
    fun _ _ h => roleNat_injective (congrArg Fin.val h)⟩

/-! ## 2. Block states -/

/-- The 272 oriented states of a depth-2 block, as bit masks over the 14 roles. -/
def stateMask : Fin 272 → ℕ := ![23, 27, 39, 43, 61, 62, 339, 355, 373, 374, 377, 378, 403, 419, 437, 438, 441, 442, 595, 611, 629, 630, 633, 634, 659, 675, 693, 694, 697, 698, 1009, 1010, 5127, 5131, 5149, 5150, 5165, 5166, 5443, 5461, 5462, 5465, 5466, 5477, 5478, 5481, 5482, 5500, 5507, 5525, 5526, 5529, 5530, 5541, 5542, 5545, 5546, 5564, 5699, 5717, 5718, 5721, 5722, 5733, 5734, 5737, 5738, 5756, 5763, 5781, 5782, 5785, 5786, 5797, 5798, 5801, 5802, 5820, 6097, 6098, 6113, 6114, 6132, 6136, 6151, 6155, 6173, 6174, 6189, 6190, 6467, 6485, 6486, 6489, 6490, 6501, 6502, 6505, 6506, 6524, 6531, 6549, 6550, 6553, 6554, 6565, 6566, 6569, 6570, 6588, 6723, 6741, 6742, 6745, 6746, 6757, 6758, 6761, 6762, 6780, 6787, 6805, 6806, 6809, 6810, 6821, 6822, 6825, 6826, 6844, 7121, 7122, 7137, 7138, 7156, 7160, 9223, 9227, 9245, 9246, 9261, 9262, 9539, 9557, 9558, 9561, 9562, 9573, 9574, 9577, 9578, 9596, 9603, 9621, 9622, 9625, 9626, 9637, 9638, 9641, 9642, 9660, 9795, 9813, 9814, 9817, 9818, 9829, 9830, 9833, 9834, 9852, 9859, 9877, 9878, 9881, 9882, 9893, 9894, 9897, 9898, 9916, 10193, 10194, 10209, 10210, 10228, 10232, 10247, 10251, 10269, 10270, 10285, 10286, 10563, 10581, 10582, 10585, 10586, 10597, 10598, 10601, 10602, 10620, 10627, 10645, 10646, 10649, 10650, 10661, 10662, 10665, 10666, 10684, 10819, 10837, 10838, 10841, 10842, 10853, 10854, 10857, 10858, 10876, 10883, 10901, 10902, 10905, 10906, 10917, 10918, 10921, 10922, 10940, 11217, 11218, 11233, 11234, 11252, 11256, 15373, 15374, 15685, 15686, 15689, 15690, 15708, 15724, 15749, 15750, 15753, 15754, 15772, 15788, 15941, 15942, 15945, 15946, 15964, 15980, 16005, 16006, 16009, 16010, 16028, 16044, 16321, 16322, 16340, 16344, 16356, 16360]

/-- The type `(x_P, x_C1, x_C2)` of each state, as an index into `typeP`, `typeC1`, `typeC2`. -/
def typeOf : Fin 272 → Fin 17 := ![16, 16, 16, 16, 12, 12, 14, 14, 9, 9, 9, 9, 14, 14, 9, 9, 9, 9, 14, 14, 9, 9, 9, 9, 14, 14, 9, 9, 9, 9, 6, 6, 15, 15, 11, 11, 11, 11, 13, 8, 8, 8, 8, 8, 8, 8, 8, 3, 13, 8, 8, 8, 8, 8, 8, 8, 8, 3, 13, 8, 8, 8, 8, 8, 8, 8, 8, 3, 13, 8, 8, 8, 8, 8, 8, 8, 8, 3, 5, 5, 5, 5, 1, 1, 15, 15, 11, 11, 11, 11, 13, 8, 8, 8, 8, 8, 8, 8, 8, 3, 13, 8, 8, 8, 8, 8, 8, 8, 8, 3, 13, 8, 8, 8, 8, 8, 8, 8, 8, 3, 13, 8, 8, 8, 8, 8, 8, 8, 8, 3, 5, 5, 5, 5, 1, 1, 15, 15, 11, 11, 11, 11, 13, 8, 8, 8, 8, 8, 8, 8, 8, 3, 13, 8, 8, 8, 8, 8, 8, 8, 8, 3, 13, 8, 8, 8, 8, 8, 8, 8, 8, 3, 13, 8, 8, 8, 8, 8, 8, 8, 8, 3, 5, 5, 5, 5, 1, 1, 15, 15, 11, 11, 11, 11, 13, 8, 8, 8, 8, 8, 8, 8, 8, 3, 13, 8, 8, 8, 8, 8, 8, 8, 8, 3, 13, 8, 8, 8, 8, 8, 8, 8, 8, 3, 13, 8, 8, 8, 8, 8, 8, 8, 8, 3, 5, 5, 5, 5, 1, 1, 10, 10, 7, 7, 7, 7, 2, 2, 7, 7, 7, 7, 2, 2, 7, 7, 7, 7, 2, 2, 7, 7, 7, 7, 2, 2, 4, 4, 0, 0, 0, 0]

def typeP : Fin 17 → ℕ := ![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2]
def typeC1 : Fin 17 → ℕ := ![1, 1, 2, 2, 0, 0, 0, 1, 1, 1, 2, 2, 2, 0, 0, 1, 1]
def typeC2 : Fin 17 → ℕ := ![1, 2, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 0, 1]
/-- Number of oriented states of each type. -/
def typeCount : Fin 17 → ℕ := ![4, 8, 8, 16, 2, 16, 2, 16, 128, 16, 2, 16, 2, 16, 8, 8, 4]

/-- Integer cost of a d-triple `(d1 + 2, d2 + 2, delta + 2)` (99 = does not occur). -/
def costTab : Fin 5 → Fin 5 → Fin 5 → ℕ := ![![![99, 99, 9, 99, 99], ![99, 8, 6, 7, 99], ![99, 7, 5, 6, 99], ![99, 8, 6, 7, 99], ![99, 99, 9, 99, 99]],
  ![![99, 7, 6, 8, 99], ![6, 4, 3, 4, 6], ![5, 2, 1, 3, 5], ![6, 4, 3, 4, 6], ![99, 7, 6, 8, 99]],
  ![![99, 6, 5, 7, 99], ![5, 3, 1, 2, 5], ![4, 1, 0, 1, 4], ![5, 3, 1, 2, 5], ![99, 6, 5, 7, 99]],
  ![![99, 7, 6, 8, 99], ![6, 4, 3, 4, 6], ![5, 2, 1, 3, 5], ![6, 4, 3, 4, 6], ![99, 7, 6, 8, 99]],
  ![![99, 99, 9, 99, 99], ![99, 8, 6, 7, 99], ![99, 7, 5, 6, 99], ![99, 8, 6, 7, 99], ![99, 99, 9, 99, 99]]]
/-- The roles chosen by a state. -/
def allowed (s : Fin 272) : Finset (Fin 14) := univ.filter fun k => (stateMask s).testBit k.val

theorem stateMask_lt : ∀ s : Fin 272, stateMask s < 2 ^ 14 := by decide

theorem stateMask_strictMono : StrictMono stateMask :=
  Fin.strictMono_iff_lt_succ.mpr (by decide)

theorem allowed_injective : Function.Injective allowed := by
  intro s t h
  apply stateMask_strictMono.injective
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 14
  · have hm := congrArg (fun S => (⟨k, hk⟩ : Fin 14) ∈ S) h
    simp only [allowed, mem_filter, mem_univ, true_and, eq_iff_iff] at hm
    exact Bool.eq_iff_iff.mpr hm
  · have h14 : 2 ^ 14 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt ((stateMask_lt s).trans_le h14),
      Nat.testBit_eq_false_of_lt ((stateMask_lt t).trans_le h14)]

/-- Number of chosen roles of the pair node `n` (roles `2n` and `2n + 1`). -/
def mult (s : Fin 272) (n : ℕ) : ℕ := ((allowed s).filter fun k => k.val / 2 = n).card

/-- Size of a type `(x_P, x_C1, x_C2)`. -/
def typeSize (t : Fin 17) : ℕ :=
  typeP t + typeC1 t + typeC2 t + 2 * (3 - typeP t - typeC1 t) + 2 * (3 - typeP t - typeC2 t)

theorem state_data : ∀ s : Fin 272,
    mult s 0 = typeP (typeOf s) ∧ mult s 1 = typeC1 (typeOf s) ∧ mult s 2 = typeC2 (typeOf s) ∧
    mult s 3 + typeP (typeOf s) + typeC1 (typeOf s) = 3 ∧
    mult s 4 + typeP (typeOf s) + typeC1 (typeOf s) = 3 ∧
    mult s 5 + typeP (typeOf s) + typeC2 (typeOf s) = 3 ∧
    mult s 6 + typeP (typeOf s) + typeC2 (typeOf s) = 3 ∧
    (allowed s).card = typeSize (typeOf s) := by decide

theorem type_count : ∀ t : Fin 17, (univ.filter fun s : Fin 272 => typeOf s = t).card = typeCount t := by
  decide

theorem typeSize_le : ∀ t : Fin 17, typeSize t ≤ 10 := by decide

theorem card_allowed (s : Fin 272) : (allowed s).card = typeSize (typeOf s) :=
  (state_data s).2.2.2.2.2.2.2

/-- The chosen roles with an exponent of the form `c`, `256 - c`, `128 ± c`, `64 ± c`,
`192 ± c` (pair nodes `G11 .. G22`) are even in number. -/
theorem even_bottom : ∀ s : Fin 272, ((allowed s).filter fun k => 6 ≤ k.val).card % 2 = 0 := by
  decide

/-! ## 3. d-triples and costs -/

/-- `a + 2 - b`, as an element of `Fin 5`. -/
def d5 (a b : ℕ) : Fin 5 := ⟨(a + 2 - b) % 5, Nat.mod_lt _ (by decide)⟩

/-- The d-triple of a pair of types. -/
def tripOf (t1 t2 : Fin 17) : Fin 5 × Fin 5 × Fin 5 :=
  (d5 (typeC1 t1) (typeC2 t1), d5 (typeC1 t2) (typeC2 t2), d5 (typeP t1) (typeP t2))

/-- Cost of a d-triple, capped at `5`. -/
def cost5 (x : Fin 5 × Fin 5 × Fin 5) : ℕ := min (costTab x.1 x.2.1 x.2.2) 5

/-- Cost of a pair of block states. -/
def pairCost (s1 s2 : Fin 272) : ℕ := cost5 (tripOf (typeOf s1) (typeOf s2))

/-! ## 4. Members -/

/-- Selected roles of the assignment `f`. -/
def roles (f : Fin 9 × Fin 2 → Fin 272) : Finset Role :=
  (univ.sigma fun b => allowed (f b)).disjSum {()}

/-- A member of the family, as a set of quotient indices. -/
def member (f : Fin 9 × Fin 2 → Fin 272) : Finset (Fin 256) := (roles f).map enc

/-- Block part of the size. Irreducible: it must never be evaluated on concrete assignments. -/
@[irreducible] def totalSize (f : Fin 9 × Fin 2 → Fin 272) : ℕ := ∑ b, (allowed (f b)).card

theorem totalSize_eq (f : Fin 9 × Fin 2 → Fin 272) : totalSize f = ∑ b, (allowed (f b)).card := by
  unfold totalSize; rfl

/-- Total cost over the nine sibling pairs. -/
@[irreducible] def famCost (f : Fin 9 × Fin 2 → Fin 272) : ℕ := ∑ i, pairCost (f (i, 0)) (f (i, 1))

theorem famCost_eq (f : Fin 9 × Fin 2 → Fin 272) :
    famCost f = ∑ i, pairCost (f (i, 0)) (f (i, 1)) := by
  unfold famCost; rfl

theorem card_member (f : Fin 9 × Fin 2 → Fin 272) : (member f).card = totalSize f + 1 := by
  rw [totalSize_eq]
  simp only [member, roles, card_map, card_disjSum, card_sigma, card_singleton]

theorem member_injective : Function.Injective member := by
  intro f f' h
  have hr : roles f = roles f' := map_injective enc h
  funext b
  apply allowed_injective
  ext k
  have := congrArg (fun R => (Sum.inl ⟨b, k⟩ : Role) ∈ R) hr
  simpa [roles] using this

theorem mem_member_val {f : Fin 9 × Fin 2 → Fin 272} {i : Fin 256} (h : i ∈ member f) :
    i.val ≠ 0 ∧ i.val ≠ 64 ∧ i.val ≠ 128 := by
  obtain ⟨ρ, -, rfl⟩ := mem_map.mp h
  exact (roleNat_bounds ρ).2

/-- The admissible assignments: size `128` and cost at most `4`. -/
@[irreducible] noncomputable def chosen : Finset (Fin 9 × Fin 2 → Fin 272) :=
  univ.filter fun f => totalSize f = 128 ∧ famCost f ≤ 4

theorem mem_chosen {f : Fin 9 × Fin 2 → Fin 272} :
    f ∈ chosen ↔ totalSize f = 128 ∧ famCost f ≤ 4 := by
  unfold chosen; simp

/-- The members of size `129` and cost at most `4`. -/
@[irreducible] noncomputable def members : Finset (Finset (Fin 256)) := chosen.image member

theorem mem_members {S : Finset (Fin 256)} (h : S ∈ members) :
    ∃ f, S = member f ∧ totalSize f = 128 ∧ famCost f ≤ 4 := by
  unfold members at h
  obtain ⟨f, hf, rfl⟩ := mem_image.mp h
  exact ⟨f, rfl, mem_chosen.mp hf⟩

/-! ## 5. Exact counts -/

/-- Sibling pairs of states. -/
def pairEquiv : (Fin 9 × Fin 2 → Fin 272) ≃ (Fin 9 → Fin 272 × Fin 272) where
  toFun f i := (f (i, 0), f (i, 1))
  invFun F b := if b.2 = 0 then (F b.1).1 else (F b.1).2
  left_inv f := by
    funext b
    rcases b with ⟨i, s⟩
    fin_cases s <;> rfl
  right_inv F := by
    funext i
    simp

/-- Weight of a pair of states: its size plus `256` times its cost. -/
def pairWt (x : Fin 272 × Fin 272) : ℕ :=
  typeSize (typeOf x.1) + typeSize (typeOf x.2) + 256 * pairCost x.1 x.2

/-- Weight of a pair of types. -/
def typeWt (t1 t2 : Fin 17) : ℕ := typeSize t1 + typeSize t2 + 256 * cost5 (tripOf t1 t2)

theorem sum_typeOf {M : Type} [AddCommMonoid M] (H : Fin 17 → M) :
    ∑ s : Fin 272, H (typeOf s) = ∑ t : Fin 17, typeCount t • H t := by
  rw [← Finset.sum_fiberwise' (univ : Finset (Fin 272)) typeOf H]
  apply sum_congr rfl
  intro t _
  rw [sum_const, type_count]

theorem pair_sum (B : ℕ) :
    ∑ x : Fin 272 × Fin 272, B ^ pairWt x =
      ∑ t1 : Fin 17, ∑ t2 : Fin 17, typeCount t1 * typeCount t2 * B ^ typeWt t1 t2 := by
  rw [Fintype.sum_prod_type]
  have h1 (s1 : Fin 272) : ∑ s2 : Fin 272, B ^ pairWt (s1, s2) =
      ∑ t2 : Fin 17, typeCount t2 * B ^ typeWt (typeOf s1) t2 := by
    have := sum_typeOf (fun t2 => B ^ typeWt (typeOf s1) t2)
    simpa [pairWt, typeWt, pairCost, smul_eq_mul] using this
  simp only [h1]
  have := sum_typeOf (fun t1 => ∑ t2 : Fin 17, typeCount t2 * B ^ typeWt t1 t2)
  rw [this]
  apply sum_congr rfl
  intro t1 _
  rw [smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro t2 _
  ring

/-- Weight of a vector of pairs. -/
def vecWt (F : Fin 9 → Fin 272 × Fin 272) : ℕ := ∑ i, pairWt (F i)

theorem sum_vecWt (B : ℕ) :
    ∑ F : Fin 9 → Fin 272 × Fin 272, B ^ vecWt F = (∑ x : Fin 272 × Fin 272, B ^ pairWt x) ^ 9 := by
  rw [Finset.sum_pow', Fintype.piFinset_univ]
  apply sum_congr rfl
  intro F _
  rw [vecWt, ← prod_pow_eq_pow_sum]

theorem card_vec_le : Fintype.card (Fin 9 → Fin 272 × Fin 272) < 2 ^ 150 := by
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  norm_num

theorem count_digit (m : ℕ) :
    (univ.filter fun F : Fin 9 → Fin 272 × Fin 272 => vecWt F = m).card =
      (∑ t1 : Fin 17, ∑ t2 : Fin 17, typeCount t1 * typeCount t2 * (2 ^ 150) ^ typeWt t1 t2) ^ 9
        / (2 ^ 150) ^ m % 2 ^ 150 := by
  have hc : (univ : Finset (Fin 9 → Fin 272 × Fin 272)).card < 2 ^ 150 := by
    rw [card_univ]; exact card_vec_le
  rw [← QuotientSignatureCensus.digit_count _ vecWt (2 ^ 150) m hc, sum_vecWt, pair_sum]

/-- The closed form of the count of admissible assignments. -/
theorem count_value :
    (∑ c ∈ range 5,
      (∑ t1 : Fin 17, ∑ t2 : Fin 17, typeCount t1 * typeCount t2 * (2 ^ 150) ^ typeWt t1 t2) ^ 9
        / (2 ^ 150) ^ (128 + 256 * c) % 2 ^ 150) =
      51421584063013983279802427472414605574144 := by
  decide +kernel

theorem size_lt (F : Fin 9 → Fin 272 × Fin 272) :
    ∑ i, (typeSize (typeOf (F i).1) + typeSize (typeOf (F i).2)) ≤ 180 := by
  calc ∑ i, (typeSize (typeOf (F i).1) + typeSize (typeOf (F i).2))
      ≤ ∑ _i : Fin 9, 20 := sum_le_sum fun i _ =>
        Nat.add_le_add (typeSize_le _) (typeSize_le _) |>.trans (by norm_num)
    _ = 180 := by simp

theorem vecWt_eq (F : Fin 9 → Fin 272 × Fin 272) :
    vecWt F = ∑ i, (typeSize (typeOf (F i).1) + typeSize (typeOf (F i).2)) +
      256 * ∑ i, pairCost (F i).1 (F i).2 := by
  simp only [vecWt, pairWt, sum_add_distrib, mul_sum]

set_option linter.constructorNameAsVariable false in
theorem card_chosen : chosen.card = 51421584063013983279802427472414605574144 := by
  classical
  let S (F : Fin 9 → Fin 272 × Fin 272) := ∑ i, (typeSize (typeOf (F i).1) + typeSize (typeOf (F i).2))
  let Cs (F : Fin 9 → Fin 272 × Fin 272) := ∑ i, pairCost (F i).1 (F i).2
  have h1 : chosen.card = (univ.filter fun F => S F = 128 ∧ Cs F ≤ 4).card := by
    apply card_equiv pairEquiv
    intro f
    simp only [mem_chosen, mem_filter, mem_univ, true_and, S, Cs, totalSize_eq, famCost_eq,
      pairEquiv, Equiv.coe_fn_mk]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, card_allowed]
  have h2 : (univ.filter fun F => S F = 128 ∧ Cs F ≤ 4).card =
      ∑ c ∈ range 5, (univ.filter fun F => vecWt F = 128 + 256 * c).card := by
    rw [card_eq_sum_card_fiberwise (f := Cs) (t := range 5)]
    · apply sum_congr rfl
      intro c hc
      refine congrArg Finset.card ?_
      ext F
      simp only [mem_filter, mem_univ, true_and]
      have hS := size_lt F
      rw [vecWt_eq]
      dsimp only [S, Cs]
      generalize ∑ i, (typeSize (typeOf (F i).1) + typeSize (typeOf (F i).2)) = s at hS ⊢
      generalize ∑ i, pairCost (F i).1 (F i).2 = cs
      have hc' := mem_range.mp hc
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; omega
      · intro h; omega
    · intro F hF
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hF
      exact mem_coe.mpr (mem_range.mpr (by omega))
  rw [h1, h2]
  simp only [count_digit]
  exact count_value

theorem card_members : members.card = 51421584063013983279802427472414605574144 := by
  unfold members
  rw [card_image_of_injective _ member_injective, card_chosen]

theorem sum_tripWt (B : ℕ) :
    ∑ v : Fin 9 → Fin 5 × Fin 5 × Fin 5, B ^ (∑ i, cost5 (v i)) =
      (∑ x : Fin 5 × Fin 5 × Fin 5, B ^ cost5 x) ^ 9 := by
  rw [Finset.sum_pow', Fintype.piFinset_univ]
  apply sum_congr rfl
  intro v _
  rw [← prod_pow_eq_pow_sum]

/-- Vectors of nine d-triples of total cost at most `4`. -/
@[irreducible] noncomputable def Dball : Finset (Fin 9 → Fin 5 × Fin 5 × Fin 5) :=
  univ.filter fun v => ∑ i, cost5 (v i) ≤ 4

theorem mem_Dball {v : Fin 9 → Fin 5 × Fin 5 × Fin 5} : v ∈ Dball ↔ ∑ i, cost5 (v i) ≤ 4 := by
  unfold Dball; simp

theorem card_Dball : Dball.card = 225037 := by
  classical
  have hc : (univ : Finset (Fin 9 → Fin 5 × Fin 5 × Fin 5)).card < 2 ^ 64 := by
    rw [card_univ]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    norm_num
  have hsplit : Dball.card =
      ∑ c ∈ range 5, (univ.filter fun v : Fin 9 → Fin 5 × Fin 5 × Fin 5 =>
        ∑ i, cost5 (v i) = c).card := by
    rw [card_eq_sum_card_fiberwise (f := fun v : Fin 9 → Fin 5 × Fin 5 × Fin 5 => ∑ i, cost5 (v i))
      (t := range 5)]
    · apply sum_congr rfl
      intro c hc
      refine congrArg Finset.card ?_
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_Dball]
      have := mem_range.mp hc
      constructor
      · rintro ⟨-, h⟩; exact h
      · intro h; exact ⟨by omega, h⟩
    · intro v hv
      exact mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (mem_Dball.mp (mem_coe.mp hv))))
  have hdig (c : ℕ) : (univ.filter fun v : Fin 9 → Fin 5 × Fin 5 × Fin 5 =>
      ∑ i, cost5 (v i) = c).card =
      (∑ x : Fin 5 × Fin 5 × Fin 5, (2 ^ 64) ^ cost5 x) ^ 9 / (2 ^ 64) ^ c % 2 ^ 64 := by
    rw [← QuotientSignatureCensus.digit_count _ (fun v : Fin 9 → Fin 5 × Fin 5 × Fin 5 =>
      ∑ i, cost5 (v i)) (2 ^ 64) c hc, sum_tripWt]
  rw [hsplit]
  simp only [hdig]
  decide +kernel

/-! ## 6. Exponent sums and the pigeonhole on classes modulo 512 -/

theorem roleExp_mod2 (c : ℕ) (hc : c ≤ 31) (k : Fin 14) :
    roleExp c k % 2 = if 6 ≤ k.val then c % 2 else 0 := by
  fin_cases k <;> simp [roleExp] <;> omega

theorem block_sum_even (c : ℕ) (hc : c ≤ 31) (s : Fin 272) :
    (∑ k ∈ allowed s, roleExp c k) % 2 = 0 := by
  rw [Finset.sum_nat_mod]
  rw [sum_congr rfl (fun k _ => roleExp_mod2 c hc k)]
  rw [← sum_filter, sum_const, smul_eq_mul]
  have he := even_bottom s
  rw [Nat.mul_mod, he, zero_mul, Nat.zero_mod]

theorem member_sum (f : Fin 9 × Fin 2 → Fin 272) :
    ∑ i ∈ member f, i.val = (∑ b, ∑ k ∈ allowed (f b), roleExp (blockParam b) k) + 192 := by
  simp only [member, roles, sum_map, sum_disjSum, sum_sigma, sum_singleton]
  rfl

theorem member_sum_even (f : Fin 9 × Fin 2 → Fin 272) : (∑ i ∈ member f, i.val) % 2 = 0 := by
  rw [member_sum, Nat.add_mod, Finset.sum_nat_mod]
  rw [sum_congr rfl (fun b _ => block_sum_even (blockParam b) (blockParam_range b).2 (f b))]
  simp

/-- Some exponent-sum class modulo `512` has more than `B` members, whenever `256 B` is below the
exact family size. Only the `256` even residues occur. -/
theorem quotient_class (B : ℕ) (hB : 256 * B < 51421584063013983279802427472414605574144) :
    ∃ ρ : ℕ, B < (members.filter fun S => (∑ i ∈ S, i.val) % 512 = ρ).card := by
  have ht : ((range 512).filter fun r => r % 2 = 0).card = 256 := by decide
  obtain ⟨ρ, -, hρ⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := members) (t := (range 512).filter fun r => r % 2 = 0)
    (f := fun S => (∑ i ∈ S, i.val) % 512) (n := B)
    (by
      intro S hS
      obtain ⟨f, rfl, -, -⟩ := mem_members hS
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
      have := member_sum_even f
      omega)
    (by rw [ht, card_members]; exact hB)
  exact ⟨ρ, hρ⟩

end ProximityGap.SponsorRegimeCeilings

#print axioms ProximityGap.SponsorRegimeCeilings.card_chosen
#print axioms ProximityGap.SponsorRegimeCeilings.card_Dball
#print axioms ProximityGap.SponsorRegimeCeilings.quotient_class
