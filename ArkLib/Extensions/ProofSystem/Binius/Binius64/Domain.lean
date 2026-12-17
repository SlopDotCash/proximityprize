/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ToCompPoly.Fields.Binary.AdditiveNTT.GaoMateer
public import CompPoly.Fields.Binary.BF128Ghash.Impl
-- Kernel reduction of the concrete seed orbit uses the bodies of `square` and `spread32`.
import all CompPoly.Fields.Binary.BF128Ghash.Fast.Defs
import all CompPoly.Fields.Binary.Common.WordDefs

/-!
# The Binius64 additive domain

The domain uses the GHASH field and an ordered Gao–Mateer basis. Bit $i$ of a
domain index selects basis element $i$. Twiddle indices omit basis element $0$,
which contributes the other point of each folding pair.

This module fixes the GHASH seed and Binius64 index conventions. Reversed-orbit
and subspace-polynomial facts live in the field-independent Gao–Mateer module.

## References

* [Binius64 additive domain implementation](https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/math/src/ntt/domain_context.rs)
-/

@[expose] public section

namespace Binius.Binius64

/-- The GHASH field in polynomial-basis coordinates. -/
abbrev Ghash := BF128Ghash.ConcreteBF128Ghash

/-- The binary scalars act on GHASH through its constant coefficients. -/
scoped instance : Algebra (ZMod 2) Ghash := ZMod.algebra Ghash 2

/-- The finite field instance used in mathematical domain and code definitions. The
executable operations do not enumerate the elements of the entire field. -/
noncomputable scoped instance : Fintype Ghash := Fintype.ofFinite Ghash

/-- The seed of the ordered Gao–Mateer basis, in polynomial-basis coordinates. -/
def gaoMateerSeed : Ghash := BF128Ghash.ofBitVec (BitVec.ofNat 128 (2 ^ 121))

/-- The folding map $x \mapsto x^2 + x$. -/
def gaoMateerStep (x : Ghash) : Ghash := BF128Ghash.squareFast x + x

/-- The optimized square implements the folding map. -/
theorem gaoMateerStep_eq (x : Ghash) : gaoMateerStep x = x ^ 2 + x := by
  rw [gaoMateerStep, ← BF128Ghash.square_eq_squareFast, BF128Ghash.square, pow_two]

/-- The 128 basis elements in ascending order, obtained by iterating the folding map
from the seed and reversing the resulting list. -/
def gaoMateerBasisTable : Array Ghash :=
  AdditiveNTT.GaoMateer.orbitTable 128 gaoMateerStep gaoMateerSeed

@[simp] theorem gaoMateerBasisTable_size : gaoMateerBasisTable.size = 128 := by
  exact AdditiveNTT.GaoMateer.size_orbitTable _ _ _

/-- The basis element at the given index, starting at the constant element $1$. -/
def gaoMateerBasis (i : Fin 128) : Ghash :=
  gaoMateerBasisTable[i.val]'(gaoMateerBasisTable_size.symm ▸ i.isLt)

/-- Basis element $i$ is obtained by applying the folding map $127-i$ times to the seed. -/
theorem gaoMateerBasis_eq_iterate (i : Fin 128) :
    gaoMateerBasis i = gaoMateerStep^[127 - i.val] gaoMateerSeed :=
  AdditiveNTT.GaoMateer.orbitVector_eq_iterate _ _ i

/- The kernel checks the orbit in eight-step segments. Checking each segment from
its literal start avoids normalizing the entire composed field expression at once. -/
private def seedOrbitCheckpoints : List Ghash :=
  [
    0x54ff3525d3713933f3524aaa8f9ab080#128,
    0x38d713df46a560f83b0e5e557bdd9142#128,
    0xdaf14e2a87d6315a799ce3258aae7097#128,
    0xf6250a754fcadda77e9cfec04f7f4188#128,
    0xde114cb4e184278b83b228ec5d41a1de#128,
    0xeede7eb762ca01de99422e1aa96ad7f4#128,
    0xcf633f3d90fc3ea2462bf69b988f7d88#128,
    0x3c7d2d6dabab01d3d982b80783d98d6a#128,
    0x3007b2f691ad1dc1acf57423c5dc8ba5#128,
    0x55466b03b596ef712587d114d322611f#128,
    0xcbdafaebc41b278728cba2bde53d5189#128,
    0xc3537b5de604c7f4e013f13aeebe83f8#128,
    0xaeb183982895780dfd71c84072b6e7a3#128,
    0x5827db0d7c510e8a86e1853fb495d92a#128,
    0x01a68209a6823702b0c656708878aff8#128
  ].map BF128Ghash.ofBitVec

private theorem iterate_eq_last_of_isChain (initial : Ghash) (xs : List Ghash)
    (h : (initial :: xs).IsChain fun x y => gaoMateerStep^[8] x = y) :
    gaoMateerStep^[8 * xs.length] initial = (initial :: xs).getLast (by simp) := by
  induction xs generalizing initial with
  | nil => rfl
  | cons next rest ih =>
    rw [List.isChain_cons_cons] at h
    simp only [List.length_cons, Nat.mul_succ, Function.iterate_add_apply, h.1,
      List.getLast_cons_cons]
    exact ih next h.2

private theorem seedOrbitCheckpoints_correct :
    (gaoMateerSeed :: seedOrbitCheckpoints).IsChain fun x y => gaoMateerStep^[8] x = y := by
  simp only [seedOrbitCheckpoints, List.map_cons, List.map_nil, List.isChain_cons_cons,
    List.IsChain.singleton, and_true]
  decide +kernel

/-- The chosen seed folds to one after 127 steps. -/
@[simp] theorem gaoMateerBasis_zero : gaoMateerBasis 0 = 1 := by
  rw [gaoMateerBasis_eq_iterate]
  change gaoMateerStep^[7 + (8 * seedOrbitCheckpoints.length)] gaoMateerSeed = 1
  rw [Function.iterate_add_apply, iterate_eq_last_of_isChain _ _ seedOrbitCheckpoints_correct]
  decide +kernel

/-- Each positive-index basis element folds to the preceding element. -/
theorem gaoMateerStep_basis_succ (i : Fin 127) :
    gaoMateerStep (gaoMateerBasis i.succ) = gaoMateerBasis i.castSucc :=
  AdditiveNTT.GaoMateer.orbitVector_succ _ _ i

/-- Folding by at most the index of a basis element subtracts that many from its index. -/
theorem gaoMateerStep_iterate_basis_of_le (i : Fin 128) (k : Nat) (hk : k ≤ i.val) :
    gaoMateerStep^[k] (gaoMateerBasis i) = gaoMateerBasis ⟨i.val - k, by omega⟩ :=
  AdditiveNTT.GaoMateer.iterate_orbitVector_of_le _ _ i k hk

/-- Folding past the index of a basis element gives zero. -/
theorem gaoMateerStep_iterate_basis_of_lt (i : Fin 128) (k : Nat) (hk : i.val < k) :
    gaoMateerStep^[k] (gaoMateerBasis i) = 0 :=
  AdditiveNTT.GaoMateer.iterate_orbitVector_of_lt _ _ gaoMateerStep_eq gaoMateerBasis_zero i k hk

/-- The folding map as a linear endomorphism over the binary field. -/
def gaoMateerStepLinear : Ghash →ₗ[ZMod 2] Ghash :=
  AdditiveNTT.GaoMateer.stepLinear _ gaoMateerStep_eq

/-- The concrete ordered Gao–Mateer basis is linearly independent over the binary field. -/
theorem linearIndependent_gaoMateerBasis : LinearIndependent (ZMod 2) gaoMateerBasis :=
  AdditiveNTT.GaoMateer.linearIndependent_orbitVector _ _ gaoMateerStep_eq gaoMateerBasis_zero

section VanishingPolynomials

open AdditiveNTT Polynomial

private theorem gaoMateerStep_iterate_basis_eq_one (i : Fin 128) :
    gaoMateerStep^[i.val] (gaoMateerBasis i) = 1 := by
  rw [gaoMateerStep_iterate_basis_of_le i i.val (le_refl _)]
  simp

local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩

/-- The vanishing polynomial of the first `i` basis elements evaluates to the `i`-fold
iteration of the folding map. -/
theorem W_eval_eq_iterate (i : Fin 128) (x : Ghash) :
    (W (ZMod 2) gaoMateerBasis i).eval x = gaoMateerStep^[i.val] x :=
  GaoMateer.W_eval_eq_iterate gaoMateerBasis _ gaoMateerStep_eq
    gaoMateerStep_iterate_basis_eq_one i x

/-- The vanishing polynomial is already normalized: its value at basis element `i` is one. -/
theorem normalizedW_eval_eq_iterate (i : Fin 128) (x : Ghash) :
    (normalizedW (ZMod 2) gaoMateerBasis i).eval x = gaoMateerStep^[i.val] x :=
  GaoMateer.normalizedW_eval_eq_iterate gaoMateerBasis _ gaoMateerStep_eq
    gaoMateerStep_iterate_basis_eq_one i x

/-- Normalized vanishing evaluation at basis element `i + j` gives basis element `j`.
In particular, a butterfly twiddle uses the span of basis elements starting at index one. -/
theorem normalizedW_eval_gaoMateerBasis_add (i j : Fin 128) (h : i.val + j.val < 128) :
    (normalizedW (ZMod 2) gaoMateerBasis i).eval (gaoMateerBasis ⟨i.val + j.val, h⟩) =
      gaoMateerBasis j :=
  GaoMateer.normalizedW_eval_orbitVector_add _ gaoMateerStep_eq _ gaoMateerBasis_zero i j h

end VanishingPolynomials

/-- The sum of consecutive basis elements selected by the low bits of `mask`.
Indices past the end of the basis contribute zero. -/
def gaoMateerBasisSum (offset width mask : Nat) : Ghash :=
  AdditiveNTT.GaoMateer.basisSum gaoMateerBasis offset width mask

/-- The point selected by the low `logSize` bits of `index` in the initial domain. -/
def gaoMateerPoint (logSize index : Nat) : Ghash :=
  gaoMateerBasisSum 0 logSize index

/-- The twiddle for `block` in a domain whose first folding pair has `layer` remaining
index bits. Its low bits select from basis elements $1$ through `layer`. -/
def gaoMateerTwiddle (layer block : Nat) : Ghash :=
  gaoMateerBasisSum 1 layer block

/-- When the interval lies in the basis, the executable mask sum is the sum over
exactly that interval. -/
theorem gaoMateerBasisSum_eq_sum {offset width : Nat} (mask : Nat) (h : offset + width ≤ 128) :
    gaoMateerBasisSum offset width mask =
      ∑ k : Fin width, if mask.testBit k.val then gaoMateerBasis ⟨offset + k.val, by omega⟩
        else 0 :=
  AdditiveNTT.GaoMateer.basisSum_eq_sum _ mask h

/-- CompPoly's additive-NTT twiddle at a given stage is the Binius64 twiddle indexed
by the number of bits above the stage bit. -/
theorem gaoMateerTwiddle_eq_twiddleFactor {logDimension logInvRate : Nat}
    (hDomain : logDimension + logInvRate < 128) (i : Fin 128) (hi : i.val < logDimension)
    (block : Fin (2 ^ (logDimension + logInvRate - i.val - 1))) :
    gaoMateerTwiddle (logDimension + logInvRate - i.val - 1) block.val =
      AdditiveNTT.twiddleFactor (ZMod 2) gaoMateerBasis hDomain i hi block :=
  AdditiveNTT.GaoMateer.twiddle_eq_twiddleFactor gaoMateerStep gaoMateerStep_eq gaoMateerSeed
    gaoMateerBasis_zero hDomain i hi block

end Binius.Binius64
