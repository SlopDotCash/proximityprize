/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (c58c040c3d40a1dc3fd637c6a05e60adef321906).
-/
module

public import ArkLib.Extensions.Commitments.Functional.Akita.WeakBinding
public import ArkLib.Commitments.Functional.Hachi.EvalSplit
public import ArkLib.Data.Lattices.CyclotomicRing.Subfield.Bijectivity

/-!
# Akita evaluation by trace

For one group, `TracePoint` derives the position, block and packing weights
in (66), (95) and (96) from the split point (65) of [DBKVBGLZT26].
`TracePoint.trace_eq_iff` characterizes the functional (97) by the trace
identity after clearing the unit denominator `d_A / k`. Given the packed weights,
`scaledTrace` computes the left side of this identity in the inner ring.

`TracePoint.row_eq_eval` identifies the row (98) on the partials (66) with the
multilinear evaluation of the decoded table. `Opening.Weak.trace_eq` applies this
identity to a weak opening for any supplied batching weights and reduced target.
`Opening.weak_iff_trace` also gives the converse with authentication and the
partial equations fixed. A zero weight imposes no condition on that claim's value.

The weights are computed in the inner ring and proved to lie in the fixed
subring. To decode a coordinate, pair the ring element with a unit vector
and divide by the trace scale in the coefficient field. The inverse of
`psiLinearEquiv` is used only in proofs.

For the single group in (101), supply claim weights ϑ times the tensor
factor θ and the target ∑ ϑ · ṽ. The tensor protocol, its nonzero check,
the digit expansion (99) and per-claim batching soundness are separate.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
    Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial
    Commitment Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

open ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus CompPoly CMlPolynomialEval

namespace Akita.FoldShape

variable (F : FoldShape) (q κ : ℕ) [Fact (Nat.Prime q)]

/-- Scalars fixed by the trace subgroup for the inner degree and `k = 2 ^ κ`. -/
abbrev TraceScalar : Type := fixedSubring (R := ZMod q) F.source.layout.inner (2 ^ κ)

/-- A split point with packing variables on the low bits of each table index. -/
structure TracePoint where
  /-- Two must be invertible in the coefficient field. -/
  h2 : (2 : ZMod q) ≠ 0
  /-- The subgroup and packing maps require twice the scalar degree to divide the ring degree. -/
  hk : 2 * 2 ^ κ ∣ 2 ^ F.source.layout.inner
  /-- Number of position variables. -/
  posBits : ℕ
  /-- Number of block variables, including the space for padding. -/
  blockBits : ℕ
  /-- A stored block contains one ring element for each Boolean position. -/
  entries : F.source.entries = 2 ^ posBits
  /-- The stored blocks occupy a prefix of the block cube. -/
  blocks : F.source.layout.blocks ≤ 2 ^ blockBits
  /-- Point for the coordinates packed into a single ring element. -/
  pack : Vector (F.TraceScalar q κ) (F.source.layout.inner - κ)
  /-- Point within a block. -/
  position : Vector (F.TraceScalar q κ) posBits
  /-- Point across blocks. -/
  block : Vector (F.TraceScalar q κ) blockBits

variable {F q κ}

/-- The unnormalized trace of the partial against the conjugate of the packed weights.
For weights from an admissible point the result is its observation scaled by `d_A / k`. -/
def scaledTrace (α kBits : ℕ) (z packed : PrimePowTwoRing q α) : PrimePowTwoRing q α :=
  traceHComp α (2 ^ kBits) (z * galoisAut (primePowTwoModulus q α) (conjExp α) packed)

namespace TracePoint

variable (ρ : F.TracePoint q κ)

/-- Concatenate the variables from least to most significant in CompPoly's order. -/
def point : Vector (F.TraceScalar q κ) (F.source.layout.inner - κ + ρ.posBits + ρ.blockBits) :=
  (ρ.pack ++ ρ.position) ++ ρ.block

/-- The packing axis indexes exactly the coordinates of `ψ`. -/
theorem width (ρ : F.TracePoint q κ) :
    2 ^ F.source.layout.inner / 2 ^ κ = 2 ^ (F.source.layout.inner - κ) :=
  Nat.pow_div (Nat.le_of_succ_le (succ_le_of_two_mul_two_pow_dvd ρ.hk)) Nat.two_pos

private theorem weight_eq {n : ℕ} (v : Vector (F.TraceScalar q κ) n) (i : Fin (2 ^ n)) :
    (∏ j : Fin n, if (BitVec.ofFin i).getLsb j then (v.get j).val else 1 - (v.get j).val) =
      ((lagrangeBasis v).get i).val := by
  rw [Hachi.lagrangeBasis_get]
  simp [apply_ite]

/-- Evaluate one Lagrange basis weight using the arithmetic of the inner ring. -/
def equalityWeight {n : ℕ} (v : Vector (F.TraceScalar q κ) n) (i : Fin (2 ^ n)) :
    F.TraceScalar q κ :=
  ⟨∏ j : Fin n, if (BitVec.ofFin i).getLsb j then (v.get j).val else 1 - (v.get j).val, by
    rw [weight_eq]
    exact ((lagrangeBasis v).get i).property⟩

/-- The computed weight agrees with the scalar Lagrange basis at the same index. -/
theorem equalityWeight_eq {n : ℕ} (v : Vector (F.TraceScalar q κ) n) (i : Fin (2 ^ n)) :
    equalityWeight v i = (lagrangeBasis v).get i := Subtype.ext (weight_eq v i)

/-- Position weights for the partial, embedded into the inner ring. -/
def positionWeights :
    PolyVec (PrimePowTwoRing q F.source.layout.inner) F.source.entries :=
  fun x ↦ equalityWeight ρ.position (finCongr ρ.entries x)

/-- Block weights restricted to the stored blocks. -/
def blockWeights : PolyVec (F.TraceScalar q κ) F.source.layout.blocks :=
  fun i ↦ equalityWeight ρ.block (i.castLE ρ.blocks)

/-- Equality weights in the coordinate order of `ψ`. -/
def packWeights :
    PolyVec (F.TraceScalar q κ) (2 ^ F.source.layout.inner / 2 ^ κ) :=
  fun u ↦ equalityWeight ρ.pack (finCongr ρ.width u)

private theorem scaledTrace_eq_iff_dot (ρ : F.TracePoint q κ)
    (w : PolyVec (F.TraceScalar q κ) (2 ^ F.source.layout.inner / 2 ^ κ))
    (z : PrimePowTwoRing q F.source.layout.inner) (y : F.TraceScalar q κ) :
    scaledTrace F.source.layout.inner κ z (psi F.source.layout.inner (2 ^ κ) w) =
      (2 ^ F.source.layout.inner / 2 ^ κ) • (y : PrimePowTwoRing q F.source.layout.inner) ↔
    dot w ((psiLinearEquiv q _ κ ρ.h2 ρ.hk).symm z) = y := by
  let e := psiLinearEquiv q F.source.layout.inner κ ρ.h2 ρ.hk
  have h := traceH_psi_mul_conj_eq_iff _ κ ρ.h2 ρ.hk (e.symm z) w y
  have hz : psi F.source.layout.inner (2 ^ κ) (e.symm z) = z := e.apply_symm_apply z
  rw [scaledTrace, traceHComp_eq]
  rw [hz, ← dot_eq_sum, dot_comm] at h
  exact h

private theorem normalize (ρ : F.TracePoint q κ) (x : PrimePowTwoRing q F.source.layout.inner) :
    ((2 ^ (F.source.layout.inner - κ) : ZMod q)⁻¹).val •
      ((2 ^ F.source.layout.inner / 2 ^ κ) • x) = x := by
  let Φ := primePowTwoModulus q F.source.layout.inner
  let f : ZMod q →+* Φ.Rq :=
    (Rq.equivQuotient Φ).symm.toRingHom.comp (algebraMap (ZMod q) Φ.CyclotomicRing)
  have h := congrArg f (inv_mul_cancel₀ (pow_ne_zero (F.source.layout.inner - κ) ρ.h2))
  rw [← ZMod.natCast_zmod_val ((2 ^ (F.source.layout.inner - κ) : ZMod q)⁻¹),
    map_mul, map_natCast, map_pow, map_ofNat, map_one] at h
  rw [ρ.width, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, h, one_mul]

/-- Pair a ring element with scalar weights using the normalized trace. -/
def traceDot
    (w : PolyVec (F.TraceScalar q κ) (2 ^ F.source.layout.inner / 2 ^ κ))
    (z : PrimePowTwoRing q F.source.layout.inner) : F.TraceScalar q κ :=
  ⟨((2 ^ (F.source.layout.inner - κ) : ZMod q)⁻¹).val •
      scaledTrace F.source.layout.inner κ z (psi F.source.layout.inner (2 ^ κ) w), by
    rw [(ρ.scaledTrace_eq_iff_dot w z _).mpr rfl, ρ.normalize]
    exact Subtype.property _⟩

/-- Trace pairing computes a dot product with the coordinates of the inverse packing map. -/
theorem traceDot_eq
    (w : PolyVec (F.TraceScalar q κ) (2 ^ F.source.layout.inner / 2 ^ κ))
    (z : PrimePowTwoRing q F.source.layout.inner) :
    ρ.traceDot w z = dot w ((psiLinearEquiv q _ κ ρ.h2 ρ.hk).symm z) := by
  apply Subtype.ext
  simp only [traceDot, (ρ.scaledTrace_eq_iff_dot w z _).mpr rfl, ρ.normalize]

/-- The normalized trace against the packed equality weights. -/
def observe :
    PrimePowTwoRing q F.source.layout.inner →ₗ[F.TraceScalar q κ] F.TraceScalar q κ where
  toFun := ρ.traceDot ρ.packWeights
  map_add' x y := by simp only [traceDot_eq, map_add, dot_add_right]
  map_smul' c z := by
    simp only [traceDot_eq, map_smul]
    exact dot_scalarVecMul c _ _

/-- The functional takes the inner product of the packing weights with the unpacked values. -/
theorem observe_apply (z : PrimePowTwoRing q F.source.layout.inner) :
    ρ.observe z = ∑ u, ρ.packWeights u * (psiLinearEquiv q _ κ ρ.h2 ρ.hk).symm z u :=
  (ρ.traceDot_eq ρ.packWeights z).trans (dot_eq_sum _ _)

/-- The trace against the conjugate of the packed weights determines the observation uniquely. -/
theorem trace_eq_iff (z : PrimePowTwoRing q F.source.layout.inner) (y : F.TraceScalar q κ) :
    scaledTrace F.source.layout.inner κ z (psi F.source.layout.inner (2 ^ κ) ρ.packWeights) =
      (2 ^ F.source.layout.inner / 2 ^ κ) • (y : PrimePowTwoRing q F.source.layout.inner) ↔
    ρ.observe z = y := by
  rw [ρ.scaledTrace_eq_iff_dot, ρ.observe_apply, dot_eq_sum]

/-- Evaluation data for one group. The weights include any tensor reduction factors. -/
def evaluation (weight : PolyVec (F.TraceScalar q κ) F.source.layout.claims)
    (value : F.TraceScalar q κ) : F.Evaluation q (F.TraceScalar q κ) where
  position := ρ.positionWeights
  observe := ρ.observe
  block := ρ.blockWeights
  weight := weight
  value := value

variable (m : Fin F.source.layout.blocks →
  PolyVec (PrimePowTwoRing q F.source.layout.inner) F.source.entries)

/-- A scalar unit vector for extracting a single packing coordinate. -/
def unitWeight (u j : Fin (2 ^ F.source.layout.inner / 2 ^ κ)) : F.TraceScalar q κ :=
  ⟨if j = u then 1 else 0, by split <;> simp⟩

/-- A single trace pairing recovers the selected coordinate of the inverse packing map. -/
theorem traceDot_unitWeight (z : PrimePowTwoRing q F.source.layout.inner)
    (u : Fin (2 ^ F.source.layout.inner / 2 ^ κ)) :
    ρ.traceDot (unitWeight u) z = (psiLinearEquiv q _ κ ρ.h2 ρ.hk).symm z u := by
  have h : (unitWeight (q := q) u : _ → F.TraceScalar q κ) = Pi.single u 1 := by
    funext j
    apply Subtype.ext
    by_cases hj : j = u <;> simp [hj, unitWeight]
  rw [h, traceDot_eq, dot_eq_sum]
  simp [Pi.single_apply]

/-- Unpack the stored ring elements and extend the table by zero over absent blocks. -/
def decode :
    CMlPolynomialEval (F.TraceScalar q κ) (F.source.layout.inner - κ + ρ.posBits + ρ.blockBits) :=
  Vector.ofFn fun j ↦
    let (i, v) := (Hachi.splitEquiv (F.source.layout.inner - κ + ρ.posBits) ρ.blockBits).symm j
    if hi : i.val < F.source.layout.blocks then
      let (x, u) := (Hachi.splitEquiv (F.source.layout.inner - κ) ρ.posBits).symm v
      ρ.traceDot (unitWeight ((finCongr ρ.width).symm u))
        (m ⟨i.val, hi⟩ ((finCongr ρ.entries).symm x))
    else ⟨0, by simp⟩

/-- Reading a stored cell in block, position and packing order gives its `ψ⁻¹` coordinate. -/
theorem decode_get (i : Fin F.source.layout.blocks) (x : Fin F.source.entries)
    (u : Fin (2 ^ F.source.layout.inner / 2 ^ κ)) :
    (ρ.decode m).get (Hachi.splitEquiv _ _ (i.castLE ρ.blocks,
      Hachi.splitEquiv _ _ (finCongr ρ.entries x, finCongr ρ.width u))) =
    (psiLinearEquiv q _ κ ρ.h2 ρ.hk).symm (m i x) u := by
  simp [decode, i.isLt, traceDot_unitWeight]

/-- All coordinates of an absent block are zero. -/
theorem decode_padding (i : Fin (2 ^ ρ.blockBits))
    (j : Fin (2 ^ (F.source.layout.inner - κ + ρ.posBits)))
    (hi : F.source.layout.blocks ≤ i.val) :
    (ρ.decode m).get (Hachi.splitEquiv _ _ (i, j)) = 0 := by
  simp [decode, Nat.not_lt.mpr hi]

private theorem observe_partial
    (v : PolyVec (PrimePowTwoRing q F.source.layout.inner) F.source.entries) :
    ρ.observe (dot ρ.positionWeights v) =
    ∑ x, (lagrangeBasis ρ.position).get (finCongr ρ.entries x) * ρ.observe (v x) := by
  rw [dot_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  unfold positionWeights
  rw [equalityWeight_eq]
  exact ρ.observe.map_smul ((lagrangeBasis ρ.position).get (finCongr ρ.entries x)) (v x)

private theorem sum_split {R : Type} [AddCommMonoid R] {l h : ℕ}
    (f : Fin (2 ^ (l + h)) → R) :
    ∑ j, f j = ∑ i, ∑ v, f (Hachi.splitEquiv l h (i, v)) := by
  rw [← Equiv.sum_comp (Hachi.splitEquiv l h) f, Fintype.sum_prod_type]

/-- Block-weighted observations evaluate one decoded table at the split point. -/
theorem row_eq_eval :
    dot ρ.blockWeights (fun i ↦ ρ.observe (dot ρ.positionWeights (m i))) =
      (ρ.decode m).eval ρ.point := by
  rw [dot_eq_sum, Hachi.evalEval_eq_sum, sum_split]
  refine Fintype.sum_of_injective _ (Fin.castLE_injective ρ.blocks) _ _ ?_ ?_
  · intro i hi
    have absent : F.source.layout.blocks ≤ i.val :=
      Nat.le_of_not_gt fun h ↦ hi ⟨⟨i.val, h⟩, rfl⟩
    simp [decode_padding ρ m i _ absent]
  intro i
  rw [observe_partial, Finset.mul_sum, sum_split]
  refine Fintype.sum_equiv (finCongr ρ.entries) _ _ fun x ↦ ?_
  rw [observe_apply, Finset.mul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (finCongr ρ.width) _ _ fun u ↦ ?_
  rw [decode_get, point, Hachi.lagrangeBasis_split, Hachi.lagrangeBasis_split]
  simp only [blockWeights, packWeights, equalityWeight_eq]
  ac_rfl

/-- For every target, the scalar row on the full-ring partials batches the evaluations of the
decoded tables. Computing the row is independent of the supplied target. -/
theorem scalar_eq (weight : PolyVec (F.TraceScalar q κ) F.source.layout.claims)
    (value : F.TraceScalar q κ)
    (message : Fin F.source.layout.claims → Fin F.source.layout.blocks →
      PolyVec (PrimePowTwoRing q F.source.layout.inner) F.source.entries) :
    (ρ.evaluation weight value).scalar (fun p i ↦ dot ρ.positionWeights (message p i)) =
      dot weight (fun p ↦ (ρ.decode (message p)).eval ρ.point) := by
  simp_rw [← ρ.row_eq_eval]
  rfl

end TracePoint

/-- The weighted evaluations of the decoded source messages attain the reduced target. -/
theorem Opening.Weak.trace_eq {x : F.Opening q} {st : F.Commitments q}
    {ρ : F.TracePoint q κ} {weight : PolyVec (F.TraceScalar q κ) F.source.layout.claims}
    {value : F.TraceScalar q κ} {r β : ℕ} (h : x.Weak st (ρ.evaluation weight value) r β) :
    dot weight (fun p ↦ (ρ.decode (x.src.message p)).eval ρ.point) = value :=
  (ρ.scalar_eq weight value x.src.message).symm.trans h.scalar_eq

/-- For given commitments and digits, the trace route checks authentication, the full-ring
partials and one weighted evaluation at the common point. -/
theorem Opening.weak_iff_trace (x : F.Opening q) (st : F.Commitments q)
    (ρ : F.TracePoint q κ) (weight : PolyVec (F.TraceScalar q κ) F.source.layout.claims)
    (value : F.TraceScalar q κ) (r β : ℕ) :
    x.Weak st (ρ.evaluation weight value) r β ↔
      x.Authenticates st r β ∧
      (∀ p i, x.evaluation p i = dot ρ.positionWeights (x.src.message p i)) ∧
      dot weight (fun p ↦ (ρ.decode (x.src.message p)).eval ρ.point) = value := by
  constructor
  · exact fun h ↦ ⟨h.toAuthenticates, h.partials, h.trace_eq⟩
  · rintro ⟨ha, hp, hv⟩
    refine ⟨ha, hp, ?_⟩
    rw [show x.evaluation = _ from funext fun p ↦ funext (hp p)]
    exact (ρ.scalar_eq weight value x.src.message).trans hv

end Akita.FoldShape
