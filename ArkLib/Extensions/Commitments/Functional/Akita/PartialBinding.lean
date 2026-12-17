/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (be032f7c220f59bf2f39cca2a7b83b71dac1b531).
-/
module

public import ArkLib.Commitments.Functional.Hachi.RingSwitch.Reduction
public import ArkLib.Data.Lattices.CyclotomicRing.PowTwo
public import ArkLib.Extensions.Data.Lattices.CyclotomicRing.SharedSetup
public import ArkLib.Extensions.ProofSystem.RingSwitching.Lift.MixedDegree
public import ArkLib.Extensions.ProofSystem.VanishingCheck.DigitRange

/-!
# Collisions for Akita's uncompressed partial-evaluation commitment

In [DBKVBGLZT26], §5, equation (70), the unsliced matrix $D$ commits to the digits of
all partial evaluations. When the compression depth is zero, the public payload is
the target $v$. Two distinct digit vectors that pass the checks for this same target
yield a nonzero kernel vector. Its coefficient infinity norm is at most $b^\star-1$,
the diameter for $D$ in Table 3.

The caller supplies the coefficient locations, the two fixed openings and enough
accepting evaluations of §6.1 (80) and §7.3 (116) for interpolation. The result proves
the success condition of Lemma 10.20 for one setup and tag. Extracting the openings
from a transcript and bounding a finder's success probability are separate steps.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
    Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial
    Commitment Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

open ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus
open ArkLib.Lattices.Ajtai.InnerOuter
  (cyclotomicPresentation cyclotomicPresentation_modulus_natDegree isPresentation_cyclotomic)
open RingSwitching.Lift VanishingCheck.DigitRange

namespace Akita

/-- The partial-evaluation digits and one fixed quotient of degree below $2^k$ per row. -/
abbrev PartialOpening (q k rows cols : ℕ) [Fact (Nat.Prime q)] :=
  LiftedWitness (ZMod q) (PrimePowTwoRing q k) (2 ^ k) cols rows

variable {q k rows cols μ d : ℕ} [Fact (Nat.Prime q)] {E : Type} [Field E]

/-- The checks for one opening, with a common degree bound `d` across ring blocks.
The location map identifies each coefficient with an entry of the range-check table. -/
structure PartialChecks (φ : ZMod q →+* E) (b : Base) (d : ℕ)
    (loc : Fin cols → Fin (2 ^ k) → Fin μ → Fin 2)
    (D : PolyMatrix (PrimePowTwoRing q k) rows cols) (v : PolyVec (PrimePowTwoRing q k) rows)
    (w : PartialOpening q k rows cols) : Prop where
  /-- All lifted rows pass at the same $2d$ distinct points. -/
  lift : ∃ A : Fin (2 * d) → E, Function.Injective A ∧ ∀ j,
    checkAt (cyclotomicPresentation (powTwoCyclotomic k)) φ Prod.fst Prod.snd
      (fun _ ↦ True) (D, v) (A j) w
  /-- The range sum vanishes on a binary tree with distinct siblings. -/
  digits : ∃ (table : (Fin μ → Fin 2) → ZMod q) (tree : NestedEvaluationTree E μ (fun _ ↦ 2)),
    (∀ j l, (w.z j).1.coeff l.val = table (loc j l)) ∧
      tree.IsDistinct ∧ tree.Vanishes (rangeSum b (φ ∘ table))

variable {φ : ZMod q →+* E} {b : Base} {loc : Fin cols → Fin (2 ^ k) → Fin μ → Fin 2}
    {D : PolyMatrix (PrimePowTwoRing q k) rows cols} {v : PolyVec (PrimePowTwoRing q k) rows}
    {w : PartialOpening q k rows cols}

/-- A false matrix equation would have fewer than $2d$ passing points. -/
theorem PartialChecks.mulVec_eq (h : PartialChecks φ b d loc D v w) (hd : 2 ^ k ≤ d) :
    D *ᵥ w.z = v := by
  obtain ⟨A, hA, ha⟩ := h.lift
  let points := Finset.univ.map (⟨A, hA⟩ : Fin (2 * d) ↪ E)
  let := isPresentation_cyclotomic (primePowTwoModulus q k)
    (by rw [primePowTwoModulus_natDegree]; positivity)
  have deg := (cyclotomicPresentation_modulus_natDegree (primePowTwoModulus q k)).trans
    (primePowTwoModulus_natDegree q k)
  by_contra hne
  have hc := card_checkAt_le_of_mulVec_ne (t := points) (w := w) (getM := Prod.fst)
    (getY := Prod.snd) (sideCond := fun _ ↦ True) (s := (D, v)) φ.injective deg
    (by
      intro a ha'
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ha'
      exact ha j) hne
  simp [points] at hc
  have : 0 < 2 ^ k := by positivity
  omega

/-- Each coefficient has an integer representative in the half-open balanced alphabet.
The representative need not be unique in small characteristic. -/
theorem PartialChecks.coeff_mem (h : PartialChecks φ b d loc D v w)
    (j : Fin cols) (l : Fin (2 ^ k)) :
    ∃ z : ℤ, (z : ZMod q) = (w.z j).1.coeff l.val ∧
      -(↑(b.size / 2) : ℤ) ≤ z ∧ z < (↑(b.size / 2) : ℤ) := by
  obtain ⟨table, tree, hloc, ht, hv⟩ := h.digits
  rw [hloc]
  obtain ⟨a, ha, ha' | ha'⟩ := balanced_of_vanishes b (φ ∘ table) tree ht hv (loc j l)
  · refine ⟨a, φ.injective ?_, by omega, by omega⟩
    simpa using ha'.symm
  · refine ⟨-(↑a + 1), φ.injective ?_, by omega, by omega⟩
    simpa using ha'.symm

/-- Openings with distinct digit vectors for the same uncompressed payload solve the
selected Module-SIS instance. Other tags may use different rings and shortness tests. -/
theorem successTag_of_partial_collision {ι Setup : Type} {Tail : ι → Type}
    {α n m : ι → ℕ} (view : ∀ i, Setup ≃ PolyMatrix (PrimePowTwoRing q (α i)) (n i) (m i) × Tail i)
    (isShort : ∀ i, PolyVec (PrimePowTwoRing q (α i)) (m i) → Bool) (s : Setup) (i : ι)
    {loc : Fin (m i) → Fin (2 ^ α i) → Fin μ → Fin 2}
    {v : PolyVec (PrimePowTwoRing q (α i)) (n i)} {x y : PartialOpening q (α i) (n i) (m i)}
    (hshort : isShort i = fun z ↦ decide (vecLInftyNorm _ z ≤ b.size - 1))
    (hd : 2 ^ α i ≤ d) (hx : PartialChecks φ b d loc (view i s).1 v x)
    (hy : PartialChecks φ b d loc (view i s).1 v y) (hne : x.z ≠ y.z) :
    SharedSetup.successTag view isShort s (some ⟨i, x.z - y.z⟩) = some i := by
  have kernel : (view i s).1 *ᵥ (x.z - y.z) = 0 := by
    rw [matVecMul_sub, hx.mulVec_eq hd, hy.mulVec_eq hd, sub_self]
  have short : vecLInftyNorm _ (x.z - y.z) ≤ b.size - 1 := by
    refine Finset.sup_le (fun j _ ↦ Finset.sup_le (fun l hl ↦ ?_))
    rw [Finset.mem_range, primePowTwoModulus_natDegree] at hl
    obtain ⟨u, hu, hu₁, hu₂⟩ := hx.coeff_mem j ⟨l, hl⟩
    obtain ⟨v, hv, hv₁, hv₂⟩ := hy.coeff_mem j ⟨l, hl⟩
    simp only [Pi.sub_apply, Rq.sub_val, CompPoly.CPolynomial.coeff_sub]
    refine (valMinAbs_natAbs_le (u - v) (by rw [Int.cast_sub, hu, hv])).trans ?_
    omega
  simp [SharedSetup.successTag, ModuleSIS.relation, hshort, sub_ne_zero.mpr hne, short, kernel]

end Akita
