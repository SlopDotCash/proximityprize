/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (c58c040c3d40a1dc3fd637c6a05e60adef321906).
-/
module

public import ArkLib.Extensions.Commitments.Functional.Akita.Slicing
public import ArkLib.Commitments.Functional.Hachi.Gadget.Core
public import ArkLib.Data.Lattices.CyclotomicRing.NormBounds.MicciancioYoung
public import ArkLib.Data.Lattices.ModuleSIS
public import ArkLib.Extensions.ProofSystem.VanishingCheck.DigitRange

/-!
# Source binding for sliced Akita commitments

At compression depth zero in [DBKVBGLZT26], the payload is the stack of outer images
in (45). The source projection contains the blocks and the inner digits. The unit
factors that certify their size can vary between openings.

We use Definition 10.21 on the full grid of recomposed ring blocks, before any fixed
decoder. The binding argument also applies after decoding. We take the two matrices
as inputs, with no independence assumption. We prove the coefficient infinity case
of Lemma 10.23 and Corollary 10.25 for a common layout and certified alphabet.
The two certificates can have different bounds. Schedules, compression and the
partial-evaluation commitment are outside this result.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
    Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial
    Commitment Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

open ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus VanishingCheck.DigitRange

namespace Akita

variable {q k rows cols κ κ' β β' : ℕ} [Fact (Nat.Prime q)]

/-- Test the coefficient infinity norm of a candidate kernel vector. -/
def within (r : ℕ) (z : PolyVec (PrimePowTwoRing q k) cols) : Bool :=
  decide (vecLInftyNorm _ z ≤ r)

/-- Two balanced field digits have centered difference at most the alphabet diameter.
This also holds when several digits map to the same field element. -/
theorem balanced_sub_le {b : Base} {x y : ZMod q} (hx : Balanced b x) (hy : Balanced b y) :
    (x - y).valMinAbs.natAbs ≤ b.size - 1 := by
  have lift {a : ZMod q} (ha : Balanced b a) :
      ∃ m : ℤ, (m : ZMod q) = a ∧ -(↑(b.size / 2) : ℤ) ≤ m ∧ m < (↑(b.size / 2) : ℤ) := by
    obtain ⟨j, hj, rfl | rfl⟩ := ha
    · exact ⟨j, by simp, by omega, by omega⟩
    · exact ⟨-(↑j + 1), by simp, by omega, by omega⟩
  obtain ⟨u, hu, hu₁, hu₂⟩ := lift hx
  obtain ⟨v, hv, hv₁, hv₂⟩ := lift hy
  exact (valMinAbs_natAbs_le (u - v) (by rw [Int.cast_sub, hu, hv])).trans (by omega)

/-- A differing pair of equal-image vectors gives a solution whenever the coefficient
differences have centered magnitude at most the chosen radius. -/
theorem relation_of_digit_diff {r : ℕ} (B : PolyMatrix (PrimePowTwoRing q k) rows cols)
    {u v : PolyVec (PrimePowTwoRing q k) cols} (he : B *ᵥ u = B *ᵥ v) (hne : u ≠ v)
    (hs : ∀ j, ∀ l : Fin (2 ^ k),
      ((u j).1.coeff l.val - (v j).1.coeff l.val).valMinAbs.natAbs ≤ r) :
    ModuleSIS.relation _ (within r) B (u - v) = true := by
  have hz : B *ᵥ (u - v) = 0 := by rw [matVecMul_sub, he, sub_self]
  have short : vecLInftyNorm _ (u - v) ≤ r := by
    refine Finset.sup_le fun j _ ↦ Finset.sup_le fun l hl ↦ ?_
    rw [Finset.mem_range, primePowTwoModulus_natDegree] at hl
    simp only [Pi.sub_apply, Rq.sub_val, CompPoly.CPolynomial.coeff_sub]
    exact hs j ⟨l, hl⟩
  simp [ModuleSIS.relation, within, sub_ne_zero.mpr hne, hz, short]

/-- Multiply each certified source by the other unit. This preserves a nonzero
difference and bounds its norm even when the two certificates have different sizes. -/
theorem relation_of_source_diff (A : PolyMatrix (PrimePowTwoRing q k) rows cols)
    {s s' : PolyVec (PrimePowTwoRing q k) cols} {c c' : PrimePowTwoRing q k}
    (hA : A *ᵥ s = A *ᵥ s') (hne : s ≠ s') (hu : IsUnit c) (hu' : IsUnit c')
    (hc : Rq.l1Norm _ c ≤ κ) (hc' : Rq.l1Norm _ c' ≤ κ')
    (hr : vecLInftyNorm _ (c •ᵥ s) ≤ β) (hr' : vecLInftyNorm _ (c' •ᵥ s') ≤ β') :
    ModuleSIS.relation _ (within (κ' * β + κ * β')) A
      ((c' * c) •ᵥ s - (c * c') •ᵥ s') = true := by
  have nz := sub_ne_zero.mpr (scalarVecMul_mul_ne_of_ne hu' hu hne)
  have hz : A *ᵥ ((c' * c) •ᵥ s - (c * c') •ᵥ s') = 0 := by
    rw [matVecMul_sub]
    exact sub_eq_zero.mpr (matVecMul_scalarVecMul_mul_eq_of_eq A c' c hA)
  have short : vecLInftyNorm _ ((c' * c) •ᵥ s - (c * c') •ᵥ s') ≤ κ' * β + κ * β' := by
    have mul := powTwoCyclotomic_hasMulLInftyBound (q := q) k
    have hl := vecLInftyNorm_scalarVecMul_le _ mul c' _ hc' hr
    have hh := vecLInftyNorm_scalarVecMul_le _ mul c _ hc hr'
    refine Finset.sup_le fun i _ ↦ ?_
    simp only [Pi.sub_apply, scalarVecMul_apply, mul_assoc]
    exact (Rq.lInftyNorm_sub_le _ _ _).trans (Nat.add_le_add
      (Rq.lInftyNorm_le_of_vecLInftyNorm_le _ hl i)
      (Rq.lInftyNorm_le_of_vecLInftyNorm_le _ hh i))
  simp [ModuleSIS.relation, within, nz, hz, short]

/-- Dimensions and bases fixed when committing, independent of the opening point. -/
structure SourceShape where
  /-- Slices and the two ring degrees. -/
  layout : SliceLayout
  /-- Reconstructed entries in each source block. -/
  entries : ℕ
  /-- Digits per source entry, one for the identity encoding. -/
  depth : ℕ
  /-- Source recomposition radix. -/
  base : ℕ
  /-- Inner image recomposition radix. -/
  radix : ℕ
  /-- Alphabet certified for the inner digits, possibly wider than the radix. -/
  alphabet : Base
  /-- Rows of the single outer matrix. -/
  outerRows : ℕ

namespace SourceShape

variable (S : SourceShape) (q : ℕ) [Fact (Nat.Prime q)]

/-- One matrix per tier. A shared setup may provide both. -/
structure Key where
  /-- Inner commitment to each block. -/
  A : PolyMatrix (PrimePowTwoRing q S.layout.inner) S.layout.rows (S.entries * S.depth)
  /-- Outer commitment applied once per slice. -/
  B : PolyMatrix (PrimePowTwoRing q S.layout.outer) S.outerRows S.layout.width

/-- The uncompressed stack in slice order. -/
abbrev Payload := Fin S.layout.slices → PolyVec (PrimePowTwoRing q S.layout.outer) S.outerRows

/-- The source projection excludes the opening point and the certificate factors. -/
structure Source where
  /-- Source vectors in polynomial and block order. -/
  blocks : Fin S.layout.claims → Fin S.layout.blocks →
    PolyVec (PrimePowTwoRing q S.layout.inner) (S.entries * S.depth)
  /-- Gadget digits of the inner commitments. -/
  digits : S.layout.Digits q

/-- One factor in the inner ring per polynomial and block. -/
abbrev Factors := Fin S.layout.claims → Fin S.layout.blocks → PrimePowTwoRing q S.layout.inner

variable {S q}

/-- Reconstruct all entries, including any padding in the final stored block. -/
def Source.message (x : S.Source q) (p : Fin S.layout.claims) (i : Fin S.layout.blocks) :
    PolyVec (PrimePowTwoRing q S.layout.inner) S.entries :=
  Ajtai.gadgetMul _ (S.base : ZMod q) (x.blocks p i)

/-- Compute the uncompressed commitment from the inner digits. -/
def Key.commit (key : S.Key q) (d : S.layout.Digits q) : S.Payload q :=
  fun s ↦ key.B *ᵥ S.layout.input d s

/-- Algebraic decommitment to the message derived by recomposition. This condition
alone imposes no size bound on the source blocks. -/
structure Source.Opens (x : S.Source q) (key : S.Key q) (u : S.Payload q) : Prop where
  /-- Each inner image reconstructs from its digits. -/
  inner : ∀ p i, key.A *ᵥ x.blocks p i = Ajtai.gadgetMul _ (S.radix : ZMod q) (x.digits p i)
  /-- The slices give exactly the published payload. -/
  outer : key.commit x.digits = u
  /-- The digit bound uses the certified base. -/
  balanced : ∀ p i j, ∀ l : Fin (2 ^ S.layout.inner),
    Balanced S.alphabet ((x.digits p i j).1.coeff l.val)

/-- A coefficient certificate for each source block at one opening profile. -/
structure Source.Certified (x : S.Source q) (c : S.Factors q) (κ β : ℕ) : Prop where
  /-- Multiplication by each factor preserves inequality. -/
  unit : ∀ p i, IsUnit (c p i)
  /-- Bound on each factor. -/
  factor : ∀ p i, Rq.l1Norm _ (c p i) ≤ κ
  /-- Bound on each scaled source. -/
  scaled : ∀ p i, vecLInftyNorm _ (c p i •ᵥ x.blocks p i) ≤ β

variable (S q)

/-- A candidate for the inner or outer matrix, respectively. -/
abbrev Candidate :=
  PolyVec (PrimePowTwoRing q S.layout.inner) (S.entries * S.depth) ⊕
    PolyVec (PrimePowTwoRing q S.layout.outer) S.layout.width

variable {S q}

/-- Check the candidate against its matrix with the inner radius or the certified diameter. -/
def Key.accepts (key : S.Key q) (r : ℕ) : S.Candidate q → Bool
  | .inl z => ModuleSIS.relation _ (within r) key.A z
  | .inr z => ModuleSIS.relation _ (within (S.alphabet.size - 1)) key.B z

/-- Search the slices first. If they agree, compare source blocks in polynomial order.
Changing only the factors does not produce a candidate. -/
def collision (x y : S.Source q) (c d : S.Factors q) : Option (S.Candidate q) :=
  if h : ∃ s, S.layout.input x.digits s ≠ S.layout.input y.digits s then
    let s := Fin.find _ h
    some (.inr (S.layout.input x.digits s - S.layout.input y.digits s))
  else if g : ∃ p i, x.blocks p i ≠ y.blocks p i then
    let p := Fin.find _ g
    let i := Fin.find _ (Fin.find_spec g)
    some (.inl ((d p i * c p i) •ᵥ x.blocks p i - (c p i * d p i) •ᵥ y.blocks p i))
  else none

variable {x y : S.Source q} {c d : S.Factors q} {key : S.Key q} {u : S.Payload q}

/-- Two openings with different inputs to the same slice solve the outer instance. -/
theorem Source.Opens.outer_relation (hx : x.Opens key u) (hy : y.Opens key u)
    {s : Fin S.layout.slices} (hne : S.layout.input x.digits s ≠ S.layout.input y.digits s) :
    ModuleSIS.relation _ (within (S.alphabet.size - 1)) key.B
      (S.layout.input x.digits s - S.layout.input y.digits s) = true := by
  refine relation_of_digit_diff key.B (congrFun (hx.outer.trans hy.outer.symm) s) hne ?_
  intro j l
  rcases S.layout.input_coeff (q := q) s j l with h | ⟨p, i, t, k, h⟩
  · simp [h]
  · rw [h, h]
    exact balanced_sub_le (hx.balanced p i t k) (hy.balanced p i t k)

/-- For two certified openings of one payload, distinct source projections give
a valid candidate. The inner radius combines the two profiles in opposite order. -/
theorem accepts_collision (hx : x.Opens key u) (hy : y.Opens key u)
    (hc : x.Certified c κ β) (hd : y.Certified d κ' β') (hne : x ≠ y) :
    (collision x y c d).any (key.accepts (κ' * β + κ * β')) = true := by
  unfold collision
  split
  next h => exact hx.outer_relation hy (Fin.find_spec h)
  next h =>
    have digits : x.digits = y.digits :=
      S.layout.input_injective (funext fun s ↦ not_ne_iff.mp fun ne ↦ h ⟨s, ne⟩)
    split
    next g =>
      let p := Fin.find _ g
      let i := Fin.find _ (Fin.find_spec g)
      have he : key.A *ᵥ x.blocks p i = key.A *ᵥ y.blocks p i := by
        rw [hx.inner, hy.inner, digits]
      exact relation_of_source_diff key.A he (Fin.find_spec (Fin.find_spec g))
        (hc.unit p i) (hd.unit p i) (hc.factor p i) (hd.factor p i)
        (hc.scaled p i) (hd.scaled p i)
    next g =>
      have blocks : x.blocks = y.blocks :=
        funext fun p ↦ funext fun i ↦ not_ne_iff.mp fun ne ↦ g ⟨p, i, ne⟩
      exact (hne (by cases x; cases y; congr)).elim

/-- Two different decoded tables for the same payload yield a solution, for any
fixed decoder of the recomposed block grid. The decoder need not be injective. -/
theorem accepts_collision_of_decode_ne {T : Type}
    (decode : (Fin S.layout.claims → Fin S.layout.blocks →
      PolyVec (PrimePowTwoRing q S.layout.inner) S.entries) → T)
    (hx : x.Opens key u) (hy : y.Opens key u)
    (hc : x.Certified c κ β) (hd : y.Certified d κ' β')
    (hne : decode x.message ≠ decode y.message) :
    (collision x y c d).any (key.accepts (κ' * β + κ * β')) = true :=
  accepts_collision hx hy hc hd fun h ↦ hne (h ▸ rfl)

end SourceShape
end Akita
