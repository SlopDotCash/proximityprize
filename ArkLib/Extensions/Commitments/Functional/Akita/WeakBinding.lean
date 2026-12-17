/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (c58c040c3d40a1dc3fd637c6a05e60adef321906).
-/
module

public import ArkLib.Extensions.Commitments.Functional.Akita.SourceBinding
public import ArkLib.Extensions.Data.Lattices.CyclotomicRing.SharedSetup

/-!
# Weak binding for one uncompressed Akita fold

We specialize Definition 10.22 of [DBKVBGLZT26] to one group on the evaluation-trace
route with coefficient bounds. Each claim can span several blocks. The caller supplies
the position weights in the inner ring, the scalar functional and the batching data.
The relation enforces the partials (66) and the scalar equation (101) without
deriving those public maps. The unsliced matrix uses the digit order of (68)–(70).

The reduction in Lemma 10.23 needs only the two commitments and the certificates.
It tries the unsliced partial commitment first, then the sliced source commitment.
Only a change to blocks or digits counts. The result is a tagged Module-SIS solution,
with the profile bound derived from (174) for the inner matrix and the certified
diameter for the other two.
The shared-setup theorem uses the success test of Lemma 10.20 at a fixed setup.
This file neither constructs accepting transcripts nor estimates their probability.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
    Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial
    Commitment Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

open ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus VanishingCheck.DigitRange

namespace Akita

variable {q k rows cols : ℕ} [Fact (Nat.Prime q)]

/-- The uncompressed opening row and the certified alphabet for every partial digit. -/
structure PartialOpens (b : Base) (D : PolyMatrix (PrimePowTwoRing q k) rows cols)
    (v : PolyVec (PrimePowTwoRing q k) rows) (z : PolyVec (PrimePowTwoRing q k) cols) : Prop where
  /-- The digits commit to the public payload. -/
  mulVec_eq : D *ᵥ z = v
  /-- Each coefficient belongs to the field image of the balanced alphabet. -/
  balanced : ∀ j, ∀ l : Fin (2 ^ k), Balanced b ((z j).1.coeff l.val)

/-- Distinct digit vectors opening one payload give a nonzero kernel vector
with coefficient infinity norm at most the certified alphabet diameter. -/
theorem PartialOpens.relation {b : Base} {D : PolyMatrix (PrimePowTwoRing q k) rows cols}
    {v : PolyVec (PrimePowTwoRing q k) rows} {x y : PolyVec (PrimePowTwoRing q k) cols}
    (hx : PartialOpens b D v x) (hy : PartialOpens b D v y) (hne : x ≠ y) :
    ModuleSIS.relation _ (within (b.size - 1)) D (x - y) = true :=
  relation_of_digit_diff D (hx.mulVec_eq.trans hy.mulVec_eq.symm) hne fun j l ↦
    balanced_sub_le (hx.balanced j l) (hy.balanced j l)

/-- The opening matrix may use a smaller ring than the inner matrix. -/
structure FoldShape where
  /-- Frozen source dimensions and alphabets. -/
  source : SourceShape
  /-- Base-two logarithm of the ring degree for the partial commitment. -/
  degree : ℕ
  /-- Number of rows of the partial commitment. -/
  rank : ℕ
  /-- A full inner-ring partial splits into whole native subcolumns. -/
  le : degree ≤ source.layout.inner

namespace FoldShape

/-- The view of the shared setup challenged by a collision. -/
inductive Tag
  | inner
  | outer
  | opening
  deriving DecidableEq

instance : Fintype Tag where
  elems := {.inner, .outer, .opening}
  complete t := by cases t <;> simp

variable (F : FoldShape)

/-- Native ring exponent of each matrix. -/
def exponent : Tag → ℕ
  | .inner => F.source.layout.inner
  | .outer => F.source.layout.outer
  | .opening => F.degree

/-- Number of rows in each view. -/
def height : Tag → ℕ
  | .inner => F.source.layout.rows
  | .outer => F.source.outerRows
  | .opening => F.rank

/-- Number of native ring elements that encode one partial before decomposition. -/
def chunks : ℕ := 2 ^ (F.source.layout.inner - F.degree)

/-- Width of each view. The opening matrix spans all claims in the group. -/
def width : Tag → ℕ
  | .inner => F.source.entries * F.source.depth
  | .outer => F.source.layout.width
  | .opening => F.source.layout.claims * F.source.layout.blocks *
      (F.chunks * F.source.layout.digits)

variable (q : ℕ) [Fact (Nat.Prime q)]

/-- Public matrices and the two commitment payloads. -/
structure Commitments where
  /-- Each matrix has the dimensions of its own tag. -/
  matrix : ∀ t, PolyMatrix (PrimePowTwoRing q (F.exponent t)) (F.height t) (F.width t)
  /-- Stack of outer images. -/
  u : F.source.Payload q
  /-- Image of all partial digits. -/
  v : PolyVec (PrimePowTwoRing q F.degree) F.rank

/-- A witness for one group, with a separate unit factor per source block. -/
structure Opening where
  /-- Source blocks and the inner digits. -/
  src : F.source.Source q
  /-- Certificate factors in the inner ring. -/
  factors : F.source.Factors q
  /-- Digits in claim, block, native subcolumn and digit order. -/
  digits : PolyVec (PrimePowTwoRing q F.degree) (F.width .opening)

/-- Fixed evaluation data. The binding argument works for any scalar functional
and weights, including those obtained from a trace-packing reduction. -/
structure Evaluation (E : Type) where
  /-- Within-block weights after embedding into the inner ring. -/
  position : PolyVec (PrimePowTwoRing q F.source.layout.inner) F.source.entries
  /-- Scalar observation of a partial. -/
  observe : PrimePowTwoRing q F.source.layout.inner → E
  /-- Block weights. -/
  block : Fin F.source.layout.blocks → E
  /-- Batching weights across claims, including the tensor reduction factor. -/
  weight : Fin F.source.layout.claims → E
  /-- Reduced scalar target. -/
  value : E

variable {F q}

/-- The source key uses two of the three views of the setup. -/
def Commitments.key (st : F.Commitments q) : F.source.Key q :=
  ⟨st.matrix .inner, st.matrix .outer⟩

/-- The commitment and certificate conditions that suffice for a collision. -/
structure Opening.Authenticates (x : F.Opening q) (st : F.Commitments q) (κ β : ℕ) : Prop where
  /-- Source equations and inner alphabet. -/
  source : x.src.Opens st.key st.u
  /-- Unit factors and scaled source bounds. -/
  certificate : x.src.Certified x.factors κ β
  /-- Opening equation and partial alphabet. -/
  opening : PartialOpens F.source.alphabet (st.matrix .opening) st.v x.digits

/-- Consecutive native subcolumns fill one inner-ring partial. -/
def coordinate (F : FoldShape) :
    Fin F.chunks × Fin (2 ^ F.degree) ≃ Fin (2 ^ F.source.layout.inner) :=
  finProdFinEquiv.trans (finCongr (by rw [chunks, ← pow_add, Nat.sub_add_cancel F.le]))

/-- Recompose the digits of each native subcolumn, then concatenate their
coefficients to recover a full inner-ring partial. -/
def Opening.evaluation (x : F.Opening q)
    (p : Fin F.source.layout.claims) (i : Fin F.source.layout.blocks) :
    PrimePowTwoRing q F.source.layout.inner :=
  let native : PolyVec (PrimePowTwoRing q F.degree) F.chunks :=
    Ajtai.gadgetMul (primePowTwoModulus q F.degree) (F.source.radix : ZMod q)
      (digits := F.source.layout.digits) fun j ↦
        x.digits (finProdFinEquiv (finProdFinEquiv (p, i), j))
  (Rq.powTwoCoeffEquiv F.source.layout.inner).symm fun j ↦
    let (t, l) := F.coordinate.symm j
    (native t).1.coeff l.val

/-- Read one coefficient of the partial as a weighted sum of the digits at the
same subcolumn. The digit changes fastest within the block. -/
theorem Opening.evaluation_coeff (x : F.Opening q)
    (p : Fin F.source.layout.claims) (i : Fin F.source.layout.blocks)
    (t : Fin F.chunks) (l : Fin (2 ^ F.degree)) :
    (x.evaluation p i).1.coeff (F.coordinate (t, l)).val =
      (∑ e : Fin F.source.layout.digits,
        Rq.constRq (primePowTwoModulus q F.degree) ((F.source.radix : ZMod q) ^ e.val) *
          x.digits (finProdFinEquiv (finProdFinEquiv (p, i), finProdFinEquiv (t, e)))).1.coeff
        l.val := by
  change Rq.powTwoCoeffEquiv F.source.layout.inner (x.evaluation p i) (F.coordinate (t, l)) = _
  simp only [evaluation, Equiv.apply_symm_apply, Equiv.symm_apply_apply, Ajtai.gadgetMul_apply]

variable {E : Type} [Mul E] [Add E] [Zero E]

/-- Apply the public functional and batch the resulting scalars. -/
def Evaluation.scalar (ev : F.Evaluation q E)
    (e : Fin F.source.layout.claims → Fin F.source.layout.blocks →
      PrimePowTwoRing q F.source.layout.inner) : E :=
  dot ev.weight fun p ↦ dot ev.block fun i ↦ ev.observe (e p i)

/-- Weak opening on the trace route, including the partial and scalar equations. -/
structure Opening.Weak (x : F.Opening q) (st : F.Commitments q)
    (ev : F.Evaluation q E) (κ β : ℕ) : Prop extends x.Authenticates st κ β where
  /-- Each partial contracts the corresponding recomposed source block. -/
  partials : ∀ p i, x.evaluation p i = dot ev.position (x.src.message p i)
  /-- The scalar row attains the reduced public target. -/
  scalar : ev.scalar x.evaluation = ev.value

/-- The scalar target is forced by the source, independent of the partial digits. -/
theorem Opening.Weak.scalar_eq {x : F.Opening q} {st : F.Commitments q}
    {ev : F.Evaluation q E} {κ β : ℕ} (h : x.Weak st ev κ β) :
    ev.scalar (fun p i ↦ dot ev.position (x.src.message p i)) = ev.value := by
  rw [← h.scalar, show x.evaluation = _ from funext fun p ↦ funext (h.partials p)]

/-- The opening and outer rows use the alphabet diameter. The caller supplies
the source radius from the two coefficient profiles. -/
def short (F : FoldShape) {q : ℕ} [Fact (Nat.Prime q)] (r : ℕ) (t : Tag) :
    PolyVec (PrimePowTwoRing q (F.exponent t)) (F.width t) → Bool :=
  within (if t = .inner then r else F.source.alphabet.size - 1)

/-- Report a difference of partial digits first. Otherwise use the source finder. -/
def collision (x y : F.Opening q) : SharedSetup.Output (ZMod q) F.exponent F.width :=
  if x.digits = y.digits then
    (SourceShape.collision x.src y.src x.factors y.factors).map fun
      | .inl z => ⟨.inner, z⟩
      | .inr z => ⟨.outer, z⟩
  else some ⟨.opening, x.digits - y.digits⟩

variable {x y : F.Opening q} {st : F.Commitments q} {κ β κ' β' : ℕ}

/-- Different source projections or different partial digits give a solution
for the selected matrix. The partial and scalar equations are unnecessary here. -/
theorem accepts_collision (hx : x.Authenticates st κ β) (hy : y.Authenticates st κ' β')
    (hne : x.src ≠ y.src ∨ x.digits ≠ y.digits) :
    (collision x y).any (fun w ↦ ModuleSIS.relation _ (F.short (κ' * β + κ * β') w.1)
      (st.matrix w.1) w.2) = true := by
  unfold collision
  split
  next same =>
    have h := SourceShape.accepts_collision hx.source hy.source hx.certificate hy.certificate
      (hne.resolve_right (not_not.mpr same))
    cases hfind : SourceShape.collision x.src y.src x.factors y.factors with
    | none => simp [hfind] at h
    | some sol =>
      rw [hfind] at h
      cases sol <;> exact h
  next diff => exact hx.opening.relation hy.opening diff

/-- Weak openings with a semantic difference solve one view of the common setup.
The view equations connect the public matrices to this particular setup.
We state this corollary for the full weak relation so callers can use it directly.
Only the authenticated projections enter the proof. -/
theorem successTag_of_weak {Setup : Type} {Tail : Tag → Type}
    (view : ∀ t, Setup ≃ PolyMatrix (PrimePowTwoRing q (F.exponent t))
      (F.height t) (F.width t) × Tail t) (s : Setup)
    (hview : ∀ t, (view t s).1 = st.matrix t) {ev : F.Evaluation q E}
    (hx : x.Weak st ev κ β) (hy : y.Weak st ev κ' β')
    (hne : x.src ≠ y.src ∨ x.digits ≠ y.digits) :
    (SharedSetup.successTag view (F.short (κ' * β + κ * β')) s (collision x y)).isSome = true := by
  have h := accepts_collision hx.toAuthenticates hy.toAuthenticates hne
  cases hc : collision x y with
  | none => simp [hc] at h
  | some w =>
    rw [hc] at h
    simp only [Option.any_some] at h
    simp [SharedSetup.successTag, hview, h]

end FoldShape
end Akita
