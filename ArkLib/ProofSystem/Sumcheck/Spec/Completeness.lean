/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.ProofSystem.Sumcheck.Spec.General
import ArkLib.OracleReduction.Composition.Sequential.SeqComposeMsgCompleteness

/-!
# Full multi-round sum-check perfect completeness

`reduction_perfectCompleteness_of_supportFaithful` assembles multi-round sum-check perfect
completeness from the per-round `SingleRound.reduction_perfectCompleteness` through the
fully-discharged message-seam n-ary keystone `Reduction.seqCompose_perfectCompleteness_msg`.

The per-round challenge spec `Fintype`/`Inhabited` (each challenge is a field element) are built
explicitly using a local enumeration (`SingleRound.chalFintype`/`chalInhab`), since the
base-case singleton/empty challenge instances are not otherwise available.

This is the `h_inner` consumed by the Spartan sum-check phase completeness theorems.
-/

open ProtocolSpec OracleComp OracleSpec Polynomial
open scoped NNReal

namespace Sumcheck.Spec.SingleRound

/-- Explicit `Fintype` for the challenge family of a concatenation, from the two factors'. -/
@[instance_reducible] def appendChalFintype {m n} (p₁ : ProtocolSpec m) (p₂ : ProtocolSpec n)
    (h₁ : ∀ i, Fintype (p₁.Challenge i)) (h₂ : ∀ i, Fintype (p₂.Challenge i)) :
    ∀ i, Fintype ((p₁ ++ₚ p₂).Challenge i) :=
  fun ⟨i, h⟩ => Fin.fappend₂ (A := Direction) (B := Type)
    (F := fun dir type => (h : dir = .V_to_P) → Fintype type)
    (α₁ := p₁.dir) (β₁ := p₂.dir) (α₂ := p₁.Type) (β₂ := p₂.Type)
    (fun i h => h₁ ⟨i, h⟩) (fun i h => h₂ ⟨i, h⟩) i h
@[instance_reducible] def appendChalInhab {m n} (p₁ : ProtocolSpec m) (p₂ : ProtocolSpec n)
    (h₁ : ∀ i, Inhabited (p₁.Challenge i)) (h₂ : ∀ i, Inhabited (p₂.Challenge i)) :
    ∀ i, Inhabited ((p₁ ++ₚ p₂).Challenge i) :=
  fun ⟨i, h⟩ => Fin.fappend₂ (A := Direction) (B := Type)
    (F := fun dir type => (h : dir = .V_to_P) → Inhabited type)
    (α₁ := p₁.dir) (β₁ := p₂.dir) (α₂ := p₁.Type) (β₂ := p₂.Type)
    (fun i h => h₁ ⟨i, h⟩) (fun i h => h₂ ⟨i, h⟩) i h

@[instance_reducible] def chalBaseFintypeP {Msg : Type} :
    ∀ i, Fintype (Challenge ⟨!v[.P_to_V], !v[Msg]⟩ i) :=
  fun i => isEmptyElim i
@[instance_reducible] def chalBaseFintypeV {Chal : Type} [Fintype Chal] :
    ∀ i, Fintype (Challenge ⟨!v[.V_to_P], !v[Chal]⟩ i) :=
  fun i => Unique.uniq inferInstance i ▸ (inferInstanceAs (Fintype Chal))
@[instance_reducible] def chalBaseFintypeE :
    ∀ i, Fintype (Challenge (!p[] : ProtocolSpec 0) i) := fun ⟨i, _⟩ => Fin.elim0 i
@[instance_reducible] def chalBaseInhabP {Msg : Type} :
    ∀ i, Inhabited (Challenge ⟨!v[.P_to_V], !v[Msg]⟩ i) :=
  fun i => isEmptyElim i
@[instance_reducible] def chalBaseInhabV {Chal : Type} [Inhabited Chal] :
    ∀ i, Inhabited (Challenge ⟨!v[.V_to_P], !v[Chal]⟩ i) :=
  fun i => Unique.uniq inferInstance i ▸ (inferInstanceAs (Inhabited Chal))
@[instance_reducible] def chalBaseInhabE :
    ∀ i, Inhabited (Challenge (!p[] : ProtocolSpec 0) i) := fun ⟨i, _⟩ => Fin.elim0 i

/-- The per-round sum-check challenge spec is finite when the ring is. -/
@[instance_reducible] def chalFintype {R : Type} [CommSemiring R] [Fintype R] {deg : ℕ} :
    ∀ i, Fintype ((pSpec R deg).Challenge i) :=
  appendChalFintype _ _
    (appendChalFintype _ _ (appendChalFintype _ _ chalBaseFintypeP chalBaseFintypeE)
      chalBaseFintypeV) chalBaseFintypeE
@[instance_reducible] def chalInhab {R : Type} [CommSemiring R] [Inhabited R] {deg : ℕ} :
    ∀ i, Inhabited ((pSpec R deg).Challenge i) :=
  appendChalInhab _ _
    (appendChalInhab _ _ (appendChalInhab _ _ chalBaseInhabP chalBaseInhabE)
      chalBaseInhabV) chalBaseInhabE

/-- The sum-check round protocol leads with the prover's univariate-polynomial message. -/
theorem pSpec_dir_zero {R : Type} [CommSemiring R] {deg : ℕ} :
    (pSpec R deg).dir ⟨0, by omega⟩ = .P_to_V := rfl

end Sumcheck.Spec.SingleRound

namespace Sumcheck.Spec
open Reduction

variable {R : Type} [CommSemiring R] [SampleableType R] [DecidableEq R] [Finite R] [Inhabited R]
  {n : ℕ} {deg : ℕ} {m : ℕ} {D : Fin m ↪ R}
  {ι : Type} {oSpec : OracleSpec ι} [∀ q, Finite (oSpec.Range q)] [∀ q, Inhabited (oSpec.Range q)]
  {σ : Type} {init : ProbComp σ} {impl : QueryImpl oSpec (StateT σ ProbComp)}

set_option maxHeartbeats 1000000 in
-- Unifying the dependent challenge instances across the composition exceeds the default budget.
/-- **Full multi-round sum-check perfect completeness (`Reduction` level).** Assembled from the
per-round `SingleRound.reduction_perfectCompleteness_of_supportFaithful` through the
n-ary keystone `Reduction.seqCompose_perfectCompleteness_msg`. -/
theorem reduction_perfectCompleteness_of_supportFaithful (hInit : NeverFail init)
    (hImplSupp : ∀ {β} (q : OracleQuery oSpec β) s,
      Prod.fst <$> support ((QueryImpl.mapQuery impl q).run s)
        = support (liftM q : OracleComp oSpec β)) :
    (reduction R deg D n oSpec).perfectCompleteness init impl
      (relationRound R n deg D 0) (relationRound R n deg D (Fin.last n)) := by
  let : Fintype R := Fintype.ofFinite R
  let : ∀ q, Fintype (oSpec.Range q) := fun q => Fintype.ofFinite (oSpec.Range q)
  exact Reduction.seqCompose_pc_msg'
    (Stmt := fun i => StatementRound R n i × (∀ j, OracleStatement R n deg j))
    (Wit := fun _ => Unit)
    (R := SingleRound.reduction R n deg D oSpec)
    (rel := fun i => relationRound R n deg D i)
    (hFin := fun _ => SingleRound.chalFintype)
    (hInh := fun _ => SingleRound.chalInhab)
    (hValid := fun _ => ⟨by omega, SingleRound.pSpec_dir_zero⟩)
    hInit hImplSupp
    (fun i => SingleRound.reduction_perfectCompleteness i)

end Sumcheck.Spec

#print axioms Sumcheck.Spec.reduction_perfectCompleteness_of_supportFaithful
