/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors

Adapted from chung-thai-nguyen/ArkLib at 224382a58b470fe6016045b26396e6502615956c.
-/
module

public import ArkLib.Interactive.Composition.Reduction
public import ArkLib.Interactive.Security.Agreement

/-!
# Interactive composition of Binius phases

The modular and unrolled openings append a fixed suffix and return no output oracles.
The append uses the Interactive routing and preserves the indexed empty output family used
by the opening relations.
-/

@[expose] public section

namespace Binius.Interaction

open PFunctor FreeM Interactive

/-- The empty indexed family used by the opening relations. Its data is a function on `Empty`. -/
abbrev noOutputOracles : OracleBundle :=
  OracleBundle.ofIndexed (fun _ : Empty => Unit) (fun i => nomatch i)

variable {p q pq : OracleProtocolSpec} {I M O : OracleBundle}
  {S W T X U Y : Type}

/-- A map to the empty indexed family has no queries to answer. -/
def noOutputMap (B : OracleBundle) : OracleMap B noOutputOracles where
  f _ i := nomatch i
  impl := ⟨fun query => nomatch query.1⟩
  law _ query := nomatch query.1

/-- A verifier with no output oracles imposes no condition on the preceding output map. -/
def noOutputCompatibility
    (V₁ : OracleVerifier p S T I M)
    (V₂ : OracleVerifier q T U M noOutputOracles) :
    OracleVerifier.OutputCompatibility V₁ (protocol₂ := fun _ => q) (fun _ => V₂) where
  outputMap _ _ := noOutputMap _
  agrees _ _ _ _ _ := funext fun i => nomatch i

/-- Appending two verifiers that forward their input oracles forwards the original oracles. -/
def forwardCompatibility
    (V₁ : OracleVerifier p S T I I)
    (V₂ : OracleVerifier q T U I I)
    (h₁ : ∀ stmt view, V₁.outputMap stmt view = OracleMap.fst _ _)
    (h₂ : ∀ stmt view, V₂.outputMap stmt view = OracleMap.fst _ _) :
    OracleVerifier.OutputCompatibility V₁ (protocol₂ := fun _ => q) (fun _ => V₂) where
  outputMap _ _ := OracleMap.fst _ _
  agrees stmt view data mid _ := by
    rw [h₂]
    change data.1 = (V₁.outputMap stmt
      (Interactive.Generic.Transcript.split p (fun _ => q) view).1).f _
    rw [h₁]
    rfl

/-- Append a fixed suffix and reindex the resulting strategy on the same schedule. -/
def appendConstCast
    (e : (p.append fun _ => q) = pq)
    (R₁ : Interactive.OracleReduction p S I W T M X)
    (R₂ : Interactive.OracleReduction q T M X U O Y)
    (compatible :
      OracleVerifier.OutputCompatibility R₁.verifier (protocol₂ := fun _ => q)
        (fun _ => R₂.verifier)) :
    Interactive.OracleReduction pq S I W U O Y :=
  e ▸ R₁.append (fun _ => R₂) compatible

/-- The verifier of a reindexed append is the reindexed append of the verifiers. -/
theorem appendConstCast_verifier
    (e : (p.append fun _ => q) = pq)
    (R₁ : Interactive.OracleReduction p S I W T M X)
    (R₂ : Interactive.OracleReduction q T M X U O Y)
    (compatible :
      OracleVerifier.OutputCompatibility R₁.verifier (protocol₂ := fun _ => q)
        (fun _ => R₂.verifier)) :
    (appendConstCast e R₁ R₂ compatible).verifier =
      (R₁.verifier.append (fun _ => R₂.verifier) compatible).cast e := by
  subst pq
  rfl

/-- Compose a Binius frontend with an opening that returns only accept or reject. -/
def appendAcceptReject
    (R₁ : Interactive.OracleReduction p S I W T M X)
    (R₂ : Interactive.OracleReduction q T M X U noOutputOracles Unit) :
    Interactive.OracleReduction (p.append fun _ => q) S I W U noOutputOracles Unit :=
  R₁.append (fun _ => R₂) (noOutputCompatibility R₁.verifier R₂.verifier)

/-- Compose an opening and reindex the result on the concatenated round schedule. -/
def appendAcceptRejectCast
    (e : (p.append fun _ => q) = pq)
    (R₁ : Interactive.OracleReduction p S I W T M X)
    (R₂ : Interactive.OracleReduction q T M X U noOutputOracles Unit) :
    Interactive.OracleReduction pq S I W U noOutputOracles Unit :=
  appendConstCast e R₁ R₂ (noOutputCompatibility R₁.verifier R₂.verifier)

/-- The accept/reject verifier is reindexed on the concatenated round schedule. -/
theorem appendAcceptRejectCast_verifier
    (e : (p.append fun _ => q) = pq)
    (R₁ : Interactive.OracleReduction p S I W T M X)
    (R₂ : Interactive.OracleReduction q T M X U noOutputOracles Unit) :
    (appendAcceptRejectCast e R₁ R₂).verifier =
      (R₁.verifier.append (fun _ => R₂.verifier)
        (noOutputCompatibility R₁.verifier R₂.verifier)).cast e :=
  appendConstCast_verifier e R₁ R₂ _

end Binius.Interaction
