/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors

Adapted from chung-thai-nguyen/ArkLib at 224382a58b470fe6016045b26396e6502615956c.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.FRIBinius.Interaction.RingSwitchTail
public import ArkLib.Interactive.Security.Completeness

/-!
# Perfect completeness of the Interactive ring-switching tail

The honest message satisfies the scalar check at each round and preserves the residual-sum
relation for any challenge. At the terminal message the relation supplies the checked
evaluation. This proves perfect completeness even with a stateful challenge sampler.
-/

@[expose] public section

noncomputable section

namespace RingSwitching.Packing.ProductSumcheck.Interaction

open Interactive OracleComp OracleSpec Polynomial MvPolynomial
open Sumcheck.Structured (Multiplier)
open _root_.Interaction.TwoParty.Lens PFunctor

variable {P C Context : Type} [CommRing P] [CommRing C] [Algebra P C] {m : ℕ}
  (multiplier : Multiplier Context C m) (pc : PackedCommitment P m)

section Support

variable {ι : Type} {spec : OracleSpec ι}
  (coins : QueryImpl unifSpec (OracleComp spec))
  (data : (bundle pc).Data) (p : P⦃≤ 1⦄[X Fin m])

local notation "Result" =>
  (Evaluation Context C m × OracleBundle.Data (bundle pc)) × P⦃≤ 1⦄[X Fin m]

open scoped Classical in
private theorem honest_support :
    ∀ (k i : ℕ) (h : i + k = m) (stmt : Statement Context C (⟨i, by omega⟩ : Fin (m + 1))),
      ((stmt, data), p) ∈ rel multiplier pc _ →
      ∀ (sampler : Counterpart oracleRoles (OracleComp spec) (protocol C k) (fun _ => PUnit))
        (out : (_ : OracleTranscript (protocol C k)) × Result × PUnit),
        out ∈ support (_root_.Interaction.TwoParty.Lens.run (protocol C k)
          (Generic.ProverStrategy.simulate coins (proveFrom multiplier pc data p k i h stmt))
          sampler) →
        verifyTranscript multiplier k i h stmt out.1 = some out.2.1.1.1 ∧
          out.2.1.1.2 = data ∧ out.2.1 ∈ pc.evalRelWithContext Context
  | 0, i, h, stmt, hrel, sampler, out, hout => by
    have hi : i = m := h
    subst i
    let v : C := aeval stmt.challenges p.val
    let y : Result := ((Terminal.nextStatement stmt v, data), p)
    rw [proveFrom.eq_def] at hout
    rw [run_sender _ _ rfl] at hout
    change out ∈ support (do
      let sent ← (pure ⟨v, pure y⟩ :
        OracleComp spec ((_ : C) × OracleComp spec Result))
      let cont ← sampler
      let tail ← run (l := oracleRoles) (OutP := fun _ => Result) (OutC := fun _ => PUnit)
        OracleProtocolSpec.done sent.2 (cont sent.1)
      pure ⟨⟨sent.1, tail.1⟩, tail.2⟩) at hout
    simp only [pure_bind, run_pure, bind_assoc] at hout
    rcases (mem_support_bind_iff _ _ _).mp hout with ⟨cont, _, hout⟩
    rcases (mem_support_bind_iff _ _ _).mp hout with ⟨u, _, hout⟩
    have e := OracleComp.eq_of_mem_support_pure _ hout
    subst out
    have hc := Terminal.check_aeval_of_mem_rel multiplier pc hrel
    refine ⟨?_, rfl, Terminal.nextStatement_mem_evalRelWithContext multiplier pc hrel⟩
    simp [verifyTranscript, show Terminal.check multiplier stmt v from hc, y]
  | k + 1, i, h, stmt, hrel, sampler, out, hout => by
    let j : Fin m := ⟨i, by omega⟩
    let g := Round.honestMessage multiplier j stmt p
    rw [proveFrom.eq_def] at hout
    rw [run_sender _ _ rfl] at hout
    change out ∈ support (do
      let sent ← (pure ⟨g, pure fun c =>
          Generic.ProverStrategy.simulate coins
            (proveFrom multiplier pc data p k (i + 1) (by omega)
              (Round.nextStatement j stmt g c))⟩ :
        OracleComp spec ((_ : C⦃≤ 2⦄[X]) ×
          Focal oracleRoles (OracleComp spec) (OracleProtocolSpec.challenge C (protocol C k))
            (fun _ => Result)))
      let cont ← sampler
      let tail ← run (OracleProtocolSpec.challenge C (protocol C k)) sent.2 (cont sent.1)
      pure ⟨⟨sent.1, tail.1⟩, tail.2⟩) at hout
    simp only [pure_bind] at hout
    rcases (mem_support_bind_iff _ _ _).mp hout with ⟨cont, _, hout⟩
    rw [run_receiver _ _ rfl] at hout
    let Stage := (_ : OracleTranscript (OracleProtocolSpec.challenge C (protocol C k))) ×
      Result × PUnit
    change out ∈ support (
      let step : OracleComp spec Stage := do
        let next ← (pure (fun c =>
          Generic.ProverStrategy.simulate coins
            (proveFrom multiplier pc data p k (i + 1) (by omega)
              (Round.nextStatement j stmt g c))) :
          OracleComp spec (C → Focal oracleRoles (OracleComp spec) (protocol C k)
            (fun _ => Result)))
        let picked ← cont g
        let ⟨tr, op, oc⟩ ← run (protocol C k) (next picked.1) picked.2
        pure ⟨⟨picked.1, tr⟩, op, oc⟩
      step >>= fun stage => pure ⟨⟨g, stage.1⟩, stage.2⟩) at hout
    simp only [bind_assoc, pure_bind] at hout
    rcases (mem_support_bind_iff _ _ _).mp hout with ⟨r, _, hout⟩
    rcases (mem_support_bind_iff _ _ _).mp hout with ⟨tail, htail, hout⟩
    have e := OracleComp.eq_of_mem_support_pure _ hout
    subst out
    have hc := Round.check_honestMessage_of_mem_rel multiplier pc j hrel
    have hnext := Round.nextStatement_mem_rel multiplier pc j hrel r.1
    obtain ⟨he, hd, hs⟩ := honest_support k (i + 1) (by omega)
      (Round.nextStatement j stmt g r.1) hnext r.2 tail htail
    refine ⟨?_, hd, hs⟩
    rw [verifyTranscript]
    change (if Round.check j stmt g then
      verifyTranscript multiplier k (i + 1) (by omega) (Round.nextStatement j stmt g r.1) tail.1
      else none) = _
    rw [ite_eq_left hc]
    exact he

end Support

/-- Every supported honest run accepts with the prover's output in the evaluation relation. -/
theorem support_completeness (stmt : Statement Context C (0 : Fin (m + 1)))
    (data : (bundle pc).Data) (p : P⦃≤ 1⦄[X Fin m])
    (hr : ((stmt, data), p) ∈ rel multiplier pc 0)
    (obs : Outcome oracleRoles (protocol C m) (fun _ =>
      (Evaluation Context C m × (bundle pc).Data) × P⦃≤ 1⦄[X Fin m])
      (Evaluation Context C m × (bundle pc).Data))
    (ho : obs ∈ support ((reduction multiplier pc).runOutcome stmt data p)) :
    OutputJudgement.ofPair.honest (pc.evalRelWithContext Context) obs := by
  change obs ∈ support ((verifier multiplier pc).run stmt data (prover multiplier pc stmt data p))
    at ho
  rw [OracleVerifier.run_eq] at ho
  rcases (mem_support_bind_iff _ _ _).mp ho with ⟨x, hx, hy⟩
  have e := OracleComp.eq_of_mem_support_pure _ hy
  subst obs
  obtain ⟨he, hd, hs⟩ := honest_support multiplier pc _ data p
    m 0 (Nat.zero_add m) stmt hr _ x hx
  apply OutputJudgement.ofPair_honest_iff.mpr
  refine ⟨x.2.1.1, ?_, rfl, hs⟩
  change ((verifier multiplier pc).verifyWith stmt (toView _ x.1) (data, viewMessages _ x.1)).map
    (fun t => (t, data)) = some x.2.1.1
  rw [verifier_verifyWith, he]
  exact congrArg some (Prod.ext rfl hd.symm)

open scoped ENNReal in
/-- Perfect completeness of the native tail for any challenge oracle. -/
theorem perfectCompleteness
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (protocol C m))) :
    (reduction multiplier pc).completeness oracle (rel multiplier pc 0)
      (pc.evalRelWithContext Context) 0 := by
  let : MeasurableSpace (Outcome oracleRoles (protocol C m) (fun _ =>
      (Evaluation Context C m × (bundle pc).Data) × P⦃≤ 1⦄[X Fin m])
      (Evaluation Context C m × (bundle pc).Data)) := ⊤
  intro x p hx
  rw [tsub_zero]
  apply le_of_eq
  symm
  apply (OracleComp.evalDist_apply_setOf_eq_one_iff_forall_mem_support _ _).mpr
  intro obs hobs
  exact support_completeness multiplier pc x.1 x.2 p hx obs
    (StatefulOracle.support_experiment_subset oracle _ hobs)

end RingSwitching.Packing.ProductSumcheck.Interaction
