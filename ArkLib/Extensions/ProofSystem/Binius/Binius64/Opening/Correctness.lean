/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Opening
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Sumcheck.Correctness

/-!
# Completeness of the product-sumcheck check

For honest compressed messages, the running claim equals the product of the two
multilinear evaluations. The combined verifier therefore accepts whenever FRI
returns the packed witness's evaluation. The FRI guarantee is a separate premise.
-/

@[expose] public section

namespace Binius.Binius64.Opening

open RingSwitching.Packing.ProductSumcheck

variable {F : Type} [CommRing F] [DecidableEq F] [BEq F] [LawfulBEq F]

/-- The honest compressed sumcheck accepts any successful FRI action that returns the
multilinear witness evaluation. -/
theorem verify_with_fri_honest_rounds {n : Nat} (multiplier witness : (Fin n → Fin 2) → F)
    (challenges : Array F) (hSize : challenges.size = n)
    (evaluateMultiplier : Array F → F) (verifyFri : Unit → Option F)
    (hMultiplier : evaluateMultiplier challenges =
      Computable.evalTable multiplier (fun i => challenges[i.val]?.getD 0))
    (hFri : verifyFri () =
      some (Computable.evalTable witness (fun i => challenges[i.val]?.getD 0))) :
    (verifyWithFri (m := Id) (∑ y, multiplier y * witness y) evaluateMultiplier
      (Sumcheck.honestRounds multiplier witness challenges)
      challenges verifyFri).run = some (Computable.evalTable witness
        (fun i => challenges[i.val]?.getD 0)) := by
  let point : Fin n → F := fun i => challenges[i.val]?.getD 0
  have hTarget :
      roundTarget (∑ y, multiplier y * witness y)
          (Sumcheck.honestRounds multiplier witness challenges)
          challenges =
        some (Computable.evalTable multiplier point * Computable.evalTable witness point) := by
    simpa [roundTarget, Sumcheck.honestRounds, hSize, point] using
      congrArg some (Sumcheck.finalClaim_honest_array multiplier witness challenges hSize)
  unfold verifyWithFri
  rw [hTarget, hFri]
  change checkFinal _ _ _ = some (Computable.evalTable witness point)
  rw [check_final_eq_some_iff, hMultiplier]
  exact ⟨mul_comm _ _, rfl⟩

/-- The output of a correct FRI evaluation passes the terminal product check on the
honest compressed sumcheck transcript. -/
theorem verify_honest_rounds {n : ℕ} (config : Fri.Config) (twiddle : Nat → Nat → F)
    (multiplier witness : (Fin n → Fin 2) → F) (input challenges : Array F)
    (folds : Array (Array F)) (queries : Array Nat) (hSize : challenges.size = n)
    (evaluateMultiplier : Array F → F)
    (hMultiplier : evaluateMultiplier challenges =
      Computable.evalTable multiplier (fun i => challenges[i.val]?.getD 0))
    (hFri : Fri.verify config twiddle input challenges folds queries =
      some (Computable.evalTable witness (fun i => challenges[i.val]?.getD 0))) :
    verify config twiddle (∑ y, multiplier y * witness y) evaluateMultiplier
      input challenges
      ⟨Sumcheck.honestRounds multiplier witness challenges, folds⟩
      queries = some (Computable.evalTable witness (fun i => challenges[i.val]?.getD 0)) :=
  verify_with_fri_honest_rounds multiplier witness challenges hSize evaluateMultiplier
    (fun () => Fri.verify config twiddle input challenges folds queries) hMultiplier hFri

end Binius.Binius64.Opening
