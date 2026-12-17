/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Encoding.Folding

/-!
# Folding the mask lane of an encoding

The low bit selects one entry from each pair of coefficients. A lane challenge
interpolates those entries, which commutes with the Reed–Solomon encoding.
-/

@[expose] public section

namespace Binius.Binius64.Encoding

open scoped Binius.Binius64

/-- Split pair-flattening lookups into even and odd projections. -/
theorem getElem?_flatMap_pair {α : Type} (xs : List (α × α)) (i : Nat) :
    ((xs.flatMap fun p => [p.1, p.2])[2 * i]? = xs[i]?.map Prod.fst) ∧
    ((xs.flatMap fun p => [p.1, p.2])[2 * i + 1]? = xs[i]?.map Prod.snd) := by
  induction xs generalizing i with
  | nil => simp
  | cons p xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega]
      simpa using ih i

private theorem fold_flatMap_pair (pairs : Array (Ghash × Ghash)) (r : Ghash) (i : Nat) :
    Fri.evalBooleanPair r
        ((pairs.flatMap fun p => #[p.1, p.2]).getD (2 * i) 0)
        ((pairs.flatMap fun p => #[p.1, p.2]).getD (2 * i + 1) 0) =
      (pairs.map fun p => Fri.evalBooleanPair r p.1 p.2).getD i 0 := by
  simp only [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, Array.toList_flatMap,
    Array.toList_map, List.getElem?_map]
  rw [(getElem?_flatMap_pair pairs.toList i).1, (getElem?_flatMap_pair pairs.toList i).2]
  cases pairs.toList[i]? <;> simp [Fri.evalBooleanPair]

/-- Folding the first challenge of a two-lane word encodes the folded coefficient pairs. -/
theorem getD_fold_interleaved_encode_pairs {n logInvRate : Nat}
    (hDomain : n + logInvRate < 128) (pairs : Array (Ghash × Ghash)) (r : Ghash)
    {word folded : Array Ghash}
    (hEncode : encodeInterleaved n logInvRate 1 (pairs.flatMap fun p => #[p.1, p.2]) =
      some word)
    (hFolded : encodeInterleaved n logInvRate 0
      (pairs.map fun p => Fri.evalBooleanPair r p.1 p.2) = some folded)
    (q : Fin (2 ^ (n + logInvRate))) :
    (Fri.foldInterleaved (n + logInvRate) word #[r]).getD q.val 0 = folded.getD q.val 0 := by
  rw [getD_fold_interleaved_encode_pair hDomain hEncode]
  have hRead := getD_encode_interleaved hDomain hFolded q (0 : Fin (2 ^ 0))
  simp only [pow_zero, Nat.mul_one, Fin.val_zero, Nat.add_zero] at hRead
  rw [hRead]
  congr 2
  funext i
  simp only [foldCoefficients, pairIndex, laneCoefficients, Fin.val_zero, Fin.val_one,
    Nat.add_zero, pow_zero, Nat.mul_one]
  rw [← fold_flatMap_pair]
  unfold Fri.evalBooleanPair
  ring

end Binius.Binius64.Encoding
