/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors

Adapted from chung-thai-nguyen/ArkLib at 224382a58b470fe6016045b26396e6502615956c.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Interaction
public import ArkLib.Extensions.ProofSystem.Binius.Interaction.Completeness
public import ArkLib.Extensions.ProofSystem.Binius.Interaction.Schedule
public import PolyFun.PFunctor.Free.Path.Execution

/-!
# Sampling challenges after composing fixed Binius schedules

A challenge in an appended tree is assigned to the same round as in the concatenated
schedule. This identifies the two challenge samplers, including challenges whose type is
a tuple rather than a field element.
-/

@[expose] public section

namespace Binius.Interaction

open Interactive Interactive.Legacy Interaction.TwoParty.Lens
open OracleSpec OracleComp _root_.ProtocolSpec PFunctor FreeM

private def nodeDepth : (p : OracleProtocolSpec) → Node p → ℕ
  | .pure _, n => nomatch n
  | .liftBind _ _, .inl _ => 0
  | .liftBind _ next, .inr ⟨b, n⟩ => nodeDepth (next b) n + 1

private theorem depth_split : (p : OracleProtocolSpec) → (q : Path p → OracleProtocolSpec) →
    (n : Node (p.append q)) →
    nodeDepth (p.append q) n =
      Sum.elim (nodeDepth p) (fun x => Path.length p x.1 + nodeDepth (q x.1) x.2)
        (Node.appendSplit p q n)
  | .pure _, _, _ => (Nat.zero_add _).symm
  | .liftBind _ _, _, .inl _ => rfl
  | .liftBind _ next, q, .inr ⟨b, n⟩ => by
    have ih := depth_split (next b) (fun path => q ⟨b, path⟩) n
    simp only [Node.appendSplit]
    split
    · rename_i j hj
      rw [hj] at ih
      change nodeDepth _ n + 1 = nodeDepth (next b) j + 1
      exact congrArg (· + 1) ih
    · rename_i path j hj
      rw [hj] at ih
      change nodeDepth _ n = Path.length (next b) path + nodeDepth _ j at ih
      change nodeDepth _ n + 1 = Path.length (next b) path + 1 + nodeDepth _ j
      exact (congrArg (· + 1) ih).trans (by omega)

private theorem length_chain {n : ℕ} (pos : Fin n → OraclePos) :
    ∀ (k m : ℕ) (h : k + m = n) (path : Path (chain (P := OraclePoly) pos k m h)),
      Path.length _ path = m
  | _, 0, _, _ => rfl
  | k, m + 1, _, ⟨b, rest⟩ =>
    congrArg (· + 1) (length_chain pos (k + 1) m (by omega) rest)

private theorem index_eq_depth {n : ℕ} (p : _root_.ProtocolSpec n)
    [∀ i, OracleInterface (p.Message i)] :
    ∀ (k m : ℕ) (h : k + m = n) (c : ChallengeNode oracleRoles (oracleSuffix p k m h)),
      (oracleChallengeRound k m h c).1.val = k + nodeDepth _ c.1
  | _, 0, _, c => nomatch c.1
  | k, _ + 1, _, ⟨.inl _, _⟩ => (Nat.add_zero k).symm
  | k, m + 1, _, ⟨.inr ⟨b, c⟩, hc⟩ => by
    have ih := index_eq_depth p (k + 1) m (by omega) ⟨c, hc⟩
    exact ih.trans (by
      change k + 1 + nodeDepth _ c = k + (nodeDepth _ c + 1)
      omega)

private theorem depth_heq {p q : OracleProtocolSpec} (e : p = q) {i : Node p} {j : Node q}
    (h : HEq i j) : nodeDepth p i = nodeDepth q j := by
  subst q
  cases eq_of_heq h
  rfl

private theorem drawLeft : (p : OracleProtocolSpec) → (q : Path p → OracleProtocolSpec) →
    (d₁ : QueryImpl (challengeSpec oracleRoles p) ProbComp) →
    (d₂ : (pp : Path p) → QueryImpl (challengeSpec oracleRoles (q pp)) ProbComp) →
    (c : ChallengeNode oracleRoles (p.append q)) → (i : ChallengeNode oracleRoles p) →
    Node.appendSplit p q c.1 = .inl i.1 →
    HEq (combineDraw oracleRoles p q d₁ (fun path j => d₂ path j) c) (d₁ i)
  | .pure _, _, _, _, _, i, _ => nomatch i.1
  | .liftBind _ _, _, _, _, ⟨.inl _, _⟩, ⟨.inl _, _⟩, _ => HEq.rfl
  | .liftBind _ _, _, _, _, ⟨.inl _, _⟩, ⟨.inr _, _⟩, h => nomatch h
  | .liftBind _ next, q, d₁, d₂, ⟨.inr ⟨b, c⟩, hc⟩, ⟨i, hi⟩, h =>
    by
      unfold Node.appendSplit at h
      split at h
      · rename_i x hx
        cases h
        exact drawLeft (next b) (fun p => q ⟨b, p⟩)
          ⟨fun j => d₁ ⟨.inr ⟨b, j.1⟩, j.2⟩⟩ (fun p => d₂ ⟨b, p⟩)
          ⟨c, hc⟩ ⟨x, hi⟩ hx
      · cases h

private theorem drawRight : (p : OracleProtocolSpec) → (q : Path p → OracleProtocolSpec) →
    (d₁ : QueryImpl (challengeSpec oracleRoles p) ProbComp) →
    (d₂ : (pp : Path p) → QueryImpl (challengeSpec oracleRoles (q pp)) ProbComp) →
    (c : ChallengeNode oracleRoles (p.append q)) →
    (pp : Path p) → (i : ChallengeNode oracleRoles (q pp)) →
    Node.appendSplit p q c.1 = .inr ⟨pp, i.1⟩ →
    HEq (combineDraw oracleRoles p q d₁ (fun path j => d₂ path j) c) (d₂ pp i)
  | .pure _, _, _, _, ⟨_, _⟩, ⟨⟩, ⟨_, _⟩, h => by
    cases h
    rfl
  | .liftBind _ _, _, _, _, ⟨.inl _, _⟩, _, _, h => nomatch h
  | .liftBind _ next, q, d₁, d₂, ⟨.inr ⟨b, c⟩, hc⟩, pp, ⟨i, hi⟩, h =>
    by
      unfold Node.appendSplit at h
      split at h
      · cases h
      · rename_i path j hx
        cases h
        exact drawRight (next b) (fun p => q ⟨b, p⟩)
          ⟨fun j => d₁ ⟨.inr ⟨b, j.1⟩, j.2⟩⟩ (fun p => d₂ ⟨b, p⟩)
          ⟨c, hc⟩ _ ⟨_, hi⟩ hx

private theorem castDraw_eq {p q : OracleProtocolSpec} (e : p = q)
    (d₁ : QueryImpl (challengeSpec oracleRoles p) ProbComp)
    (d₂ : QueryImpl (challengeSpec oracleRoles q) ProbComp)
    (h : ∀ (i : ChallengeNode oracleRoles p) (j : ChallengeNode oracleRoles q),
      HEq i.1 j.1 → HEq (d₁ i) (d₂ j)) : (e ▸ d₁) = d₂ := by
  subst q
  ext i
  exact eq_of_heq (h i i HEq.rfl)

private theorem sample_heq_of_cast {X Y : Type} (e : X = Y) {x : ProbComp X} {y : ProbComp Y}
    (h : cast e <$> x = y) : HEq x y := by
  subst Y
  subst y
  exact (heq_of_eq (LawfulFunctor.id_map x)).symm

variable {a b : ℕ} (A : _root_.ProtocolSpec a) (B : _root_.ProtocolSpec b)
  [∀ i, OracleInterface (A.Message i)] [∀ i, OracleInterface (B.Message i)]
  [∀ i, SampleableType (A.Challenge i)] [∀ i, SampleableType (B.Challenge i)]

/-- Sampling from the two component trees is the same as sampling from the indexed append. -/
theorem appendDrawCast_eq :
    appendDrawCast (oracleProtocol_append A B).symm (draw (pSpec := A)) (draw (pSpec := B)) =
      draw (pSpec := A ++ₚ B) := by
  let p := oracleProtocol A
  let q := fun _ : Path p => oracleProtocol B
  have e : p.append q = oracleProtocol (A ++ₚ B) := (oracleProtocol_append A B).symm
  apply castDraw_eq e
  intro i j hij
  have hd := (depth_heq e hij).symm.trans (depth_split p q i.1)
  let round := oracleChallengeRound 0 (a + b) (Nat.zero_add _) j
  have hround : round.1.val = nodeDepth _ j.1 := by
    simpa only [Nat.zero_add] using index_eq_depth (A ++ₚ B) 0 (a + b) (Nat.zero_add _) j
  have hpos := Node.position_appendSplit p q i.1
  cases hsplit : Node.appendSplit p q i.1 with
  | inl node =>
    have hnode : owner oracleRoles (node.position p) = .receiver := by
      rw [hsplit] at hpos
      exact (congrArg (owner oracleRoles) hpos).symm.trans i.2
    let c : ChallengeNode oracleRoles p := ⟨node, hnode⟩
    let l := oracleChallengeRound 0 a (Nat.zero_add a) c
    have hl : l.1.val = nodeDepth _ node := by
      simpa only [Nat.zero_add] using index_eq_depth A 0 a (Nat.zero_add a) c
    rw [hsplit] at hd
    have hr : round = ChallengeIdx.inl l := by
      apply Subtype.ext
      apply Fin.ext
      exact hround.trans (hd.trans hl.symm)
    have ha := oracleChallengeImpl_heq A _root_.ProtocolSpec.challengeQueryImpl c
    have hab := oracleChallengeImpl_heq (A ++ₚ B) _root_.ProtocolSpec.challengeQueryImpl j
    change HEq _ ($ᵗ ((A ++ₚ B).Challenge round)) at hab
    rw [hr] at hab
    exact (drawLeft p q (draw (pSpec := A)) (fun _ => draw (pSpec := B))
      i c hsplit).trans (ha.trans ((sample_heq_of_cast _
        (uniformSample_challenge_append_inl (pSpec₂ := B) l)).symm.trans hab.symm))
  | inr x =>
    obtain ⟨path, node⟩ := x
    have hnode : owner oracleRoles (node.position (oracleProtocol B)) = .receiver := by
      rw [hsplit] at hpos
      exact (congrArg (owner oracleRoles) hpos).symm.trans i.2
    let c : ChallengeNode oracleRoles (oracleProtocol B) := ⟨node, hnode⟩
    let r := oracleChallengeRound 0 b (Nat.zero_add b) c
    have hr : r.1.val = nodeDepth _ node := by
      simpa only [Nat.zero_add] using index_eq_depth B 0 b (Nat.zero_add b) c
    rw [hsplit] at hd
    change nodeDepth _ j.1 = Path.length p path + nodeDepth _ node at hd
    have hlen : Path.length p path = a :=
      length_chain (oracleRound A) 0 a (Nat.zero_add a) path
    rw [hlen, ← hr] at hd
    have hidx : round = ChallengeIdx.inr r := Subtype.ext (Fin.ext (hround.trans hd))
    have hb := oracleChallengeImpl_heq B _root_.ProtocolSpec.challengeQueryImpl c
    have hab := oracleChallengeImpl_heq (A ++ₚ B) _root_.ProtocolSpec.challengeQueryImpl j
    change HEq _ ($ᵗ ((A ++ₚ B).Challenge round)) at hab
    rw [hidx] at hab
    exact (drawRight p q (draw (pSpec := A)) (fun _ => draw (pSpec := B))
      i path c hsplit).trans (hb.trans ((sample_heq_of_cast _
        (uniformSample_challenge_append_inr (pSpec₁ := A) r)).symm.trans hab.symm))

end Binius.Interaction
