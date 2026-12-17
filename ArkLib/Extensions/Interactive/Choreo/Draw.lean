/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib
  #1831 at 5a251bfcd05c708b9f46d423b8d368c1ab1fbac7
-/
module

public import ArkLib.Interactive.Choreo.Draw
public import ArkLib.Interactive.Security.RoundByRound.BadEvents

/-! # Uniform challenges across an appended protocol -/

@[expose] public section

namespace Interactive

open Choreo Interaction
open PFunctor FreeM OracleComp

namespace Choreo

/-- **Uniform evidence at a challenge or an oracle message** is the constructor of that move
applied to evidence for the continuation. At a challenge it also records the `SampleableType`
instance of the challenge type. -/
theorem uniform_next : ∀ {p : OracleProtocolSpec} (u : UniformChallenges p),
    match p, u with
    | .liftBind (.challenge C) next, h =>
      ∃ (inst : SampleableType C) (k : UniformChallenges (next ⟨⟩)),
        h = @UniformChallenges.challenge C inst _ k
    | .liftBind (.oracle X I) next, h =>
      ∃ k : UniformChallenges (next ⟨⟩), h = .oracle X I k
    | _, _ => True := by
  intro p u
  cases u with
  | challenge C k => exact ⟨_, k, rfl⟩
  | oracle X I k => exact ⟨k, rfl⟩
  | _ => trivial

/-- **Uniform evidence for an appended protocol splits** into evidence for the first protocol and
evidence for the second after each path of the first (`UniformChallenges.append`). -/
theorem split_uniform (p q : OracleProtocolSpec)
    (u : UniformChallenges (p.append fun _ => q)) :
    ∃ (v : UniformChallenges p) (w : FreeM.Path p → UniformChallenges q),
      u = v.append (p₂ := fun _ => q) w := by
  induction p with
  | pure x => exact ⟨.done, fun _ => u, rfl⟩
  | liftBind a next ih =>
    cases a with
    | message X =>
      cases u with
      | message _ k =>
        choose v w hw using fun x => ih x (k x)
        exact ⟨.message _ v, fun y => w y.1 y.2, congrArg (UniformChallenges.message X)
          (funext hw)⟩
    | oracle X I =>
      obtain ⟨k, rfl⟩ := uniform_next u
      obtain ⟨v, w, rfl⟩ := ih ⟨⟩ k
      exact ⟨.oracle _ _ v, fun y => w y.2, rfl⟩
    | challenge C =>
      obtain ⟨inst, k, rfl⟩ := uniform_next u
      obtain ⟨v, w, rfl⟩ := ih ⟨⟩ k
      exact ⟨@UniformChallenges.challenge C inst _ v, fun y => w y.2, rfl⟩

open scoped ENNReal in
/-- Bounds for any uniform draws compose, even when the suffix draw depends on the path. -/
theorem bounded_append_uniform {p q : OracleProtocolSpec}
    {b : BadEventTree oracleRoles p} {c : OracleTranscript p → BadEventTree oracleRoles q}
    {e : ChallengeNode oracleRoles p → ℝ≥0∞} {f : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hb : ∀ u : UniformChallenges p, b.Bounded ⟨u.draw⟩ e)
    (hc : ∀ tr (u : UniformChallenges q), (c tr).Bounded ⟨u.draw⟩ f)
    (u : UniformChallenges (p.append fun _ => q)) :
    (b.append (p₂ := fun _ => q) c).Bounded ⟨u.draw⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p (fun _ => q) e fun _ => f) := by
  obtain ⟨v, w, rfl⟩ := split_uniform p q u
  rw [UniformChallenges.draw_append]
  exact BadEventTree.bounded_append b c ⟨v.draw⟩ (fun t => ⟨(w t).draw⟩) e (fun _ => f)
    (hb v) fun t _ => hc t _

end Choreo

end Interactive
