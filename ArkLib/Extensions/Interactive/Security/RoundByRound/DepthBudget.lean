/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks

Adapted from frederik12321/ArkLib at 1422398ecd06b83997599e8f521dfda5302ca85d.
-/
import ArkLib.Interactive.Security.RoundByRound.MeasuredExtraction

/-!
# Depth bounds for a measured extraction

A cap on the length of the actual interaction replaces its per-transcript length in the
budget whenever the step cost is nonnegative. The root and leaf costs are retained.
-/

universe uA

namespace Interactive.KnowledgeStateFunction.MeasuredStages

open Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly}
  {protocol : FreeM P Unit} {StmtIn : Type} {WitIn : StmtIn → Type}
  {W : StmtIn → Generic.Transcript roles protocol → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
  {F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput}
  {ω : Type} [AddCommMonoid ω] [PartialOrder ω] [IsOrderedAddMonoid ω]

/-- Bound the actual extraction budget at a specified transcript depth cap. -/
theorem programAlong_budget_le_of_length_le (stages : MeasuredStages F ω)
    {rootBound stepBound leafBound : ω}
    (h : stages.BudgetAtMost rootBound stepBound leafBound) (nonneg : 0 ≤ stepBound)
    (stmt : StmtIn) (tr : Generic.Transcript roles protocol) {depth : ℕ}
    (length_le : (completeSpine roles tr).length ≤ depth) :
    (stages.programAlong stmt tr).budget ≤ leafBound + depth • stepBound + rootBound :=
  (stages.programAlong_budget_le h stmt tr).trans <|
    add_le_add (add_le_add le_rfl (nsmul_le_nsmul_left nonneg length_le)) le_rfl

/-- Transfer the depth budget to every execution of the composed extraction program. -/
theorem programAlong_costAtMost_of_length_le (stages : MeasuredStages F ω)
    {rootBound stepBound leafBound : ω}
    (h : stages.BudgetAtMost rootBound stepBound leafBound) (nonneg : 0 ≤ stepBound)
    (stmt : StmtIn) (tr : Generic.Transcript roles protocol) {depth : ℕ}
    (length_le : (completeSpine roles tr).length ≤ depth) :
    (stages.programAlong stmt tr).program.CostAtMost (leafBound + depth • stepBound + rootBound) :=
  (stages.programAlong stmt tr).costAtMost.mono <|
    stages.programAlong_budget_le_of_length_le h nonneg stmt tr length_le

end Interactive.KnowledgeStateFunction.MeasuredStages

#print axioms Interactive.KnowledgeStateFunction.MeasuredStages.programAlong_costAtMost_of_length_le
