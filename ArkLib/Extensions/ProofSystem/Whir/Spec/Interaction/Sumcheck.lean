/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland

The challenge definition and honest identities are adapted from
NethermindEth/ArkLibFri, branch Ferinko/newWhir,
revision 20d8b00d1aa47d366829a6a5281b9de9fda4dbd3.

The proof of the sumcheck challenge bound is a downstream contribution.
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.Folding.ListDecodability
public import ArkLib.Data.CodingTheory.ProximityGap.Folding.Multilinear
public import ArkLib.Data.Fin.Tuple.Lemmas
public import ArkLib.Data.MvPolynomial.Multilinear
public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.Extensions.ProofSystem.Whir.Spec.Interaction.Constraints
public import ArkLib.Extensions.ProofSystem.Whir.Spec.Interaction.Protocol
public import ArkLib.Extensions.ProofSystem.Whir.Spec.Shared.Collision

/-! # The sumcheck challenge in WHIR

For each nearby codeword at the current depth, lift its multilinear representative
to a full witness by ignoring the variables already fixed. The honest polynomial
for this witness and a message passing the Boolean check must differ if the input
state is false. Each candidate therefore contributes at most the sum of the two
degree bounds in bad challenges. Outside the MCA event, folding reflects block
lists, so these candidates cover every way to enter the next constrained code.
-/

@[expose]
public section Public

namespace Whir

namespace Spec

open Interactive Interactive.Choreo OracleComp MvPolynomial

variable {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {num_vars degZ degX : ℕ}

/-- `IsHonest` after `k` sumcheck rounds. -/
def roundRelation
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : ℕ) :
    Set
      ((SumcheckStatement F num_vars degZ degX k × (wordSlot F log_order).bundle.Data) ×
        WitnessPreSumcheck F num_vars) :=
  { x | IsHonest domain k x.1.1.1 x.1.1.1.target x.1.1.2 x.1.2 x.2.f_hat }

section Honest

open Finset

omit [DecidableEq F] in
private theorem eval_composed
    (f : F⦃≤ 1⦄[X Fin num_vars])
    (w : WeightPolynomial F num_vars degZ degX)
    (x : Fin num_vars → F) :
    (Witness.composePolynomials f w).val.eval x =
      w.val.eval (Fin.cases (f.val.eval x) x) := by
  simp only [Witness.composePolynomials, MvPolynomial.eval_eval₂]
  have he : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id F := by ext; simp
  rw [he, MvPolynomial.eval₂_id]
  congr 2
  funext i
  cases i using Fin.cases <;> simp

omit [DecidableEq F] in
/-- The round relation uses the canonical Boolean sumcheck relation and the WHIR encoding. -/
theorem isHonest_iff_sumcheck
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (i : Fin (num_vars + 1))
    (statement : Statement F num_vars degZ degX)
    (α : Fin i → F)
    (f : Fin (2 ^ log_order) → F)
    (w : WitnessPreSumcheck F num_vars) :
    (((statement, α), f), w) ∈ roundRelation domain i ↔
      f = encode domain w.f_hat ∧
      (((⟨statement.target, α⟩ : Sumcheck.Spec.StatementRound F num_vars i),
        fun _ ↦ Witness.composePolynomials w.f_hat statement.weightPolynomial), ()) ∈
          Sumcheck.Spec.relationRound F num_vars (degZ + degX) (booleanDomain F) i := by
  simp only [roundRelation, Set.mem_ofPred_eq, IsHonest, Sumcheck.Spec.relationRound]
  apply and_congr_right
  intro _
  refine iff_of_eq (congrArg (· = statement.target) ?_)
  refine Finset.sum_bij (fun b _ ↦ (booleanDomain F) ∘ b) ?_ ?_ ?_ ?_
  · intro b _
    exact Fintype.mem_piFinset.mpr fun j ↦ mem_map.mpr ⟨b j, mem_univ _, rfl⟩
  · intro a _ b _ hab
    exact funext fun j ↦ (booleanDomain F).injective (congrFun hab j)
  · intro x hx
    have hx' := Fintype.mem_piFinset.mp hx
    choose b _ hb using fun j ↦ mem_map.mp (hx' j)
    exact ⟨b, mem_univ _, funext hb⟩
  · intro b _
    rw [eval_composed]
    have he : (Fin.append α (booleanDomain F ∘ b) ∘
        Fin.cast (by omega : num_vars = i.val + (num_vars - i.val))) =
        (fun v : Fin num_vars ↦ if h : v.val < i.val then α ⟨v.val, h⟩
          else ((b ⟨v.val - i.val, by omega⟩).val : F)) := by
      funext v
      simp [Function.comp_def, Fin.append, Fin.addCases, booleanDomain]
      split <;> rfl
    rw [he]

omit [DecidableEq F] in
/-- The honest round polynomial passes the sumcheck check and keeps the relation. -/
theorem honest_sumcheckRound
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {k : Fin (num_vars + 1)}
    (j : Fin k)
    (statement : Statement F num_vars degZ degX)
    (α : Fin j → F)
    (f : Fin (2 ^ log_order) → F)
    (w : WitnessPreSumcheck F num_vars)
    (h_rel : (((statement, α), f), w) ∈ roundRelation domain j) :
    letI h :=
      Sumcheck.Spec.SingleRound.projectedRoundPolynomial F num_vars (degZ + degX)
        (booleanDomain F) (j.castLE (by omega)) α
        (Witness.composePolynomials w.f_hat statement.weightPolynomial)
    h.val.eval 0 + h.val.eval 1 = statement.target ∧
    ∀ a, ((({ statement with target := h.val.eval a }, Fin.snoc α a), f), w) ∈
      roundRelation domain (j + 1) := by
  let i : Fin num_vars := j.castLE (by omega)
  let p := Witness.composePolynomials w.f_hat statement.weightPolynomial
  let stmt : Sumcheck.Spec.StatementRound F num_vars i.castSucc := ⟨statement.target, α⟩
  obtain ⟨hf, hs⟩ := (isHonest_iff_sumcheck domain i.castSucc statement α f w).mp h_rel
  constructor
  · have he := Sumcheck.Spec.SingleRound.projected_sum_of_relationRound F num_vars
      (degZ + degX) (booleanDomain F) i stmt p hs
    have hlist := Multiset.sum_map_toList (univ.map (booleanDomain F)).1
      (fun x ↦ (Sumcheck.Spec.SingleRound.projectedRoundPolynomial F num_vars (degZ + degX)
        (booleanDomain F) i stmt.challenges p).val.eval x)
    change _ = ∑ a ∈ univ.map (booleanDomain F), _ at hlist
    have hsum := hlist.symm.trans he
    rw [Finset.sum_map, Fin.sum_univ_two] at hsum
    simpa [stmt, booleanDomain] using hsum
  · intro a
    apply (isHonest_iff_sumcheck domain i.succ _ _ _ _).mpr
    exact ⟨hf, Sumcheck.Spec.SingleRound.relationRound_projected_output F num_vars
      (degZ + degX) (booleanDomain F) i stmt p a⟩

open ProximityGap LinearMvExtension ReedSolomon

omit [DecidableEq F] in
private theorem foldMle_eq_subst
    (k : Fin (num_vars + 1)) (g : F⦃≤ 1⦄[X Fin num_vars]) (α : Fin k → F) :
    (foldMle k g α).val = g.val.aeval (fun i ↦
      if h : i.val < k.val then C (α ⟨i.val, h⟩) else
        MvPolynomial.X (⟨i.val - k.val, by omega⟩ : Fin (num_vars - k.val))) := by
  simp only [foldMle, Fin.vappend_eq_append, aeval_def]
  congr 1
  funext i
  simp [Fin.append, Fin.addCases]
  split <;> rfl

omit [DecidableEq F] in
/-- Evaluating the folded polynomial appends the evaluation point to the challenges. -/
theorem eval_foldMle
    (k : Fin (num_vars + 1)) (g : F⦃≤ 1⦄[X Fin num_vars]) (α : Fin k → F)
    (b : Fin (num_vars - k) → F) :
    (foldMle k g α).val.eval b =
      g.val.eval fun i ↦ if h : i.val < k.val then α ⟨i.val, h⟩
        else b ⟨i.val - k.val, by omega⟩ := by
  rw [foldMle_eq_subst, aeval_def, eval_eval₂]
  have he : (eval b).comp (algebraMap F (MvPolynomial (Fin (num_vars - k)) F)) = RingHom.id F :=
    by ext; simp
  rw [he, eval₂_id]
  congr 2
  funext i
  split <;> simp

/-- An honest word folds to the encoding of the partial evaluation. With no challenges,
the word and the evaluation domain are unchanged. -/
theorem fold_encode
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1)) (hd : num_vars ≤ log_order)
    (g : F⦃≤ 1⦄[X Fin num_vars]) (α : Fin k → F) :
    iteratedFoldWord domain (encode domain g) k α =
      encode (domain.subdomain k) (foldMle k g α) := by
  by_cases hk : k.val = 0
  · have hk' : k = 0 := Fin.ext hk
    subst k
    simp only [Fin.val_zero, Domain.CosetFftDomain.subdomain_zero_eq_self]
    funext i
    change g.val.eval (powPoint num_vars (domain i)) =
      (foldMle 0 g α).val.eval (powPoint num_vars (domain i))
    have he := eval_foldMle (0 : Fin (num_vars + 1)) g α (powPoint num_vars (domain i))
    simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero] at he
    exact he.symm
  · let : FoldingContext k.val num_vars log_order :=
      FoldingContext.mk' (by omega) (by omega) hd
    rw [iteratedFoldWord_eq_evalOnPoints_powAlgHom (g := g) (encode_eq_evalOnPoints domain g),
      encode_eq_evalOnPoints, foldMle_eq_subst]

end Honest

open Interactive Interactive.Choreo Interaction OracleComp LinearMvExtension Polynomial MvPolynomial
open PFunctor FreeM
open scoped NNReal ENNReal

section Definitions

/-- `Δ(Fold(f, α), CRS[F, L^(2^k), m - k, ŵ(Z, α, ·), σ]) ≤ δ`. -/
def roundLanguage
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (δ : ℝ≥0)
    (k : ℕ) :
    Set (SumcheckStatement F num_vars degZ degX k × (wordSlot F log_order).bundle.Data) :=
  { x |
    δᵣ(
      ProximityGap.iteratedFoldWord domain x.2 k x.1.2,
      ReedSolomon.constrainedCode
        (domain.subdomain k)
        (num_vars - k)
        (Utils.foldWeight x.1.1.weightPolynomial.val x.1.2)
        x.1.1.target
    ) ≤ δ }

end Definitions

section Challenges

variable [Fintype F] [SampleableType F]

variable (F degZ degX) in
/-- Sumcheck challenge (Theorem 5.2 items 1 and 4, Claim 5.3 of [ACFY24b]). -/
def SumcheckChallengeBound : Prop :=
  ∀ {log_order num_vars : ℕ}
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (j : ℕ)
    (δ ℓ err : ℝ≥0)
    (_h_domain : num_vars ≤ log_order)
    (_h_j : j < num_vars)
    (_h_list : Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain j : Fin (2 ^ (log_order - j)) ↪ F) (2 ^ (num_vars - j)) :
        Set (Fin (2 ^ (log_order - j)) → F)) δ ℓ)
    (_h_mca : CoreDefinitions.mcaError (CoreDefinitions.univariatePowersGenerator F 1)
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) δ ≤ err)
    (_h_rate : δ < 1 - (LinearCode.rate
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) : ℝ≥0))
    (statement : Statement F num_vars degZ degX)
    (α : Fin j → F)
    (f : Fin (2 ^ log_order) → F)
    (h : Polynomial.degreeLE F (degZ + degX : ℕ))
    (_h_state : ((statement, α), f) ∉ roundLanguage domain δ j),
    Pr{let a ← $ᵗ F}[
      h.val.eval 0 + h.val.eval 1 = statement.target ∧
      (({ statement with target := h.val.eval a }, Fin.snoc α a), f) ∈
        roundLanguage domain δ (j + 1)] ≤
      (sumcheckError F degZ degX ℓ err : ℝ≥0)

end Challenges

open Finset MvPolynomial ReedSolomon OracleComp ProximityGap
open Domain CosetFftDomain CosetFftDomainClass LinearMvExtension
open scoped ENNReal NNReal

variable {F : Type} [Field F] [DecidableEq F] {n m j d e : ℕ}

/-- An honest transcript supplies a constrained codeword at its current depth. -/
private theorem honest_mem_constraint (D : SmoothCosetFftDomain n F) (hm : m ≤ n)
    (hj : j ≤ m) (s : Statement F m d e) (α : Fin j → F) (g : F⦃≤ 1⦄[X Fin m])
    (hs : (((s, α), encode D g), (⟨g⟩ : WitnessPreSumcheck F m)) ∈ roundRelation D j) :
    iteratedFoldWord D (encode D g) j α ∈
      constrainedCode (D.subdomain j) (m - j) (Utils.foldWeight s.weightPolynomial.val α)
        s.target := by
  have hfold := fold_encode D (⟨j, by omega⟩ : Fin (m + 1)) hm g α
  rw [hfold]
  apply encoded_constraint _ (Nat.sub_le_sub_right hm _)
  unfold weightConstraint toWeightAssignment
  simp only [eval_foldWeight, eval_foldMle (⟨j, by omega⟩ : Fin (m + 1)) g α]
  exact hs.2

/-- Every candidate at depth `j` is the fold of an encoding. The lift ignores the first
`j` coordinates, so it works for any earlier challenges. -/
private theorem lift_candidate (D : SmoothCosetFftDomain n F) (hm : m ≤ n)
    (hj : j ≤ m) (α : Fin j → F) (u : Fin (2 ^ (n - j)) → F)
    (hu : u ∈ ReedSolomon.code (D.subdomain j : Fin (2 ^ (n - j)) ↪ F) (2 ^ (m - j))) :
    ∃ g : F⦃≤ 1⦄[X Fin m], iteratedFoldWord D (encode D g) j α = u := by
  let t : Fin (m - j) → Fin m := fun i ↦ ⟨j + i.val, by omega⟩
  have ht : Function.Injective t := by
    intro i i' h
    have h' := congrArg Fin.val h
    simp only [t] at h'
    omega
  let p := codewordMle (D.subdomain j) (m - j) u
  have hp : p ∈ F⦃≤ 1⦄[X Fin (m - j)] := codewordMle_multilinear _ hu
  have hg : rename t p ∈ F⦃≤ 1⦄[X Fin m] := by
    refine (mem_restrictDegree_iff_degreeOf_le _ _).mpr fun i ↦ ?_
    by_cases hi : degreeOf i (rename t p) = 0
    · simp [hi]
    obtain ⟨a, _, rfl⟩ := mem_vars_rename t p (mem_vars_iff_degreeOf_ne_zero.mpr hi)
    rw [degreeOf_rename_of_injective ht]
    exact (mem_restrictDegree_iff_degreeOf_le _ _).mp hp a
  let g : F⦃≤ 1⦄[X Fin m] := ⟨_, hg⟩
  refine ⟨g, ?_⟩
  let k : Fin (m + 1) := ⟨j, by omega⟩
  rw [fold_encode D k hm g α]
  funext i
  change (foldMle k g α).val.eval (powPoint (m - j) (D.subdomain j i)) = u i
  rw [eval_foldMle k g α, show g.val = rename t p from rfl, eval_rename]
  refine Eq.trans ?_ ((eval_codewordMle _ hu (D.subdomain j i)).trans
    (toPolynomial_eval_at_domain (domain := (D.subdomain j : Fin (2 ^ (n - j)) ↪ F))
      (i := i) (c := ⟨u, hu⟩)))
  change _ = p.eval _
  congr 2
  funext b
  simp [t, k]

omit [DecidableEq F] in
private theorem target_unique (D : SmoothCosetFftDomain n F)
    {u : Fin (2 ^ n) → F} {w : MvPolynomial (Fin (m + 1)) F} {a b : F}
    (ha : u ∈ constrainedCode D m w a) (hb : u ∈ constrainedCode D m w b) : a = b := by
  obtain ⟨_, h⟩ := ha
  obtain ⟨_, h'⟩ := hb
  exact h.symm.trans h'

/-- A nearby candidate cannot supply the target in a false input state. Its honest
round polynomial therefore differs from any message passing the Boolean check. -/
private theorem candidate_roots [Fintype F] (D : SmoothCosetFftDomain n F) (hm : m ≤ n)
    (hj : j < m) (s : Statement F m d e) (α : Fin j → F)
    (h : Polynomial.degreeLE F (d + e : ℕ))
    (hc : h.val.eval 0 + h.val.eval 1 = s.target)
    (u : Fin (2 ^ (n - j)) → F)
    (hu : u ∈ ReedSolomon.code (D.subdomain j : Fin (2 ^ (n - j)) ↪ F) (2 ^ (m - j)))
    (hfalse : u ∉ constrainedCode (D.subdomain j) (m - j)
      (Utils.foldWeight s.weightPolynomial.val α) s.target) :
    let bad := fun a ↦ foldWord (D.subdomain j) u 1 a ∈
      constrainedCode (D.subdomain (j + 1)) (m - (j + 1))
        (Utils.foldWeight s.weightPolynomial.val (Fin.snoc α a)) (h.val.eval a)
    letI := Classical.propDecidable
    (univ.filter bad).card ≤ d + e := by
  classical
  obtain ⟨g, rfl⟩ := lift_candidate D hm hj.le α u hu
  obtain ⟨σ, hσ⟩ : ∃ σ : F,
      ((({s with target := σ}, α), encode D g), (⟨g⟩ : WitnessPreSumcheck F m)) ∈
        roundRelation D j := by
    simp only [roundRelation, Set.mem_ofPred_eq, IsHonest]
    exact ⟨_, trivial, rfl⟩
  have hne : σ ≠ s.target := by
    intro he
    apply hfalse
    exact he ▸ honest_mem_constraint D hm hj.le {s with target := σ} α g hσ
  obtain ⟨hs, ho⟩ := honest_sumcheckRound D (k := Fin.last m) (⟨j, hj⟩ : Fin m)
    {s with target := σ} α (encode D g) ⟨g⟩ hσ
  let p := Sumcheck.Spec.SingleRound.projectedRoundPolynomial F m (d + e)
    (booleanDomain F) ⟨j, hj⟩ α (Witness.composePolynomials g s.weightPolynomial)
  change p.val.eval 0 + p.val.eval 1 = σ at hs
  have hdiff : p.val - h.val ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he, hc] at hs
    exact hne hs.symm
  have hdeg : (p.val - h.val).natDegree ≤ d + e :=
    Polynomial.natDegree_le_of_degree_le ((Polynomial.degree_sub_le _ _).trans
      (max_le (Polynomial.mem_degreeLE.mp p.property) (Polynomial.mem_degreeLE.mp h.property)))
  refine le_trans ?_ (le_trans (Multiset.toFinset_card_le (p.val - h.val).roots)
    ((Polynomial.card_roots' _).trans hdeg))
  refine card_le_card fun a ha ↦ ?_
  have hh := (mem_filter.mp ha).2
  have hout := honest_mem_constraint D hm hj
    {s with target := p.val.eval a} (Fin.snoc α a) g (ho a)
  rw [iteratedFoldWord_succ'] at hout
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hout
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff, Polynomial.IsRoot.def,
    Polynomial.eval_sub, sub_eq_zero]
  exact target_unique _ hout hh

omit [Field F] in
private theorem nearby_word {ι : Type} [Fintype ι] [Nonempty ι]
    (f : ι → F) (C : Set (ι → F)) {δ : ℝ≥0} (h : δᵣ(f, C) ≤ δ) :
    ∃ v ∈ C, ((δᵣ(f, v) : ℚ≥0) : ℝ≥0) ≤ δ := by
  by_cases he : C = ∅
  · rw [he, Code.relDistFromCode_of_empty] at h
    exact (ENNReal.coe_ne_top (top_unique h)).elim
  have : Nonempty C := Set.nonempty_iff_ne_empty.mpr he |>.to_subtype
  let v := Code.pickRelClosestCodeword_of_Nonempty_Code C f
  rw [Code.relDistFromPickRelClosestCodeword_of_Nonempty_Code] at h
  exact ⟨v, v.property, ENNReal.coe_le_coe.mp h⟩

open CoreDefinitions BlockRelDistance

/-- Except on the MCA event, every nearby folded word comes from an ordinary nearby
codeword before folding. Block agreement is only needed inside the reflection argument. -/
private theorem reflection [SampleableType F] (D : SmoothCosetFftDomain n F)
    (hm : m ≤ n) (hpos : 1 ≤ m) (f : Fin (2 ^ n) → F) (δ err : ℝ≥0)
    (hmca : mcaError (univariatePowersGenerator F 1)
      (ReedSolomon.code (D.subdomain 1 : Fin (2 ^ (n - 1)) ↪ F) (2 ^ (m - 1))) δ ≤ err)
    (hr : δ < 1 - (LinearCode.rate
      (ReedSolomon.code (D.subdomain 1 : Fin (2 ^ (n - 1)) ↪ F) (2 ^ (m - 1))) : ℝ≥0)) :
    Pr{let a ← $ᵗ F}[
      ∃ v ∈ ReedSolomon.code (D.subdomain 1 : Fin (2 ^ (n - 1)) ↪ F) (2 ^ (m - 1)),
        ((δᵣ(foldWord D f 1 a, v) : ℚ≥0) : ℝ≥0) ≤ δ ∧
        ¬ ∃ u ∈ Code.closeCodewordsRel
          (ReedSolomon.code (D : Fin (2 ^ n) ↪ F) (2 ^ m) : Set (Fin (2 ^ n) → F)) f δ,
          foldWord D u 1 a = v] ≤ err := by
  let C := ReedSolomon.code (D.subdomain 1 : Fin (2 ^ (n - 1)) ↪ F) (2 ^ (m - 1))
  let G := univariatePowersGenerator F 1
  let ε := fun r : unitInterval ↦ (mcaError G C r.val).toNNReal
  have hG : IsMCAGenerator G ε C := fun r ↦
    (ENNReal.coe_toNNReal (mcaError_ne_top G C r.val)).symm.le
  let : FoldingContext 1 m n := FoldingContext.mk' le_rfl hpos hm
  have h := folding_reflects_balls (ω := D) (f := f) (k := 1) (d := m) hG hr
  dsimp only [ε, Nat.reduceSub] at h
  rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal (mcaError_ne_top _ _ _)] at h
  refine (prEvent_mono _ _ _ ?_).trans (h.trans hmca)
  rintro a ⟨v, hv, hd, hbad⟩ hEq
  rw [blockRelDistanceBall_zero] at hEq
  obtain ⟨u, hu, he⟩ := Set.ext_iff.mp hEq v |>.mp ⟨hv, hd⟩
  exact hbad ⟨u, listBlock_subset_listHamming _ _ hu, he⟩

/-- At most `d + e` challenges per nearby candidate can rescue a false claim. The
additional term in the WHIR schedule is harmless. The only other charge is MCA. -/
theorem sumcheck_challenge_spec [Fintype F] [SampleableType F] :
    SumcheckChallengeBound F d e := by
  classical
  intro n m D j δ ℓ err hm hj hl hmca hr s α f h hfalse
  let x := iteratedFoldWord D f j α
  let C : Set (Fin (2 ^ (n - j)) → F) :=
    ReedSolomon.code (D.subdomain j : Fin (2 ^ (n - j)) ↪ F) (2 ^ (m - j))
  let L := Code.closeCodewordsRel C x δ
  let T := (Set.toFinite L).toFinset
  let bad := fun (u : Fin (2 ^ (n - j)) → F) (a : F) ↦
    h.val.eval 0 + h.val.eval 1 = s.target ∧
    foldWord (D.subdomain j) u 1 a ∈
      constrainedCode (D.subdomain (j + 1)) (m - (j + 1))
        (Utils.foldWeight s.weightPolynomial.val (Fin.snoc α a)) (h.val.eval a)
  have hc : (univ.filter fun a ↦ ∃ u ∈ T, bad u a).card ≤ T.card * (d + e) := by
    refine card_filter_exists_le T bad fun u hu ↦ ?_
    have hu' := Code.mem_closeCodewordsRel_iff.mp ((Set.toFinite L).mem_toFinset.mp hu)
    by_cases hp : h.val.eval 0 + h.val.eval 1 = s.target
    · simp only [bad, hp, true_and]
      refine candidate_roots D hm hj s α h hp u hu'.1 ?_
      intro hmem
      apply hfalse
      refine (Code.relDistFromCode_le_relDist_to_mem x u hmem).trans ?_
      exact ENNReal.coe_le_coe.mpr (by exact_mod_cast hu'.2)
    · simp [bad, hp]
  have hlist : (T.card : ℝ≥0) ≤ ℓ := by
    have hbound := (Code.isListDecodable_iff_forall_ncard_le.mp hl x).2
    change (L.ncard : ℝ) ≤ ℓ at hbound
    rw [Set.ncard_eq_toFinset_card L (Set.toFinite L)] at hbound
    exact_mod_cast hbound
  have hp : Pr{let a ← $ᵗ F}[∃ u ∈ T, bad u a] ≤
      ↑(((d + e + 1 : ℕ) : ℝ≥0) * ℓ / Fintype.card F) := by
    rw [SampleableType.prEvent_uniformSample, ENNReal.coe_div (by positivity),
      ENNReal.coe_natCast]
    refine ENNReal.div_le_div_right ((Nat.cast_le.mpr hc).trans ?_) _
    rw [Nat.cast_mul, mul_comm, ENNReal.coe_mul, ENNReal.coe_natCast]
    apply mul_le_mul' (Nat.cast_le.mpr (Nat.le_succ _))
    exact_mod_cast hlist
  have hsub : (D.subdomain j).subdomain 1 = D.subdomain (j + 1) :=
    subdomain_subdomain_one
  have hemb := congrArg (fun A : SmoothCosetFftDomain (n - j - 1) F ↦
    (A : Fin (2 ^ (n - j - 1)) ↪ F)) hsub
  rw [← hemb] at hmca hr
  have hreflect := reflection (m := m - j) (D.subdomain j) (by omega) (by omega) x δ err hmca hr
  rw [sumcheckError, ENNReal.coe_add]
  refine (prEvent_mono _ _ _ ?_).trans ((prEvent_or_le _ _ _).trans (add_le_add hp hreflect))
  rintro a ⟨hcheck, hout⟩
  apply or_iff_not_imp_right.mpr
  intro hgood
  obtain ⟨v, hv, hd⟩ := nearby_word _ _ hout
  change v ∈ constrainedCode (D.subdomain (j + 1)) (m - (j + 1))
    (Utils.foldWeight s.weightPolynomial.val (Fin.snoc α a)) (h.val.eval a) at hv
  change ((δᵣ(iteratedFoldWord D f (j + 1) (Fin.snoc α a), v) : ℚ≥0) : ℝ≥0) ≤ δ at hd
  rw [iteratedFoldWord_succ'] at hd
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hd
  have hv' := hv.choose
  rw [← hemb] at hv'
  obtain ⟨u, hu, he⟩ := not_not.mp (fun hh ↦ hgood ⟨v, hv', hd, hh⟩)
  exact ⟨u, (Set.toFinite L).mem_toFinset.mpr hu, hcheck, he.symm ▸ hv⟩

end Spec

end Whir

end Public
