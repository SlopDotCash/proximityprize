/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L11TowerQuadraticRecursion

/-!
# S16 lane 11: no recursion-only barrier along the 2-power tower

Swarm 2026-12-16, lane 11, second pass.  Companion of `_S16L11TowerQuadraticRecursion`,
which proves the exact cross-level recursion (`sum_parent_shifted_coset`,
`child_quadratic`) and the one-sided estimate `norm_child_le_parent_barrier`.

Question: can the recursion give an upper bound on `max_b |S_b|` that *improves with depth*
in the tower?  Answer, in two independent forms, both proved here without hypotheses beyond
those displayed.

## §1 Local form: the best bound from parent-level norms never decreases

A "local" downward step bounds the children of a parent from a bound `s` on the parent
period and a bound `X` on the sibling product (equivalently, by
`sum_parent_shifted_coset`, on the shifted-coset sum).

* `child_worst_case` : for all `s, X ≥ 0` the pair `a, b = (s ± √(s² + 4X))/2` has
  `a + b = s`, `a b = -X` and `max |a| |b| = (s + √(s² + 4X))/2`; so the estimate of
  `norm_child_le_parent_barrier` is attained.
* `barrier_optimal` : every bound `B` valid for all real pairs with `|a + b| ≤ s`,
  `|a b| ≤ X` satisfies `B ≥ (s + √(s² + 4X))/2 ≥ s`.
* `iterated_local_bound_ge` : along any chain of levels, if each `B (j+1)` is a valid local
  bound from `(B j, X j)`, then `B j ≥ B 0` for every `j`: the absolute bound cannot
  decrease with depth, whatever the product bounds `X j ≥ 0` are (even `X j = 0`).  In
  square-root-scale units (`B = c √m` at level `m`) the constant grows by at least `√2`
  per level (`relative_constant_inflates`).
* `barrier_inflation_attained` : the `(√2 + √6)/2` inflation of `barrier_inflation` is
  attained, so that lemma is sharp.

## §2 Global form: the identity package has a saturated model

Every identity of `_S16L11TowerQuadraticRecursion` is proved for an arbitrary commutative
ring, finite multiplicative subgroup and additive character.  `saturated_model` exhibits,
for every prime `p` and every multiplicative subgroup `H₀ ⊆ 𝔽_p^×` (so every level
`μ_m ⊂ 𝔽_p^×` of a 2-power tower at once), a finite field `F = 𝔽_{p²}`, a *primitive*
additive character `ψ` of `F` (the trace character), and one `b ≠ 0` with
`S_b = |H₀|` for every such `H₀`: the trivial bound is attained at a nonzero frequency at
every level simultaneously.  The images of `H₀` are multiplicative subgroups of `F`, so all
the tower identities and the barrier estimate hold verbatim in this model.

Consequence (stated, not formalised as a meta-theorem): no argument whose inputs are the
tower identities, the subgroup and tower hypotheses, nontriviality (even primitivity) of
`ψ` and `b ≠ 0` can bound `max_{b ≠ 0} |S_b|` below `|H|`.  A successful argument must use
something that separates `𝔽_p` from a trace-zero line of `𝔽_{p²}`: that `F = 𝔽_p` is a prime
field (`b H ⊄ ker ψ` for `b ≠ 0`), quantitatively a Gauss-sum / Weil input or a
relation-count input.

## Not proven here

No bound on any period.  These are obstructions for one proof strategy.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.S16L11TowerBarrierNoGo

open Finset
open ArkLib.ProximityGap.Frontier.S16L11TowerQuadraticRecursion

/-! ## §1 Local sharpness -/

/-- The worst child given a parent value `s ≥ 0` and a sibling product `-X ≤ 0`. -/
theorem child_worst_case (s X : ℝ) (hs : 0 ≤ s) (hX : 0 ≤ X) :
    ∃ a b : ℝ, a + b = s ∧ a * b = -X ∧
      max |a| |b| = (s + Real.sqrt (s ^ 2 + 4 * X)) / 2 := by
  set r := Real.sqrt (s ^ 2 + 4 * X) with hr
  have hr2 : r ^ 2 = s ^ 2 + 4 * X := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  refine ⟨(s + r) / 2, (s - r) / 2, by ring, by nlinarith [hr2], ?_⟩
  rw [max_abs_eq_half_parallelogram]
  have e1 : (s + r) / 2 + (s - r) / 2 = s := by ring
  have e2 : (s + r) / 2 - (s - r) / 2 = r := by ring
  rw [e1, e2, abs_of_nonneg hs, abs_of_nonneg hr0]

/-- The barrier value is at least the parent bound. -/
theorem barrier_ge_parent (s X : ℝ) (hX : 0 ≤ X) :
    s ≤ (s + Real.sqrt (s ^ 2 + 4 * X)) / 2 := by
  have : s ≤ Real.sqrt (s ^ 2 + 4 * X) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

/-- **Optimality of the local barrier.**  Any bound valid for all real sibling pairs with
`|a + b| ≤ s` and `|a b| ≤ X` is at least `(s + √(s² + 4X))/2`, hence at least `s`. -/
theorem barrier_optimal (s X B : ℝ) (hs : 0 ≤ s) (hX : 0 ≤ X)
    (hB : ∀ a b : ℝ, |a + b| ≤ s → |a * b| ≤ X → max |a| |b| ≤ B) :
    (s + Real.sqrt (s ^ 2 + 4 * X)) / 2 ≤ B ∧ s ≤ B := by
  obtain ⟨a, b, hab, hprod, hmax⟩ := child_worst_case s X hs hX
  have h1 : |a + b| ≤ s := by rw [hab, abs_of_nonneg hs]
  have h2 : |a * b| ≤ X := by rw [hprod, abs_neg, abs_of_nonneg hX]
  have := hB a b h1 h2
  rw [hmax] at this
  exact ⟨this, le_trans (barrier_ge_parent s X hX) this⟩

/-- **No depth gain.**  If at every level `j` the bound `B (j+1)` is valid for all sibling
pairs whose parent is bounded by `B j` and whose product is bounded by `X j ≥ 0`, then the
bounds never drop below the starting one. -/
theorem iterated_local_bound_ge (B X : ℕ → ℝ) (hX : ∀ j, 0 ≤ X j) (h0 : 0 ≤ B 0)
    (hvalid : ∀ j, ∀ a b : ℝ, |a + b| ≤ B j → |a * b| ≤ X j → max |a| |b| ≤ B (j + 1)) :
    ∀ j, B 0 ≤ B j := by
  intro j
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have hj : 0 ≤ B j := le_trans h0 ih
    exact le_trans ih (barrier_optimal (B j) (X j) (B (j + 1)) hj (hX j) (hvalid j)).2

/-- In square-root-scale units: if the parent level `2m` is bounded by `c √(2m)` and a local
step returns `B` at level `m`, then `B > c √m`; the relative constant inflates by at least
`√2` per level, for every product bound `X ≥ 0`. -/
theorem relative_constant_inflates (c m X B : ℝ) (hc : 0 < c) (hm : 0 < m) (hX : 0 ≤ X)
    (hB : ∀ a b : ℝ, |a + b| ≤ c * Real.sqrt (2 * m) → |a * b| ≤ X → max |a| |b| ≤ B) :
    Real.sqrt 2 * (c * Real.sqrt m) ≤ B ∧ c * Real.sqrt m < B := by
  have hs : 0 ≤ c * Real.sqrt (2 * m) := by positivity
  have hle := (barrier_optimal _ X B hs hX hB).2
  have e : c * Real.sqrt (2 * m) = Real.sqrt 2 * (c * Real.sqrt m) := by
    rw [Real.sqrt_mul (by norm_num) m]; ring
  rw [e] at hle
  refine ⟨hle, lt_of_lt_of_le ?_ hle⟩
  have h2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < c * Real.sqrt m := mul_pos hc (Real.sqrt_pos.mpr hm)
  nlinarith

/-- The inflation constant of `barrier_inflation` is attained. -/
theorem barrier_inflation_attained (X : ℝ) (hX : 0 ≤ X) :
    ∃ a b : ℝ, |a + b| ≤ Real.sqrt (2 * X) ∧ |a * b| ≤ X ∧
      max |a| |b| = (Real.sqrt 2 + Real.sqrt 6) / 2 * Real.sqrt X := by
  have hs : 0 ≤ Real.sqrt (2 * X) := Real.sqrt_nonneg _
  obtain ⟨a, b, hab, hprod, hmax⟩ := child_worst_case (Real.sqrt (2 * X)) X hs hX
  refine ⟨a, b, by rw [hab, abs_of_nonneg hs], by rw [hprod, abs_neg, abs_of_nonneg hX], ?_⟩
  rw [hmax]
  have e1 : Real.sqrt (2 * X) ^ 2 + 4 * X = 6 * X := by
    rw [Real.sq_sqrt (by positivity)]; ring
  rw [e1, Real.sqrt_mul (by norm_num) X, Real.sqrt_mul (by norm_num) X]
  ring

/-! ## §2 The saturated model: `𝔽_{p²}` with the trace character -/

section Model

variable (p : ℕ) [Fact p.Prime]

/-- A nonzero element of trace zero in `𝔽_{p²}`. -/
theorem exists_ne_zero_trace_eq_zero :
    ∃ b : GaloisField p 2, b ≠ 0 ∧ Algebra.trace (ZMod p) (GaloisField p 2) b = 0 := by
  have hlt : Module.finrank (ZMod p) (ZMod p) <
      Module.finrank (ZMod p) (GaloisField p 2) := by
    rw [Module.finrank_self, GaloisField.finrank p (by norm_num)]
    norm_num
  have hker := LinearMap.ker_ne_bot_of_finrank_lt
    (f := Algebra.trace (ZMod p) (GaloisField p 2)) hlt
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨b, hb0, hb⟩

open Classical in
/-- The image of a multiplicative subgroup of `𝔽_p` in `𝔽_{p²}` is a multiplicative subgroup. -/
theorem isMulSubgroup_image {H₀ : Finset (ZMod p)} (h : IsMulSubgroup H₀) :
    IsMulSubgroup (H₀.image (algebraMap (ZMod p) (GaloisField p 2))) where
  one_mem := Finset.mem_image.mpr ⟨1, h.one_mem, map_one _⟩
  mul_mem := by
    intro u hu v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨x * y, h.mul_mem x hx y hy, map_mul _ _ _⟩
  exists_inv := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, hxy⟩ := h.exists_inv x hx
    exact ⟨algebraMap _ _ y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, by rw [← map_mul, hxy, map_one]⟩

open Classical in
/-- The image has the same cardinality. -/
theorem card_image_algebraMap (H₀ : Finset (ZMod p)) :
    (H₀.image (algebraMap (ZMod p) (GaloisField p 2))).card = H₀.card :=
  Finset.card_image_of_injective _ (algebraMap (ZMod p) (GaloisField p 2)).injective

open Classical in
/-- At a trace-zero frequency every period of a subgroup of `𝔽_p` is maximal. -/
theorem subgroupSum_traceChar_eq_card {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (H₀ : Finset (ZMod p)) {b : GaloisField p 2}
    (hb : Algebra.trace (ZMod p) (GaloisField p 2) b = 0) :
    subgroupSum (AddChar.traceChar (GaloisField p 2) hζ)
      (H₀.image (algebraMap (ZMod p) (GaloisField p 2))) b = (H₀.card : ℂ) := by
  unfold subgroupSum
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ)), Finset.sum_const, nsmul_eq_mul, mul_one,
    card_image_algebraMap]
  intro w hw
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
  rw [AddChar.traceChar_apply_eq_one_iff, mul_comm, ← Algebra.smul_def, map_smul, hb,
    smul_zero]

open Classical in
/-- **Saturated model of the tower identities.**  For every prime `p` there are a primitive
additive character `ψ` of the finite field `𝔽_{p²}` and a frequency `b ≠ 0` such that, for
every multiplicative subgroup `H₀` of `𝔽_p` (every level of a 2-power tower inside `𝔽_p^×`
at once), the image `H` of `H₀` is a multiplicative subgroup of `𝔽_{p²}` of the same size and
`S_b = |H₀|`; for a tower step `ζ₀ ∈ 𝔽_p` with `ζ₀² ∈ H₀` the parent period at `b` is
`2 |H₀|`.  All identities of `_S16L11TowerQuadraticRecursion` hold in this model, so they
cannot by themselves bound a period at a nonzero frequency below the trivial bound. -/
theorem saturated_model {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    AddChar.IsPrimitive (AddChar.traceChar (GaloisField p 2) hζ) ∧
    ∃ b : GaloisField p 2, b ≠ 0 ∧
      ∀ H₀ : Finset (ZMod p), IsMulSubgroup H₀ →
        IsMulSubgroup (H₀.image (algebraMap (ZMod p) (GaloisField p 2))) ∧
        (H₀.image (algebraMap (ZMod p) (GaloisField p 2))).card = H₀.card ∧
        subgroupSum (AddChar.traceChar (GaloisField p 2) hζ)
          (H₀.image (algebraMap (ZMod p) (GaloisField p 2))) b = (H₀.card : ℂ) ∧
        ∀ ζ₀ : ZMod p, ζ₀ * ζ₀ ∈ H₀ →
          parentSum (AddChar.traceChar (GaloisField p 2) hζ)
            (H₀.image (algebraMap (ZMod p) (GaloisField p 2)))
            (algebraMap (ZMod p) (GaloisField p 2) ζ₀) b = 2 * (H₀.card : ℂ) := by
  refine ⟨AddChar.isPrimitive_traceChar hζ, ?_⟩
  obtain ⟨b, hb0, hb⟩ := exists_ne_zero_trace_eq_zero p
  refine ⟨b, hb0, fun H₀ hH₀ => ⟨isMulSubgroup_image p hH₀, card_image_algebraMap p H₀,
    subgroupSum_traceChar_eq_card p hζ H₀ hb, fun ζ₀ _ => ?_⟩⟩
  have hbζ : Algebra.trace (ZMod p) (GaloisField p 2)
      (b * algebraMap (ZMod p) (GaloisField p 2) ζ₀) = 0 := by
    rw [mul_comm, ← Algebra.smul_def, map_smul, hb, smul_zero]
  unfold parentSum
  rw [subgroupSum_traceChar_eq_card p hζ H₀ hb, subgroupSum_traceChar_eq_card p hζ H₀ hbζ]
  ring

end Model

#print axioms child_worst_case
#print axioms barrier_ge_parent
#print axioms barrier_optimal
#print axioms iterated_local_bound_ge
#print axioms relative_constant_inflates
#print axioms barrier_inflation_attained
#print axioms exists_ne_zero_trace_eq_zero
#print axioms subgroupSum_traceChar_eq_card
#print axioms saturated_model

end ArkLib.ProximityGap.Frontier.S16L11TowerBarrierNoGo
