/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Data.CodingTheory.ProximityGap.SubgroupGaussSumSecondMoment

/-!
# Swarm 2026-12-16, lane 14: the Kopparty–Tamo coset graph has an abelian spectrum

Kopparty–Tamo, *Algebraic Expander Codes* (arXiv 2603.24788), take a translation subgroup `G`
and a scaling subgroup `H` of `AGL(1, F)` and prove that the bipartite coset graph of
`A = ⟨G, H⟩ = S ⋊ H` is a spectral expander.  Their Section 3 reduces the two-step operator to

`(T*T f)(s) = E_{g ∈ G, h ∈ H} f (s + h⁻¹ g)`  (their equation (12)),

a convolution operator on the *additive* group `S`.  This file records, for an arbitrary finite
field and arbitrary finite sets `T` (translations) and `H` (scalings), what that operator is in
the repository's own vocabulary (`eta ψ G b = ∑ y ∈ G, ψ (b * y)`, the Gauss period):

* `ktWalk_addChar` : every additive character `s ↦ ψ (a s)` is an eigenfunction, with eigenvalue
  `ktEigen ψ T H a = ∑ g ∈ T, eta ψ H⁻¹ (a g)`.  The non-commutative group contributes nothing to
  the spectrum beyond additive Fourier analysis.
* `ktEigen_pair` / `eta_eq_ktEigen_insert_sub` : for the two-point translation set `{0, 1}` the
  eigenvalue is `|H| + η_a`; more generally consecutive translation sets differ by one period.
  So a bound on the second eigenvalue of the sparsest coset walk *is* a Gauss-period bound and
  conversely (`pair_gap_iff_period_bound`): no expansion proof for this graph can be easier than
  the character-sum bound it is supposed to replace.
* `norm_ktEigen_le` : the general form of their Proposition 3.3 (`σ₂² ≤ 1/p + M/|H|`).
* `sum_ktEigen_pow` : the trace method on this graph is an exact relation count,
  `∑_a ktEigen(a)^k = q · #{(g_i, h_i)_{i<k} : ∑ h_i⁻¹ g_i = 0}`; for `T = {0, 1}` this is the
  binomial transform of the zero-sum counts of `H⁻¹`, i.e. of the moment ladder already in
  tree.  The trace method therefore is the moment method, not an independent certificate.

## Scope

These are exact identities, valid over every finite field.  They do **not** bound any Gauss
period.  Kopparty–Tamo's own instances avoid the thin range: either `H = F_{p^m}^×`
(orthogonality, `M = 1`) or `H` of constant index in `F_q^×` (Gauss bound `M ≤ √q`, useful only
for `|H| > √q`).  Target (C) of the swarm (`μ_n ⊂ F_p^×`, `n ≈ p^{1/4}`) is untouched.
Exact numerical confirmation, including the paper's toy instances over `GF(2^6)`, `GF(3^6)`,
`GF(2^12)`: `scripts/probes/s16_l14_kt_coset_graph.py`.

Axiom-clean; no `sorry`, no new axioms.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

open Finset

namespace ArkLib.ProximityGap.Frontier.S16L14KTCosetGraphAbelian

open ArkLib.ProximityGap.SubgroupGaussSumSecondMoment

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The set of inverses of a scaling set. For a multiplicative subgroup it is the set itself. -/
def invSet (H : Finset F) : Finset F := H.image (fun x => x⁻¹)

theorem card_invSet (H : Finset F) : (invSet H).card = H.card :=
  Finset.card_image_of_injective H inv_injective

theorem invSet_eq_self {H : Finset F} (hH : ∀ h ∈ H, h⁻¹ ∈ H) : invSet H = H := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hx
    exact hH h hh
  · rw [card_invSet]

/-- The unnormalised two-step operator of the Kopparty–Tamo coset graph (their equation (12)
times `|T| · |H|`): translate by `h⁻¹ g`, `g` in the translation set, `h` in the scaling set. -/
noncomputable def ktWalk (T H : Finset F) (f : F → ℂ) (s : F) : ℂ :=
  ∑ g ∈ T, ∑ h ∈ H, f (s + h⁻¹ * g)

/-- The unnormalised eigenvalue at the additive character `a`: a sum of Gauss periods of the
inverse scaling set over the dilates `a g`, `g` in the translation set. -/
noncomputable def ktEigen (ψ : AddChar F ℂ) (T H : Finset F) (a : F) : ℂ :=
  ∑ g ∈ T, eta ψ (invSet H) (a * g)

theorem eta_invSet (ψ : AddChar F ℂ) (H : Finset F) (b : F) :
    eta ψ (invSet H) b = ∑ h ∈ H, ψ (b * h⁻¹) := by
  unfold eta invSet
  rw [Finset.sum_image (fun x _ y _ hxy => inv_injective hxy)]

/-- **Additive characters diagonalise the coset walk.** This is equation (13) of the paper in
unnormalised form and without any subgroup hypothesis. -/
theorem ktWalk_addChar (ψ : AddChar F ℂ) (T H : Finset F) (a s : F) :
    ktWalk T H (fun x => ψ (a * x)) s = ktEigen ψ T H a * ψ (a * s) := by
  unfold ktWalk ktEigen
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [eta_invSet, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [← AddChar.map_add_eq_mul]
  exact congrArg ψ (by ring)

/-- The eigenvalue at the trivial character is the degree. -/
theorem ktEigen_zero (ψ : AddChar F ℂ) (T H : Finset F) :
    ktEigen ψ T H 0 = (T.card : ℂ) * H.card := by
  unfold ktEigen eta
  simp [card_invSet]

/-- Adding one translation adds exactly one Gauss period: the eigenvalues of the walks for
`T` and `insert g₀ T` differ by `η_{a g₀}`. -/
theorem eta_eq_ktEigen_insert_sub (ψ : AddChar F ℂ) {T : Finset F} (H : Finset F) {g₀ : F}
    (hg : g₀ ∉ T) (a : F) :
    eta ψ (invSet H) (a * g₀) = ktEigen ψ (insert g₀ T) H a - ktEigen ψ T H a := by
  unfold ktEigen
  rw [Finset.sum_insert hg]
  ring

/-- **The two-point coset walk is the lazy Cayley graph of the scaling set**: its eigenvalue
at `a` is `|H| + η_a`. -/
theorem ktEigen_pair (ψ : AddChar F ℂ) (H : Finset F) (a : F) :
    ktEigen ψ {0, 1} H a = (H.card : ℂ) + eta ψ (invSet H) a := by
  unfold ktEigen
  rw [Finset.sum_pair (zero_ne_one), mul_zero, mul_one]
  congr 1
  unfold eta
  simp [card_invSet]

/-- **Expansion of the two-point coset walk is equivalent to the Gauss-period bound**, with
no loss in either direction. -/
theorem pair_gap_iff_period_bound (ψ : AddChar F ℂ) (H : Finset F) (M : ℝ) :
    (∀ a : F, a ≠ 0 → ‖ktEigen ψ {0, 1} H a - (H.card : ℂ)‖ ≤ M) ↔
      (∀ a : F, a ≠ 0 → ‖eta ψ (invSet H) a‖ ≤ M) := by
  constructor
  · intro h a ha
    have := h a ha
    rwa [ktEigen_pair, add_sub_cancel_left] at this
  · intro h a ha
    rw [ktEigen_pair, add_sub_cancel_left]
    exact h a ha

/-- **Proposition 3.3 of the paper, general form.** If every nontrivial period of the inverse
scaling set is at most `M`, then at a nonzero frequency the eigenvalue is at most
`#{g ∈ T : g = 0} · |H| + #{g ∈ T : g ≠ 0} · M`. Dividing by `|T| · |H|` gives the shape
`1/|T| + M/|H|` when `0 ∈ T`. -/
theorem norm_ktEigen_le (ψ : AddChar F ℂ) (T H : Finset F) {M : ℝ}
    (hM : ∀ b : F, b ≠ 0 → ‖eta ψ (invSet H) b‖ ≤ M) {a : F} (ha : a ≠ 0) :
    ‖ktEigen ψ T H a‖ ≤ ((T.filter (fun g => g = 0)).card : ℝ) * H.card
      + ((T.filter (fun g => ¬ g = 0)).card : ℝ) * M := by
  unfold ktEigen
  rw [← Finset.sum_filter_add_sum_filter_not T (fun g => g = 0)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ (fun g hg => ?_)
    rw [(Finset.mem_filter.mp hg).2, mul_zero]
    unfold eta
    simp [card_invSet]
  · refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ (fun g hg => ?_)
    exact hM _ (mul_ne_zero ha (Finset.mem_filter.mp hg).2)

/-- The eigenvalue as a single sum over pairs (translation, scaling). -/
theorem ktEigen_eq_sum_product (ψ : AddChar F ℂ) (T H : Finset F) (a : F) :
    ktEigen ψ T H a = ∑ x ∈ T ×ˢ H, ψ (a * (x.2⁻¹ * x.1)) := by
  unfold ktEigen
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [eta_invSet]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  congr 1
  ring

/-- An additive character turns finite sums into finite products. -/
theorem addChar_sum (ψ : AddChar F ℂ) {ι : Type*} (s : Finset ι) (f : ι → F) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]

/-- The number of closed `k`-step walks through the origin, i.e. of solutions of
`∑_{i<k} h_i⁻¹ g_i = 0` with `g_i ∈ T`, `h_i ∈ H`. -/
noncomputable def ktRelations (T H : Finset F) (k : ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin k => T ×ˢ H)).filter
    (fun x => ∑ i, (x i).2⁻¹ * (x i).1 = 0)).card

/-- **The trace method on the coset walk is a relation count.** The `k`-th power sum of the
eigenvalues equals `q` times the number of `k`-term linear relations `∑ h_i⁻¹ g_i = 0`. A
trace-method proof of expansion is therefore a moment-method proof about additive relations in
`H⁻¹` with coefficients in `T`. -/
theorem sum_ktEigen_pow {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (T H : Finset F) (k : ℕ) :
    ∑ a : F, ktEigen ψ T H a ^ k = (Fintype.card F : ℂ) * (ktRelations T H k : ℂ) := by
  have hpow : ∀ a : F, ktEigen ψ T H a ^ k
      = ∑ x ∈ Fintype.piFinset (fun _ : Fin k => T ×ˢ H),
          ψ (a * ∑ i, (x i).2⁻¹ * (x i).1) := by
    intro a
    rw [ktEigen_eq_sum_product, ← Fin.prod_const, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum, addChar_sum]
  calc ∑ a : F, ktEigen ψ T H a ^ k
      = ∑ a : F, ∑ x ∈ Fintype.piFinset (fun _ : Fin k => T ×ˢ H),
          ψ (a * ∑ i, (x i).2⁻¹ * (x i).1) := Finset.sum_congr rfl (fun a _ => hpow a)
    _ = ∑ x ∈ Fintype.piFinset (fun _ : Fin k => T ×ˢ H),
          ∑ a : F, ψ (a * ∑ i, (x i).2⁻¹ * (x i).1) := Finset.sum_comm
    _ = ∑ x ∈ Fintype.piFinset (fun _ : Fin k => T ×ˢ H),
          (if ∑ i, (x i).2⁻¹ * (x i).1 = 0 then (Fintype.card F : ℂ) else 0) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [AddChar.sum_mulShift _ hψ]
        split_ifs <;> simp
    _ = (Fintype.card F : ℂ) * (ktRelations T H k : ℂ) := by
        unfold ktRelations
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- For the two-point translation set the trace method reads: the `k`-th moment of
`|H| + η_a` over all frequencies is `q` times the relation count. Expanding the left side by
the binomial theorem gives the binomial transform of the plain period moments. -/
theorem sum_card_add_eta_pow {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (H : Finset F) (k : ℕ) :
    ∑ a : F, ((H.card : ℂ) + eta ψ (invSet H) a) ^ k
      = (Fintype.card F : ℂ) * (ktRelations {0, 1} H k : ℂ) := by
  rw [← sum_ktEigen_pow hψ]
  exact Finset.sum_congr rfl (fun a _ => by rw [ktEigen_pair])

end ArkLib.ProximityGap.Frontier.S16L14KTCosetGraphAbelian

#print axioms ArkLib.ProximityGap.Frontier.S16L14KTCosetGraphAbelian.ktWalk_addChar
#print axioms ArkLib.ProximityGap.Frontier.S16L14KTCosetGraphAbelian.pair_gap_iff_period_bound
#print axioms ArkLib.ProximityGap.Frontier.S16L14KTCosetGraphAbelian.norm_ktEigen_le
#print axioms ArkLib.ProximityGap.Frontier.S16L14KTCosetGraphAbelian.sum_ktEigen_pow
#print axioms ArkLib.ProximityGap.Frontier.S16L14KTCosetGraphAbelian.sum_card_add_eta_pow
