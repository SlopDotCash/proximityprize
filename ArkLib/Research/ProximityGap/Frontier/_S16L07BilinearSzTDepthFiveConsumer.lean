/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._G103CenteredTripleDepthFiveConsumer

/-!
# S16L07: a bilinear Szemerédi–Trotter hypothesis reduces depth five to the pair energy

**Conditional reduction, not a closure.**

Setting: `Γ ⊆ F` a finite set of nonzero elements stable under multiplication by its own
elements (a multiplicative subgroup, e.g. `μ_{2^30} ⊂ 𝔽_p^×`).  Write `1_Γ` for its indicator,
`r₂ = 1_Γ ∗ 1_Γ`, `r₃ = 1_Γ ∗ r₂`, `T₂ = ‖r₂‖₂²`, `T₃ = ‖r₃‖₂²` and
`T₅ = ‖r₂ ∗ r₃‖₂²`.  `T₅` is exactly the G103 depth-five mass `equalSumQuintMass Γ`
(`T5_eq_equalSumQuintMass`), the quantity the canonical-slot decoder must bound.

**Named hypothesis `BilinearSzT Γ C`.**  For all `Γ`-invariant weights `α, β : F → ℕ`,

  `|Γ| · E(α,β)² ≤ C · ‖α‖₁²‖α‖₂²‖β‖₁²‖β‖₂²`   or
  `|Γ| · E(α,β) ≤ 2 (‖α‖₁‖β‖₁ · sup(α∗β) + |Γ| · sup α · sup β · ‖α‖₁‖β‖₁)`,

where `E(α,β) = ‖α ∗ β‖₂²`.  This is what a *log-free weighted* Szemerédi–Trotter bound
`I ≤ K(|P||L|)^{2/3} + |P| + |L|` gives (with `C = 8K³`) when applied to the point weights
`α(c)β(y)` and the lines `y = g(x - c)`, `g ∈ Γ`, carrying weight `(α∗β)(x)`: Γ-invariance of
`β` makes each such line see exactly `(α∗β)(x)` weighted incidences.  Lewko's arbitrary-field
point–line theorem (arXiv 2609.27023, `K = 3`; cited by the lane papers 2611.24034, 2611.26661,
2609.05652; **unverified external claim**) yields this form only up to dyadic logarithmic losses;
no value of `C` is claimed here.

**What is proved (axiom-clean).**
* `T3_sq_le_or` / `T5_sq_le_or`: `BilinearSzT` gives `T₃² ≤ C n⁶ T₂` (or the lower-order
  alternative) and `T₅² ≤ C n⁹ T₂ T₃` (or `T₅ ≤ 4 n⁶ sup r₃`), hence on the main branch
  `T₅⁴ ≤ C³ n²⁴ T₂³` — depth five is controlled by the **pair energy** `T₂` alone.
* `production_depth5_of_bilinearSzT`: at `n = 2^30`, `BilinearSzT Γ C`, `C·T₂ ≤ 2^74` and
  `sup r₃ ≤ 2^53` imply the production depth-five Wick inequality
  `equalSumQuintMass Γ · C(110,5)² · 105! ≤ 219‼ · (2^30)^5`.
  (`sup r₃ ≤ 2^53` follows from the literature pair bound `4n^{2/3} = 2^22`; the in-tree
  G103F level `2^24` is just too weak for it.)
* `bilinear_chain_fails_at_hbk_scale`: the chain cannot close depth five from the
  Heath-Brown–Konyagin scale: for every `C ≥ 1` and `T₂ ≥ n^{5/2} = 2^75`,
  `C³ n²⁴ T₂³ · cap⁴ > Wick⁴`.  The exact exponent threshold is `T₂ ≤ n^{2.481}/C`
  (probe), between HBK's `5/2` and Shkredov's `32/13 ≈ 2.4615`; at `n = 2^30` the
  `32/13` window is only `2^{0.44}` — below any realistic constant.  With Lewko's `K = 3`
  (`C = 8K³ = 216`) the requirement is `T₂ ≤ 2^{66.7}`, i.e. `n^{2.22}`; the truth for `μ_n` is
  `≈ 3n² = 2^{61.6}`.

Together with `_S16L07NearSidonDepthFiveNoGo.lean` (no pair statistic suffices *without*
multiplicative structure) this pins depth five to: **(incidence theorem for Γ-invariant
weights) + (pair energy at exponent `< 2.481`)**.  Both inputs are open at the required
strength.  Probe: `scripts/probes/s16_l07_depth5_ledger.py` (Part D).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 5000
set_option maxRecDepth 200000

namespace ArkLib.ProximityGap.Frontier.S16L07BilinearSzTDepthFiveConsumer

open Finset
open scoped Nat
open ArkLib.ProximityGap.Frontier.G103CenteredTripleDepthFiveConsumer

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## Weights, convolution, norms -/

/-- Additive convolution of weights. -/
def conv (α β : F → ℕ) : F → ℕ := fun x => ∑ c, α c * β (x - c)

/-- Convolution energy `‖α ∗ β‖₂²`. -/
def energy (α β : F → ℕ) : ℕ := ∑ x, conv α β x ^ 2

/-- `ℓ¹` mass. -/
def l1 (α : F → ℕ) : ℕ := ∑ x, α x

/-- Squared `ℓ²` norm. -/
def l2sq (α : F → ℕ) : ℕ := ∑ x, α x ^ 2

/-- Sup norm. -/
def supF (α : F → ℕ) : ℕ := Finset.univ.sup α

/-- `Γ`-invariance of a weight under dilation. -/
def Invariant (Γ : Finset F) (α : F → ℕ) : Prop := ∀ g ∈ Γ, ∀ x, α (g * x) = α x

/-- **Named hypothesis**: the log-free weighted Szemerédi–Trotter consequence for lines with
slopes in `Γ`, with main-term constant `C` (see module docstring).  Not proved here. -/
def BilinearSzT (Γ : Finset F) (C : ℕ) : Prop :=
  ∀ α β : F → ℕ, Invariant Γ α → Invariant Γ β →
    Γ.card * energy α β ^ 2 ≤ C * (l1 α ^ 2 * l2sq α * (l1 β ^ 2 * l2sq β)) ∨
    Γ.card * energy α β ≤
      2 * (l1 α * l1 β * supF (conv α β) + Γ.card * (supF α * supF β) * (l1 α * l1 β))

/-- Indicator weight. -/
def ind (Γ : Finset F) : F → ℕ := fun x => if x ∈ Γ then 1 else 0

/-- `r₂ = 1_Γ ∗ 1_Γ`. -/
def r2 (Γ : Finset F) : F → ℕ := conv (ind Γ) (ind Γ)

/-- `r₃ = 1_Γ ∗ r₂`. -/
def r3 (Γ : Finset F) : F → ℕ := conv (ind Γ) (r2 Γ)

/-- Pair energy. -/
def T2 (Γ : Finset F) : ℕ := l2sq (r2 Γ)

/-- Triple energy. -/
def T3 (Γ : Finset F) : ℕ := l2sq (r3 Γ)

/-- Fifth energy `‖r₂ ∗ r₃‖₂²`. -/
def T5 (Γ : Finset F) : ℕ := energy (r2 Γ) (r3 Γ)

/-! ## Elementary facts -/

theorem l1_conv (α β : F → ℕ) : l1 (conv α β) = l1 α * l1 β := by
  unfold l1 conv
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact (Equiv.subRight c).sum_comp β

theorem le_supF (α : F → ℕ) (x : F) : α x ≤ supF α :=
  Finset.le_sup (f := α) (Finset.mem_univ x)

theorem supF_conv_le (α β : F → ℕ) : supF (conv α β) ≤ supF β * l1 α := by
  unfold supF
  refine Finset.sup_le fun x _ => ?_
  unfold conv l1
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (le_supF β _)

theorem l1_ind (Γ : Finset F) : l1 (ind Γ) = Γ.card := by
  unfold l1 ind
  rw [Finset.sum_boole]
  simp

theorem l2sq_ind (Γ : Finset F) : l2sq (ind Γ) = Γ.card := by
  have : ∀ x, ind Γ x ^ 2 = ind Γ x := fun x => by unfold ind; split_ifs <;> simp
  unfold l2sq
  simp_rw [this]
  exact l1_ind Γ

theorem supF_ind_le (Γ : Finset F) : supF (ind Γ) ≤ 1 := by
  unfold supF
  refine Finset.sup_le fun x _ => ?_
  unfold ind
  split_ifs <;> simp

theorem invariant_ind {Γ : Finset F}
    (hΓ : ∀ g ∈ Γ, g ≠ 0 ∧ ∀ x, (g * x ∈ Γ ↔ x ∈ Γ)) : Invariant Γ (ind Γ) := by
  intro g hg x
  unfold ind
  rw [if_congr ((hΓ g hg).2 x) rfl rfl]

theorem invariant_conv {Γ : Finset F}
    (hΓ : ∀ g ∈ Γ, g ≠ 0 ∧ ∀ x, (g * x ∈ Γ ↔ x ∈ Γ)) {α β : F → ℕ}
    (hα : Invariant Γ α) (hβ : Invariant Γ β) : Invariant Γ (conv α β) := by
  intro g hg x
  have hg0 := (hΓ g hg).1
  unfold conv
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft₀ g hg0) _ _ fun c => ?_
  change _ = α (g * c) * β (g * x - g * c)
  rw [hα g hg c, ← mul_sub, hβ g hg]

/-! ## Identification with the G103 depth-five mass -/

theorem pairCount_eq_r2 (Γ : Finset F) (c : F) : pairCount Γ c = r2 Γ c := by
  unfold pairCount r2 conv ind
  rw [Finset.card_filter, Finset.sum_product]
  have hR : ∀ x : F, ((if x ∈ Γ then 1 else 0) * if c - x ∈ Γ then 1 else 0) =
      if x ∈ Γ then (if c - x ∈ Γ then 1 else 0) else 0 := fun x => by split_ifs <;> simp
  simp_rw [hR]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hc : ∀ y : F, (x + y = c) ↔ (c - x = y) := fun y => by
    constructor <;> intro h <;> linear_combination -h
  simp_rw [hc]
  rw [Finset.sum_ite_eq]

theorem tripleCount_eq_r3 (Γ : Finset F) (a : F) : tripleCount Γ a = r3 Γ a := by
  unfold tripleCount r3 conv
  rw [Finset.card_filter, Finset.sum_product]
  have hR : ∀ x : F, (ind Γ x * r2 Γ (a - x)) =
      if x ∈ Γ then r2 Γ (a - x) else 0 := fun x => by unfold ind; split_ifs <;> simp
  simp_rw [hR]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← pairCount_eq_r2, pairCount, Finset.card_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  have : (x + q.1 + q.2 = a) ↔ (q.1 + q.2 = a - x) := by
    constructor <;> intro h <;> linear_combination h
  exact if_congr this rfl rfl

theorem quintCount_eq_conv_r (Γ : Finset F) (a : F) :
    quintCount Γ a = conv (r2 Γ) (r3 Γ) a := by
  rw [quintCount_eq_conv]
  unfold conv
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [pairCount_eq_r2, tripleCount_eq_r3]

theorem T5_eq_equalSumQuintMass (Γ : Finset F) : T5 Γ = equalSumQuintMass Γ := by
  unfold T5 energy equalSumQuintMass
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [quintCount_eq_conv_r]

/-! ## The conditional chain -/

theorem l1_r2 (Γ : Finset F) : l1 (r2 Γ) = Γ.card ^ 2 := by
  rw [r2, l1_conv, l1_ind, sq]

theorem l1_r3 (Γ : Finset F) : l1 (r3 Γ) = Γ.card ^ 3 := by
  rw [r3, l1_conv, l1_ind, l1_r2]; ring

theorem supF_r2_le (Γ : Finset F) : supF (r2 Γ) ≤ Γ.card := by
  calc supF (r2 Γ) ≤ supF (ind Γ) * l1 (ind Γ) := supF_conv_le _ _
    _ ≤ 1 * Γ.card := Nat.mul_le_mul (supF_ind_le Γ) (l1_ind Γ).le
    _ = Γ.card := one_mul _

variable {Γ : Finset F}

theorem T3_sq_le_or (hΓ : ∀ g ∈ Γ, g ≠ 0 ∧ ∀ x, (g * x ∈ Γ ↔ x ∈ Γ))
    (hpos : 0 < Γ.card) {C : ℕ} (hSzT : BilinearSzT Γ C) :
    T3 Γ ^ 2 ≤ C * Γ.card ^ 6 * T2 Γ ∨
      T3 Γ ≤ 2 * (Γ.card ^ 2 * supF (r3 Γ) + Γ.card ^ 4) := by
  set n := Γ.card with hn
  have hinv1 := invariant_ind hΓ
  have hinv2 : Invariant Γ (r2 Γ) := invariant_conv hΓ hinv1 hinv1
  have hT3 : T3 Γ = energy (ind Γ) (r2 Γ) := rfl
  rcases hSzT _ _ hinv1 hinv2 with h | h
  · left
    rw [← hT3, l1_ind, l2sq_ind, l1_r2] at h
    have h' : n * T3 Γ ^ 2 ≤ n * (C * n ^ 6 * T2 Γ) := by
      calc n * T3 Γ ^ 2 ≤ C * (n ^ 2 * n * ((n ^ 2) ^ 2 * l2sq (r2 Γ))) := h
        _ = n * (C * n ^ 6 * T2 Γ) := by rw [T2]; ring
    exact Nat.le_of_mul_le_mul_left h' hpos
  · right
    rw [← hT3, l1_ind, l1_r2] at h
    have hs1 := supF_ind_le Γ
    have hs2 := supF_r2_le Γ
    have hconv : supF (conv (ind Γ) (r2 Γ)) = supF (r3 Γ) := rfl
    rw [hconv] at h
    have h' : n * T3 Γ ≤ n * (2 * (n ^ 2 * supF (r3 Γ) + n ^ 4)) := by
      calc n * T3 Γ ≤ 2 * (n * n ^ 2 * supF (r3 Γ) +
            n * (supF (ind Γ) * supF (r2 Γ)) * (n * n ^ 2)) := h
        _ ≤ 2 * (n * n ^ 2 * supF (r3 Γ) + n * (1 * n) * (n * n ^ 2)) := by
            gcongr
        _ = n * (2 * (n ^ 2 * supF (r3 Γ) + n ^ 4)) := by ring
    exact Nat.le_of_mul_le_mul_left h' hpos

theorem T5_sq_le_or (hΓ : ∀ g ∈ Γ, g ≠ 0 ∧ ∀ x, (g * x ∈ Γ ↔ x ∈ Γ))
    (hpos : 0 < Γ.card) {C : ℕ} (hSzT : BilinearSzT Γ C) :
    T5 Γ ^ 2 ≤ C * Γ.card ^ 9 * T2 Γ * T3 Γ ∨
      T5 Γ ≤ 4 * Γ.card ^ 6 * supF (r3 Γ) := by
  set n := Γ.card with hn
  have hinv1 := invariant_ind hΓ
  have hinv2 : Invariant Γ (r2 Γ) := invariant_conv hΓ hinv1 hinv1
  have hinv3 : Invariant Γ (r3 Γ) := invariant_conv hΓ hinv1 hinv2
  rcases hSzT _ _ hinv2 hinv3 with h | h
  · left
    rw [l1_r2, l1_r3] at h
    have h' : n * T5 Γ ^ 2 ≤ n * (C * n ^ 9 * T2 Γ * T3 Γ) := by
      calc n * T5 Γ ^ 2 ≤ C * ((n ^ 2) ^ 2 * l2sq (r2 Γ) * ((n ^ 3) ^ 2 * l2sq (r3 Γ))) := h
        _ = n * (C * n ^ 9 * T2 Γ * T3 Γ) := by rw [T2, T3]; ring
    exact Nat.le_of_mul_le_mul_left h' hpos
  · right
    rw [l1_r2, l1_r3] at h
    have hs5 : supF (conv (r2 Γ) (r3 Γ)) ≤ supF (r3 Γ) * n ^ 2 := by
      have := supF_conv_le (r2 Γ) (r3 Γ)
      rwa [l1_r2] at this
    have hs2 := supF_r2_le Γ
    have h' : n * T5 Γ ≤ n * (4 * n ^ 6 * supF (r3 Γ)) := by
      calc n * T5 Γ ≤ 2 * (n ^ 2 * n ^ 3 * supF (conv (r2 Γ) (r3 Γ)) +
            n * (supF (r2 Γ) * supF (r3 Γ)) * (n ^ 2 * n ^ 3)) := h
        _ ≤ 2 * (n ^ 2 * n ^ 3 * (supF (r3 Γ) * n ^ 2) +
            n * (n * supF (r3 Γ)) * (n ^ 2 * n ^ 3)) := by gcongr
        _ = n * (4 * n ^ 6 * supF (r3 Γ)) := by ring
    exact Nat.le_of_mul_le_mul_left h' hpos

/-! ## Production consumer and the chain's deficit at the HBK scale -/

/-- Depth-five Wick share `219‼ · n^5` (the `n^105` padding factor cancelled), as in G103. -/
abbrev wick5 : ℕ := Nat.doubleFactorial 219 * (2 ^ 30) ^ 5

/-- Canonical-slot depth-five weight `C(110,5)² · 105!`. -/
abbrev cap5 : ℕ := Nat.choose 110 5 ^ 2 * (105)!

theorem kernel_lowerOrder : 2 ^ 235 * cap5 ≤ wick5 := by
  rw [cap5, choose_110_5]; decide

theorem kernel_main : 2 ^ 942 * cap5 ^ 4 ≤ wick5 ^ 4 := by
  rw [cap5, choose_110_5]; decide

theorem kernel_mixed : 2 ^ 344 * (2 * (2 ^ 113 + 2 ^ 120)) * cap5 ^ 2 ≤ wick5 ^ 2 := by
  rw [cap5, choose_110_5]; decide

/-- **Conditional production consumer.**  If the subgroup-like set `Γ` (`|Γ| = 2^30`)
satisfies the named incidence hypothesis `BilinearSzT Γ C`, its pair energy obeys
`C · T₂ ≤ 2^74`, and `sup r₃ ≤ 2^53`, then the depth-five mass fits the production
depth-five Wick share. -/
theorem production_depth5_of_bilinearSzT
    (hΓ : ∀ g ∈ Γ, g ≠ 0 ∧ ∀ x, (g * x ∈ Γ ↔ x ∈ Γ))
    (hcard : Γ.card = 2 ^ 30) {C : ℕ} (hSzT : BilinearSzT Γ C)
    (hT2 : C * T2 Γ ≤ 2 ^ 74) (hS3 : supF (r3 Γ) ≤ 2 ^ 53) :
    equalSumQuintMass Γ * cap5 ≤ wick5 := by
  have hpos : 0 < Γ.card := by rw [hcard]; positivity
  rw [← T5_eq_equalSumQuintMass]
  rcases T5_sq_le_or hΓ hpos hSzT with h5 | h5
  · rcases T3_sq_le_or hΓ hpos hSzT with h3 | h3
    · -- main branch: T5^4 ≤ (C T2)^3 n^24
      rw [hcard] at h5 h3
      have h4 : T5 Γ ^ 4 ≤ 2 ^ 942 := by
        have e1 : T5 Γ ^ 4 ≤ (C * (2 ^ 30) ^ 9 * T2 Γ * T3 Γ) ^ 2 := by
          rw [show T5 Γ ^ 4 = (T5 Γ ^ 2) ^ 2 by ring]
          exact Nat.pow_le_pow_left h5 2
        calc T5 Γ ^ 4 ≤ (C * (2 ^ 30) ^ 9 * T2 Γ * T3 Γ) ^ 2 := e1
          _ = (C * T2 Γ) ^ 2 * (2 ^ 30) ^ 18 * T3 Γ ^ 2 := by ring
          _ ≤ (C * T2 Γ) ^ 2 * (2 ^ 30) ^ 18 * (C * (2 ^ 30) ^ 6 * T2 Γ) := by gcongr
          _ = (C * T2 Γ) ^ 3 * (2 ^ 30) ^ 24 := by ring
          _ ≤ (2 ^ 74) ^ 3 * (2 ^ 30) ^ 24 := by gcongr
          _ = 2 ^ 942 := by norm_num
      have : (T5 Γ * cap5) ^ 4 ≤ wick5 ^ 4 := by
        calc (T5 Γ * cap5) ^ 4 = T5 Γ ^ 4 * cap5 ^ 4 := by ring
          _ ≤ 2 ^ 942 * cap5 ^ 4 := Nat.mul_le_mul_right _ h4
          _ ≤ wick5 ^ 4 := kernel_main
      exact (Nat.pow_le_pow_iff_left (by norm_num)).mp this
    · -- triple energy on its lower-order branch
      rw [hcard] at h5 h3
      have h3' : T3 Γ ≤ 2 * (2 ^ 113 + 2 ^ 120) := by
        calc T3 Γ ≤ 2 * ((2 ^ 30) ^ 2 * supF (r3 Γ) + (2 ^ 30) ^ 4) := h3
          _ ≤ 2 * ((2 ^ 30) ^ 2 * 2 ^ 53 + (2 ^ 30) ^ 4) := by gcongr
          _ = 2 * (2 ^ 113 + 2 ^ 120) := by norm_num
      have h2 : T5 Γ ^ 2 ≤ 2 ^ 344 * (2 * (2 ^ 113 + 2 ^ 120)) := by
        calc T5 Γ ^ 2 ≤ C * (2 ^ 30) ^ 9 * T2 Γ * T3 Γ := h5
          _ = (C * T2 Γ) * (2 ^ 30) ^ 9 * T3 Γ := by ring
          _ ≤ 2 ^ 74 * (2 ^ 30) ^ 9 * (2 * (2 ^ 113 + 2 ^ 120)) := by gcongr
          _ = 2 ^ 344 * (2 * (2 ^ 113 + 2 ^ 120)) := by norm_num
      have : (T5 Γ * cap5) ^ 2 ≤ wick5 ^ 2 := by
        calc (T5 Γ * cap5) ^ 2 = T5 Γ ^ 2 * cap5 ^ 2 := by ring
          _ ≤ 2 ^ 344 * (2 * (2 ^ 113 + 2 ^ 120)) * cap5 ^ 2 := Nat.mul_le_mul_right _ h2
          _ ≤ wick5 ^ 2 := kernel_mixed
      exact (Nat.pow_le_pow_iff_left (by norm_num)).mp this
  · -- lower-order branch at depth five
    rw [hcard] at h5
    have : T5 Γ ≤ 2 ^ 235 := by
      calc T5 Γ ≤ 4 * (2 ^ 30) ^ 6 * supF (r3 Γ) := h5
        _ ≤ 4 * (2 ^ 30) ^ 6 * 2 ^ 53 := by gcongr
        _ = 2 ^ 235 := by norm_num
    calc T5 Γ * cap5 ≤ 2 ^ 235 * cap5 := Nat.mul_le_mul_right _ this
      _ ≤ wick5 := kernel_lowerOrder

theorem kernel_hbk_deficit : wick5 ^ 4 < (2 ^ 30) ^ 24 * (2 ^ 75) ^ 3 * cap5 ^ 4 := by
  rw [cap5, choose_110_5]; decide

/-- **The chain misses at the Heath-Brown–Konyagin scale, for every constant.**  For any
`C ≥ 1` and any pair-energy input `T₂ ≥ n^{5/2} = 2^75`, the main-branch output
`C³ n²⁴ T₂³` of the bilinear chain exceeds the fourth power of the depth-five allowance. -/
theorem bilinear_chain_fails_at_hbk_scale {C T : ℕ} (hC : 1 ≤ C) (hT : 2 ^ 75 ≤ T) :
    wick5 ^ 4 < C ^ 3 * (2 ^ 30) ^ 24 * T ^ 3 * cap5 ^ 4 := by
  calc wick5 ^ 4 < (2 ^ 30) ^ 24 * (2 ^ 75) ^ 3 * cap5 ^ 4 := kernel_hbk_deficit
    _ = 1 ^ 3 * (2 ^ 30) ^ 24 * (2 ^ 75) ^ 3 * cap5 ^ 4 := by ring
    _ ≤ C ^ 3 * (2 ^ 30) ^ 24 * T ^ 3 * cap5 ^ 4 := by gcongr

end ArkLib.ProximityGap.Frontier.S16L07BilinearSzTDepthFiveConsumer

/-! ## Axiom audit -/
#print axioms ArkLib.ProximityGap.Frontier.S16L07BilinearSzTDepthFiveConsumer.T5_eq_equalSumQuintMass
#print axioms ArkLib.ProximityGap.Frontier.S16L07BilinearSzTDepthFiveConsumer.T3_sq_le_or
#print axioms ArkLib.ProximityGap.Frontier.S16L07BilinearSzTDepthFiveConsumer.T5_sq_le_or
#print axioms
  ArkLib.ProximityGap.Frontier.S16L07BilinearSzTDepthFiveConsumer.production_depth5_of_bilinearSzT
#print axioms
  ArkLib.ProximityGap.Frontier.S16L07BilinearSzTDepthFiveConsumer.bilinear_chain_fails_at_hbk_scale
