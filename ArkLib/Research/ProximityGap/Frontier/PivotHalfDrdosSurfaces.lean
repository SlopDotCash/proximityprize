/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.HalfSuccessorJetInterpolation
import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.FirstOrder.CurveCertificate

/-! # Case I Kopparty–Sha Appendix A surface and Case II first-order DRDOS surface bank at half-rate pivot `314,491,699`

At the second designated prime's half-rate Johnson sign pivot (`n = 2^30`, `d = 2^29 - 1`,
`e = 314,491,699`, `t = 759,250,125`, `B₂ = 2^31 = 2,147,483,648`), this module constructs
concrete interpolation surfaces over ANY length-`2^30` injective domain over ANY field `F`.

Honesty boundary: this module does NOT bound the number of MCA-bad scalars and does NOT close
the pivot. It proves (a) existence of interpolation surfaces / symbolic certificates, by
instantiating `HalfSuccessorJetInterpolation.exists_order_surface` and the canonical
`exists_finite_firstOrder_symbolic_certificate_of_heightSlotCount` at kernel-checked integer
surpluses, and (b) integer inequalities about the locally defined counting functions
`mcaDim`, `mcaRank`, `mcaSymCount`, `final50McaRhs` (the "`Final50Order` MCA surplus" checks),
plus interval-coverage lemmas for the bin tables. Each `Final50Order` check is evaluated only
at the lower corner `(Wlo, hlo)` of its bin; the antitonicity of `final50McaRhs` in
`(W_f, h_f)` needed to extend it to the whole bin is not proved here. That `final50McaRhs`
bounds the cofactor count of a factor of the anchor, and every budget total quoted below,
belongs to the written (unformalized) argument.

1. **Dichotomy threshold (`Hcut = t + 80,000,000 = 839,250,125 < e + d = 851,362,610`)**:
   - **Case I (super-threshold affine head `|U| ≥ Hcut`):**
     `ks_order_surface` constructs a single degree-`19`, height-`440` Kopparty–Sha Appendix A
     mixed-Hasse surface (`r = 16`, drop `K = 3` on `U`, `W = 16 t - 3 d`, exact surplus
     `+447,386,911`) via `HalfSuccessorJetInterpolation.exists_order_surface` that vanishes
     identically on EVERY witnessing polynomial `q ≠ v₀ + g • v₁` with `≥ t` agreements
     (proving `|S ∩ U| ≤ d ⇒ 13 |S ∩ U| + 16 |S \ U| ≥ W`). Written, not formalized here: the
     head itself contributes `≤ n - Hcut = 234,491,699` bad scalars (the head cap is
     `PivotFactoredObstruction.mcaEvent_head_budget_le`, not instantiated in this module), and
     a Sparse Gauss-Graph + Veronese allocation would keep Case I `≤ 1,717,114,223 < B₂`.
   - **Case II (every joint core has `|U| < Hcut < e + d`):**
     - **Anchor `F₁` (`m₁ = 15, M₁ = 2, μ₁ = 21, h₁ = 292`):** exact shifted-slot surplus
       `+1,603,007,627`, yielding a concrete primitive `FirstOrderSymbolicCertificate` over any
       field `F` (`anchor_symbolic_certificate`).
     - **`d_f = 2` `Final50Order` bank (5 bins covering `[2(d-1), 15 t - 1] × [2, 292]`):**
       every bin passes the strict integer surplus check (`df2_final50_certified`) and yields
       a concrete `FirstOrderSymbolicCertificate`.
     - **High `d_f = 1` `Final50Order` bank (20 bins covering `[8 d - 1, 15 t - 1] × [1, 292]`):**
       every primary and companion surface passes the strict integer surplus check
       (`df1_high_final50_certified`), including the `[8 d - 1, 8.5 d] × [1, 16]`
       pair `P = Q(36, 9, h = 2466) + C = Q(56, 16, h = 1299)`.
     - **Low/mid `d_f = 1` LP surface bank (45 distinct `(m, M, h)` surfaces intended for
       `[d - 1, 8 d) × [1, 292]`):** every surface passes strict shifted-slot surplus
       (`df1_low_surfaces_certified`) and exists as a concrete primitive
       `FirstOrderSymbolicCertificate`. The LP / Farkas step that would use these surfaces
       to close the low/mid bins is not in the repository.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.PivotHalfDrdosSurfaces

open Finset Polynomial HalfSuccessorJetInterpolation SecondPrimeQuarticInterpolation
open ReedSolomon.HiddenDerivative

/-! ## Pivot parameters and dichotomy threshold -/

abbrev n : ℕ := 1073741824
abbrev d : ℕ := 536870911
abbrev e : ℕ := 314491699
abbrev t : ℕ := n - e
abbrev B2 : ℕ := 2 * n
abbrev lw : ℕ := t - d + 1
abbrev Hcut : ℕ := t + 80000000
abbrev D1 : ℕ := 15 * t
abbrev H1 : ℕ := 292

theorem pivot_params :
    t = 759250125 ∧ B2 = 2147483648 ∧ lw = 222379215 ∧
    Hcut = 839250125 ∧ Hcut < e + d ∧ n - Hcut = 234491699 ∧
    D1 = 11388751875 ∧ D1 / d = 21 := by
  decide

/-! ## Section 1: Case I — Kopparty–Sha Appendix A surface for `|U| ≥ Hcut` -/

/-- Mixed-Hasse row count at a site of vanishing order `r` and scalar degree `s`. -/
def rowCount (s r : ℕ) : ℕ := ∑ j ∈ range r, (r - j) * (s + 1 - j)

theorem card_jetRows (s r : ℕ) : Fintype.card (JetRows s r) = rowCount s r := by
  simp only [JetRows, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, rowCount]
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ => (r - j) * (s + 1 - j)) r

/-- Mixed-Hasse monomial count below strict weighted degree cutoff `W`. -/
def columnCount (s b D W : ℕ) : ℕ := ∑ j ∈ range (b + 1), (s + 1 - j) * (W - j * D)

theorem card_monomials (s b D W : ℕ) : Fintype.card (Monomials s b D W) = columnCount s b D W := by
  simp only [Monomials, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, columnCount]
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ => (s + 1 - j) * (W - j * D)) (b + 1)

/-- Exact Kopparty–Sha Appendix A cutoff `W_KS = 16 t - 3 d = 10,537,389,267` (`b = 19`, `s = 440`). -/
abbrev Wks : ℕ := 16 * t - 3 * d

/-- Exact integer rank surplus of `KS(r = 16, K = 3, b = 19, s = 440)` at `Hcut = 839,250,125`. -/
theorem ks_rank_surplus :
    columnCount 440 19 d Wks =
      Hcut * rowCount 440 13 + (n - Hcut) * rowCount 440 16 + 447386911 ∧
    rowCount 440 13 ≤ rowCount 440 16 ∧
    Wks / d = 19 ∧ 0 < Wks := by
  decide +kernel

/-- Monotonicity of site-weighted jet rows: enlarging the dropped core `U` (`Hcut ≤ U.card`)
can only decrease the total row count since `rowCount 440 13 ≤ rowCount 440 16`. -/
private theorem ks_row_count_le {I : Type*} [Fintype I] [DecidableEq I]
    (U : Finset I) (hn : Fintype.card I = n) (hU : Hcut ≤ U.card) :
    Fintype.card ((x : I) × JetRows 440 (if x ∈ U then 13 else 16)) <
      Fintype.card (Monomials 440 19 d Wks) := by
  rw [Fintype.card_sigma, card_monomials]
  have hterm : ∀ x : I, Fintype.card (JetRows 440 (if x ∈ U then 13 else 16)) =
      if x ∈ U then rowCount 440 13 else rowCount 440 16 := by
    intro x; split_ifs <;> exact card_jetRows 440 _
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have h1 : (Finset.univ.filter fun x : I => x ∈ U).card = U.card := by
    simp
  have h2 : (Finset.univ.filter fun x : I => x ∉ U).card = n - U.card := by
    rw [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, hn]
  rw [h1, h2]
  have hUle : U.card ≤ n := by rw [← hn]; exact Finset.card_le_univ U
  have hrle : rowCount 440 13 ≤ rowCount 440 16 := ks_rank_surplus.2.1
  have hmono : U.card * rowCount 440 13 + (n - U.card) * rowCount 440 16 ≤
      Hcut * rowCount 440 13 + (n - Hcut) * rowCount 440 16 := by
    obtain ⟨Δ, hΔ⟩ := Nat.exists_eq_add_of_le hU
    have hsub : n - Hcut = (n - U.card) + Δ := by omega
    have hstep := Nat.mul_le_mul_left Δ hrle
    calc U.card * rowCount 440 13 + (n - U.card) * rowCount 440 16
        = (Hcut + Δ) * rowCount 440 13 + (n - U.card) * rowCount 440 16 := by rw [hΔ]
      _ ≤ Hcut * rowCount 440 13 + ((n - U.card) + Δ) * rowCount 440 16 := by nlinarith
      _ = Hcut * rowCount 440 13 + (n - Hcut) * rowCount 440 16 := by rw [← hsub]
  have hsurp := ks_rank_surplus.1
  omega

/-- **Case I Kopparty–Sha Appendix A Surface Theorem (unconditional over ANY field `F`!)**:
Given any length-`2^30` injective domain `dom : I ↪ F`, received pair `(u₀, u₁)`, and any
super-threshold affine head `(v₀, v₁)` (`deg ≤ d`) whose joint agreement core `U` has size
`|U| ≥ Hcut = 839,250,125`, there exists a nonzero weighted trivariate surface `Q_KS` of
`(Y₀, Z)`-degree `≤ (19, 440)` and strict weighted degree `< 16 t - 3 d` that vanishes
identically on EVERY polynomial `q ≠ v₀ + g • v₁` of degree `≤ d` agreeing with `u₀ + g • u₁`
on at least `t = 759,250,125` sites! -/
theorem ks_order_surface {I F : Type} [Fintype I] [DecidableEq I] [Field F]
    (dom : I ↪ F) (u₀ u₁ : I → F) (v₀ v₁ : F[X])
    (hv₀ : v₀.natDegree ≤ d) (hv₁ : v₁.natDegree ≤ d)
    (U : Finset I) (hn : Fintype.card I = n) (hU : Hcut ≤ U.card)
    (hcore : ∀ x ∈ U, v₀.eval (dom x) = u₀ x ∧ v₁.eval (dom x) = u₁ x) :
    ∃ Q : Polynomial (Polynomial F[X]), Q ≠ 0 ∧
      (∀ j i a, ((Q.coeff j).coeff i).coeff a ≠ 0 → j ≤ 19 ∧ i + j ≤ 440 ∧ a + j * d < Wks) ∧
      ∀ g : F, ∀ q : F[X], q.natDegree ≤ d → q ≠ v₀ + Polynomial.C g * v₁ →
        ∀ S : Finset I, t ≤ S.card →
          (∀ x ∈ S, q.eval (dom x) = u₀ x + g * u₁ x) →
          Q.eval₂ (evalRingHom (Polynomial.C g)) q = 0 := by
  classical
  let ord : I → ℕ := fun x => if x ∈ U then 13 else 16
  obtain ⟨c, hc, _, hvan⟩ := exists_order_surface (s := 440) (v := 19) (d := d) (t := Wks)
    dom u₀ u₁ ord ks_rank_surplus.2.2.2 (fun x => by dsimp [ord]; split_ifs <;> omega)
    (ks_row_count_le U hn hU)
  refine ⟨surface c, surface_ne_zero hc, fun _ _ _ hh => surface_support c hh, ?_⟩
  intro g q hq hne S hS hag
  rw [surface_eval]
  apply hvan g q hq S _ hag
  -- Prove |S ∩ U| ≤ d because q - (v₀ + g • v₁) ≠ 0 has degree ≤ d and vanishes on S ∩ U!
  let diff : F[X] := q - (v₀ + Polynomial.C g * v₁)
  have hdiff_ne : diff ≠ 0 := sub_ne_zero.mpr hne
  have hdiff_deg : diff.natDegree ≤ d := by
    have hvg : (v₀ + Polynomial.C g * v₁).natDegree ≤ d :=
      (Polynomial.natDegree_add_le _ _).trans (max_le hv₀
        ((Polynomial.natDegree_mul_le).trans (by simp [hv₁])))
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hq hvg)
  have hinter_le : (S ∩ U).card ≤ d := by
    have hsub : ((S ∩ U).image dom).val ⊆ diff.roots := by
      intro y hy
      rw [Finset.mem_val] at hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxS, hxU⟩ := Finset.mem_inter.mp hx
      rw [Polynomial.mem_roots hdiff_ne, Polynomial.IsRoot.def]
      simp only [diff, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, hag x hxS, (hcore x hxU).1, (hcore x hxU).2, sub_self]
    calc (S ∩ U).card = ((S ∩ U).image dom).card :=
          (Finset.card_image_of_injective _ dom.injective).symm
      _ ≤ diff.roots.card := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
      _ ≤ diff.natDegree := Polynomial.card_roots' diff
      _ ≤ d := hdiff_deg
  have hord_sum : ∑ x ∈ S, ord x = 13 * (S ∩ U).card + 16 * (S \ U).card := by
    dsimp only [ord]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_id, Nat.cast_id]
    have hf1 : S.filter (fun x => x ∈ U) = S ∩ U := by ext x; simp
    have hf2 : S.filter (fun x => x ∉ U) = S \ U := by ext x; simp [Finset.mem_sdiff]
    rw [hf1, hf2, mul_comm _ 13, mul_comm _ 16]
  have hpart : (S \ U).card + (S ∩ U).card = S.card := Finset.card_sdiff_add_card_inter S U
  rw [hord_sum]
  change 16 * t - 3 * d ≤ 13 * (S ∩ U).card + 16 * (S \ U).card
  omega

/-! ## Section 2: Exact first-order MCA slot and `Final50Order` counting matching `CurveHeightCounting` -/

/-- Exact `j`-th jet-degree local constraint rank for `d = 1` first-order interpolation. -/
def mcaRankAtJ (D_cut m M j : ℕ) : ℕ :=
  ∑ s ∈ range m,
    if s + (d - 1) * j < D_cut then
      min (m - s) (min j s + 1 - (j - M))
    else 0

/-- Exact shifted monomial slot count matching `firstOrderCurveShiftedHeightSlotCount` at `ℓ = 1`. -/
def mcaDim (D_cut M h : ℕ) : ℕ :=
  let μ := min h (D_cut / d)
  ∑ j ∈ range (μ + 1),
    ∑ b1 ∈ range (min j M + 1), (D_cut + b1 - d * j) * (h + 1 - j)

/-- Exact per-site shifted constraint rank matching `firstOrderCurveShiftedRowSlotBound` at `ℓ = 1`. -/
def mcaRank (D_cut m M h : ℕ) : ℕ :=
  let μ := min h (D_cut / d)
  ∑ j ∈ range (μ + 1), mcaRankAtJ D_cut m M j * (h + 1 - j)

/-- Helper: when `D_cut = m * t` and `μ = D_cut / d ≤ h`, `mcaDim` equals
`firstOrderCurveShiftedHeightSlotCount d t m M μ 1 h` identically. -/
theorem mcaDim_eq_heightSlotCount {m M h : ℕ} (hμ : m * t / d ≤ h) :
    mcaDim (m * t) M h = firstOrderCurveShiftedHeightSlotCount d t m M (m * t / d) 1 h := by
  unfold mcaDim firstOrderCurveShiftedHeightSlotCount
  simp only [Nat.min_eq_right hμ, Nat.one_mul]

/-- Helper: `n * mcaRank (m * t) m M h` equals
`firstOrderCurveShiftedRowSlotBound d t m M (m * t / d) n 1 h` identically. -/
theorem n_mul_mcaRank_eq_rowSlotBound {m M h : ℕ} (hμ : m * t / d ≤ h) :
    n * mcaRank (m * t) m M h =
      firstOrderCurveShiftedRowSlotBound d t m M (m * t / d) n 1 h := by
  unfold mcaRank firstOrderCurveShiftedRowSlotBound
  simp only [Nat.min_eq_right hμ, Nat.one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hrank : mcaRankAtJ (m * t) m M j = firstOrderGradedRankBound d t m M j := by
    unfold mcaRankAtJ firstOrderGradedRankBound firstOrderGradedSourceCount
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with hlt
    · rfl
    · simp
  rw [hrank, Nat.mul_assoc]

/-- Exact symbolic monomial count at weighted degree `T` inside residual `(M_rem, μ_rem, h_rem)`. -/
def mcaSymCount (T M_rem μ_rem h_rem : ℕ) : ℕ :=
  let jMax := min (min μ_rem h_rem) (T / (d - 1))
  ∑ j ∈ range (jMax + 1),
    let b1Lo := d * j - T
    let b1Hi := min j M_rem
    if b1Lo ≤ b1Hi then (b1Hi + 1 - b1Lo) * (h_rem + 1 - j) else 0

/-- Exact `Final50Order` MCA elimination RHS for a factor `f` of `(d_f, b_f, h_f, W_f)`. -/
def final50McaRhs (D_cut M2 μ2 h2 df bf hf Wf : ℕ) : ℕ :=
  let kMax := (D_cut - 1) / lw
  ∑ lay ∈ range (kMax + 1),
    let a := lay + 1
    if a * df ≤ M2 ∧ a * bf ≤ μ2 ∧ a * hf ≤ h2 ∧ a * Wf + lay * lw ≤ D_cut - 1 then
      let Tk := D_cut - 1 - lay * lw
      lw * mcaSymCount (Tk - a * Wf) (M2 - a * df) (μ2 - a * bf) (h2 - a * hf)
    else 0

/-! ## Section 3: Concrete Anchor `F₁` (`m₁ = 15, M₁ = 2, μ₁ = 21, h₁ = 292`) -/

/-- Exact kernel-checked shifted-slot surplus of the anchor `F₁ (m₁ = 15, M₁ = 2, μ₁ = 21, h₁ = 292)`. -/
theorem anchor_slot_surplus :
    firstOrderCurveShiftedHeightSlotCount d t 15 2 21 1 292 =
      firstOrderCurveShiftedRowSlotBound d t 15 2 21 n 1 292 + 1603007627 := by
  decide +kernel

/-- Concrete primitive first-order symbolic anchor certificate `F₁` on ANY length-`2^30`
injective domain over ANY field `F`, vanishing on every degree-`≤ d` codeword with at least
`t = 759,250,125` agreements on `u₀ + z u₁`. -/
theorem anchor_symbolic_certificate {F : Type} [Field F]
    (dom : Fin n ↪ F) (u₀ u₁ : Fin n → F) :
    Nonempty (FirstOrderSymbolicCertificate (F := F) d t 15 2 21 (d + 1) 292 dom u₀ u₁
      (firstOrderColumns (D := d) (A := t) (m := 15) (M := 2) (μ := 21))) :=
  exists_finite_firstOrder_symbolic_certificate_of_heightSlotCount
    (by decide) le_rfl dom u₀ u₁ (anchor_slot_surplus ▸ Nat.lt_add_of_pos_right (by decide))

/-! ## Section 4: Complete `d_f = 2` and High `d_f = 1` `Final50Order` MCA elimination banks -/

/-- A `Final50Order` MCA elimination bin `(Wlo, Whi, hlo, hhi, mP, MP, hP, mC, MC, hC)`
covering all factors of weighted degree `W_f ∈ [Wlo, Whi]` and height `h_f ∈ [hlo, hhi]`. -/
structure Final50Bin where
  Wlo : ℕ
  Whi : ℕ
  hlo : ℕ
  hhi : ℕ
  mP : ℕ
  MP : ℕ
  hP : ℕ
  mC : ℕ
  MC : ℕ
  hC : ℕ
  deriving DecidableEq

/-- Exact check that a `Final50Order` surface `(m, M, h)` has strict elimination surplus over
all factors of `(df, bf, hlo, Wlo)`. -/
def checkFinal50Surf (df bf Wlo hlo m M h : ℕ) : Bool :=
  let D := m * t
  let μ := D / d
  decide (μ ≤ h ∧ n * mcaRank D m M h + final50McaRhs D M μ h df bf hlo Wlo < mcaDim D M h)

/-- All 5 `d_f = 2` bins partitioning `[2(d - 1), 15 t - 1] × [2, 292]` completely. -/
def df2Bins : List Final50Bin := [
  ⟨2 * (d - 1),     3 * d,        2, 292, 24, 3, 1080, 24, 3, 1080⟩,
  ⟨3 * d,           5 * d,        2, 292, 24, 3,  958, 24, 3,  958⟩,
  ⟨5 * d,           8 * d,        2, 292, 20, 3, 1002, 20, 3, 1002⟩,
  ⟨8 * d,          13 * d,        2, 292, 16, 3,  965, 16, 3,  965⟩,
  ⟨13 * d,         D1 - 1,        2, 292, 16, 3,  318, 16, 3,  318⟩
]

/-- All 20 high `d_f = 1` bins partitioning `[8 d - 1, 15 t - 1] × [1, 292]` completely. -/
def df1HighBins : List Final50Bin := [
  ⟨4294967287,  4563402744,   1,  16, 36, 9, 2466, 56, 16, 1299⟩,
  ⟨4294967287,  4563402744,  16,  55, 36, 8, 3981, 40,  9, 2226⟩,
  ⟨4294967287,  4563402744,  55, 146, 32, 8,  398, 32,  8,  398⟩,
  ⟨4294967287,  4563402744, 146, 292, 28, 7,  294, 28,  7,  294⟩,
  ⟨4563402743,  5100273655,   1,  16, 28, 7, 3614, 36,  8, 1725⟩,
  ⟨4563402743,  5100273655,  16,  55, 28, 7, 2749, 32,  7, 1764⟩,
  ⟨4563402743,  5100273655,  55, 146, 28, 7,  502, 28,  7,  502⟩,
  ⟨4563402743,  5100273655, 146, 292, 24, 6,  294, 24,  6,  294⟩,
  ⟨5100273654,  6174015477,   1,  16, 20, 5, 1395, 28,  6, 1150⟩,
  ⟨5100273654,  6174015477,  16,  55, 20, 5, 1142, 28,  6,  946⟩,
  ⟨5100273654,  6174015477,  55, 146, 20, 5,  485, 20,  5,  485⟩,
  ⟨5100273654,  6174015477, 146, 292, 20, 4,  294, 20,  4,  294⟩,
  ⟨6174015476,  8053063665,   1,  16, 16, 4,  619, 20,  4,  591⟩,
  ⟨6174015476,  8053063665,  16,  55, 16, 4,  544, 20,  4,  522⟩,
  ⟨6174015476,  8053063665,  55, 146, 16, 4,  349, 20,  4,  342⟩,
  ⟨6174015476,  8053063665, 146, 292, 16, 3,  294, 16,  3,  294⟩,
  ⟨8053063665, 11388751874,   1,  16, 16, 3,  370, 16,  3,  370⟩,
  ⟨8053063665, 11388751874,  16,  55, 16, 3,  345, 16,  3,  345⟩,
  ⟨8053063665, 11388751874,  55, 146, 16, 3,  280, 16,  3,  280⟩,
  ⟨8053063665, 11388751874, 146, 292, 16, 3,  294, 16,  3,  294⟩
]

set_option maxHeartbeats 4000000 in
/-- Kernel-verified `Final50Order` MCA elimination across all 5 `d_f = 2` bins. -/
theorem df2_final50_certified :
    df2Bins.all (fun b => checkFinal50Surf 2 2 b.Wlo b.hlo b.mP b.MP b.hP) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
/-- Kernel-verified `Final50Order` MCA elimination across all 20 high `d_f = 1` bins
(both primary `P` and companion `C` surfaces). -/
theorem df1_high_final50_certified :
    df1HighBins.all (fun b =>
      checkFinal50Surf 1 1 b.Wlo b.hlo b.mP b.MP b.hP &&
      checkFinal50Surf 1 1 b.Wlo b.hlo b.mC b.MC b.hC) = true := by
  decide +kernel

/-- Exact coverage theorem: every `d_f = 2` factor `(W_f, h_f)` with `2(d - 1) ≤ W_f ≤ D1 - 1`
and `2 ≤ h_f ≤ 292` falls inside one of the 5 `df2Bins`. -/
theorem df2Bins_cover {Wf hf : ℕ} (hW1 : 2 * (d - 1) ≤ Wf) (hW2 : Wf ≤ D1 - 1)
    (hh1 : 2 ≤ hf) (hh2 : hf ≤ 292) :
    ∃ b ∈ df2Bins, b.Wlo ≤ Wf ∧ Wf ≤ b.Whi ∧ b.hlo ≤ hf ∧ hf ≤ b.hhi := by
  by_cases h1 : Wf ≤ 3 * d
  · exact ⟨df2Bins[0], List.getElem_mem (by decide), hW1, h1, hh1, hh2⟩
  · by_cases h2 : Wf ≤ 5 * d
    · exact ⟨df2Bins[1], List.getElem_mem (by decide), by change 3 * d ≤ Wf; omega, h2, hh1, hh2⟩
    · by_cases h3 : Wf ≤ 8 * d
      · exact ⟨df2Bins[2], List.getElem_mem (by decide), by change 5 * d ≤ Wf; omega, h3, hh1, hh2⟩
      · by_cases h4 : Wf ≤ 13 * d
        · exact ⟨df2Bins[3], List.getElem_mem (by decide), by change 8 * d ≤ Wf; omega, h4, hh1, hh2⟩
        · exact ⟨df2Bins[4], List.getElem_mem (by decide), by change 13 * d ≤ Wf; omega, hW2, hh1, hh2⟩

/-- Exact coverage theorem: every high `d_f = 1` factor `(W_f, h_f)` with `8 * d - 1 ≤ W_f ≤ D1 - 1`
and `1 ≤ h_f ≤ 292` falls inside one of the 20 `df1HighBins`. -/
theorem df1HighBins_cover {Wf hf : ℕ} (hW1 : 8 * d - 1 ≤ Wf) (hW2 : Wf ≤ D1 - 1)
    (hh1 : 1 ≤ hf) (hh2 : hf ≤ 292) :
    ∃ b ∈ df1HighBins, b.Wlo ≤ Wf ∧ Wf ≤ b.Whi ∧ b.hlo ≤ hf ∧ hf ≤ b.hhi := by
  have h8 : 8 * d - 1 = 4294967287 := by decide
  have hD : D1 - 1 = 11388751874 := by decide
  rw [h8] at hW1; rw [hD] at hW2
  by_cases w1 : Wf ≤ 4563402744
  · by_cases k1 : hf ≤ 16
    · exact ⟨df1HighBins[0], List.getElem_mem (by decide), hW1, w1, hh1, k1⟩
    · by_cases k2 : hf ≤ 55
      · exact ⟨df1HighBins[1], List.getElem_mem (by decide), hW1, w1, by change 16 ≤ hf; omega, k2⟩
      · by_cases k3 : hf ≤ 146
        · exact ⟨df1HighBins[2], List.getElem_mem (by decide), hW1, w1, by change 55 ≤ hf; omega, k3⟩
        · exact ⟨df1HighBins[3], List.getElem_mem (by decide), hW1, w1, by change 146 ≤ hf; omega, hh2⟩
  · by_cases w2 : Wf ≤ 5100273655
    · by_cases k1 : hf ≤ 16
      · exact ⟨df1HighBins[4], List.getElem_mem (by decide), by change 4563402743 ≤ Wf; omega, w2, hh1, k1⟩
      · by_cases k2 : hf ≤ 55
        · exact ⟨df1HighBins[5], List.getElem_mem (by decide), by change 4563402743 ≤ Wf; omega, w2, by change 16 ≤ hf; omega, k2⟩
        · by_cases k3 : hf ≤ 146
          · exact ⟨df1HighBins[6], List.getElem_mem (by decide), by change 4563402743 ≤ Wf; omega, w2, by change 55 ≤ hf; omega, k3⟩
          · exact ⟨df1HighBins[7], List.getElem_mem (by decide), by change 4563402743 ≤ Wf; omega, w2, by change 146 ≤ hf; omega, hh2⟩
    · by_cases w3 : Wf ≤ 6174015477
      · by_cases k1 : hf ≤ 16
        · exact ⟨df1HighBins[8], List.getElem_mem (by decide), by change 5100273654 ≤ Wf; omega, w3, hh1, k1⟩
        · by_cases k2 : hf ≤ 55
          · exact ⟨df1HighBins[9], List.getElem_mem (by decide), by change 5100273654 ≤ Wf; omega, w3, by change 16 ≤ hf; omega, k2⟩
          · by_cases k3 : hf ≤ 146
            · exact ⟨df1HighBins[10], List.getElem_mem (by decide), by change 5100273654 ≤ Wf; omega, w3, by change 55 ≤ hf; omega, k3⟩
            · exact ⟨df1HighBins[11], List.getElem_mem (by decide), by change 5100273654 ≤ Wf; omega, w3, by change 146 ≤ hf; omega, hh2⟩
      · by_cases w4 : Wf ≤ 8053063665
        · by_cases k1 : hf ≤ 16
          · exact ⟨df1HighBins[12], List.getElem_mem (by decide), by change 6174015476 ≤ Wf; omega, w4, hh1, k1⟩
          · by_cases k2 : hf ≤ 55
            · exact ⟨df1HighBins[13], List.getElem_mem (by decide), by change 6174015476 ≤ Wf; omega, w4, by change 16 ≤ hf; omega, k2⟩
            · by_cases k3 : hf ≤ 146
              · exact ⟨df1HighBins[14], List.getElem_mem (by decide), by change 6174015476 ≤ Wf; omega, w4, by change 55 ≤ hf; omega, k3⟩
              · exact ⟨df1HighBins[15], List.getElem_mem (by decide), by change 6174015476 ≤ Wf; omega, w4, by change 146 ≤ hf; omega, hh2⟩
        · by_cases k1 : hf ≤ 16
          · exact ⟨df1HighBins[16], List.getElem_mem (by decide), by change 8053063665 ≤ Wf; omega, hW2, hh1, k1⟩
          · by_cases k2 : hf ≤ 55
            · exact ⟨df1HighBins[17], List.getElem_mem (by decide), by change 8053063665 ≤ Wf; omega, hW2, by change 16 ≤ hf; omega, k2⟩
            · by_cases k3 : hf ≤ 146
              · exact ⟨df1HighBins[18], List.getElem_mem (by decide), by change 8053063665 ≤ Wf; omega, hW2, by change 55 ≤ hf; omega, k3⟩
              · exact ⟨df1HighBins[19], List.getElem_mem (by decide), by change 8053063665 ≤ Wf; omega, hW2, by change 146 ≤ hf; omega, hh2⟩

/-! ## Section 5: All 45 distinct low/mid `d_f = 1` LP primary & companion surfaces exist over any field -/

/-- Exact check that a first-order MCA surface `(m, M, h)` has strict shifted-slot surplus. -/
def checkMcaSurplus (m M h : ℕ) : Bool :=
  let D := m * t
  let μ := D / d
  decide (μ ≤ h ∧ n * mcaRank D m M h < mcaDim D M h)

/-- All 45 unique `(m, M, h)` surfaces used across the 40 low/mid `[d - 1, 8 d) × [1, 292]`
coupled-`w_f` LP bins (using `h = 177` for `(12, 3)` on `h_f ≤ 146` so every surface also has
strict plain shifted-slot surplus, with `+10` rational-Farkas height margin). -/
def df1LowSurfaces : List (ℕ × ℕ × ℕ) := [
  (12, 3, 177), (12, 3, 323),
  (16, 4, 329), (16, 4, 792), (16, 4, 1855), (16, 4, 2264), (16, 6, 209), (16, 6, 281),
  (20, 8, 263), (20, 8, 335), (20, 8, 707), (20, 8, 1617), (20, 8, 1967), (20, 8, 3104),
  (20, 8, 7674), (20, 8, 9432), (24, 6, 194), (24, 6, 340), (24, 6, 2623), (24, 6, 4194),
  (24, 9, 231), (28, 7, 200), (28, 7, 346), (28, 7, 870), (28, 7, 1427), (28, 7, 2958),
  (28, 7, 4482), (28, 10, 200), (28, 10, 346), (28, 10, 3537), (28, 10, 5240),
  (28, 12, 720), (28, 12, 897), (32, 9, 206), (32, 9, 352), (32, 9, 5436), (32, 9, 8586),
  (36, 11, 1359), (36, 11, 2278), (36, 14, 1269), (40, 13, 1653), (40, 15, 1199),
  (40, 17, 1604), (44, 15, 2685), (44, 19, 1522)
]

set_option maxHeartbeats 8000000 in
/-- Kernel-verified shifted-slot surplus for all 45 low/mid `d_f = 1` LP surfaces. -/
theorem df1_low_surfaces_certified :
    df1LowSurfaces.all (fun s => checkMcaSurplus s.1 s.2.1 s.2.2) = true := by
  decide +kernel

/-- Generic constructor turning any verified `(m, M, h)` entry into a real primitive
`FirstOrderSymbolicCertificate` over any length-`2^30` injective domain over any field `F`. -/
theorem symbolic_certificate_of_check {F : Type} [Field F]
    (dom : Fin n ↪ F) (u₀ u₁ : Fin n → F)
    {m M h : ℕ} (hchk : checkMcaSurplus m M h = true) :
    Nonempty (FirstOrderSymbolicCertificate (F := F) d t m M (m * t / d) (d + 1) h dom u₀ u₁
      (firstOrderColumns (D := d) (A := t) (m := m) (M := M) (μ := m * t / d))) := by
  unfold checkMcaSurplus at hchk
  have hspec := of_decide_eq_true hchk
  apply exists_finite_firstOrder_symbolic_certificate_of_heightSlotCount (by decide) le_rfl dom u₀ u₁
  rw [← n_mul_mcaRank_eq_rowSlotBound hspec.1, ← mcaDim_eq_heightSlotCount hspec.1]
  exact hspec.2

/-- Every single one of the 45 low/mid LP surfaces exists as a concrete primitive
`FirstOrderSymbolicCertificate` over any field `F`. -/
theorem df1_low_symbolic_certificates {F : Type} [Field F]
    (dom : Fin n ↪ F) (u₀ u₁ : Fin n → F)
    {m M h : ℕ} (hmem : (m, M, h) ∈ df1LowSurfaces) :
    Nonempty (FirstOrderSymbolicCertificate (F := F) d t m M (m * t / d) (d + 1) h dom u₀ u₁
      (firstOrderColumns (D := d) (A := t) (m := m) (M := M) (μ := m * t / d))) := by
  have hchk : checkMcaSurplus m M h = true :=
    List.all_eq_true.mp df1_low_surfaces_certified (m, M, h) hmem
  exact symbolic_certificate_of_check dom u₀ u₁ hchk

/-- Every `d_f = 2` elimination surface exists as a concrete primitive `FirstOrderSymbolicCertificate`. -/
theorem df2_symbolic_certificates {F : Type} [Field F]
    (dom : Fin n ↪ F) (u₀ u₁ : Fin n → F)
    {b : Final50Bin} (hmem : b ∈ df2Bins) :
    Nonempty (FirstOrderSymbolicCertificate (F := F) d t b.mP b.MP (b.mP * t / d) (d + 1) b.hP dom u₀ u₁
      (firstOrderColumns (D := d) (A := t) (m := b.mP) (M := b.MP) (μ := b.mP * t / d))) := by
  have hchk := List.all_eq_true.mp df2_final50_certified b hmem
  unfold checkFinal50Surf at hchk
  have hspec := of_decide_eq_true hchk
  apply symbolic_certificate_of_check dom u₀ u₁
  unfold checkMcaSurplus
  exact decide_eq_true ⟨hspec.1, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hspec.2⟩

/-- Every high `d_f = 1` primary and companion elimination surface exists as a concrete primitive
`FirstOrderSymbolicCertificate`. -/
theorem df1_high_symbolic_certificates {F : Type} [Field F]
    (dom : Fin n ↪ F) (u₀ u₁ : Fin n → F)
    {b : Final50Bin} (hmem : b ∈ df1HighBins) :
    Nonempty (FirstOrderSymbolicCertificate (F := F) d t b.mP b.MP (b.mP * t / d) (d + 1) b.hP dom u₀ u₁
      (firstOrderColumns (D := d) (A := t) (m := b.mP) (M := b.MP) (μ := b.mP * t / d))) ∧
    Nonempty (FirstOrderSymbolicCertificate (F := F) d t b.mC b.MC (b.mC * t / d) (d + 1) b.hC dom u₀ u₁
      (firstOrderColumns (D := d) (A := t) (m := b.mC) (M := b.MC) (μ := b.mC * t / d))) := by
  have hchk := List.all_eq_true.mp df1_high_final50_certified b hmem
  simp only [Bool.and_eq_true] at hchk
  have hP := of_decide_eq_true hchk.1
  have hC := of_decide_eq_true hchk.2
  refine ⟨symbolic_certificate_of_check dom u₀ u₁ ?_, symbolic_certificate_of_check dom u₀ u₁ ?_⟩
  · unfold checkMcaSurplus
    exact decide_eq_true ⟨hP.1, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hP.2⟩
  · unfold checkMcaSurplus
    exact decide_eq_true ⟨hC.1, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hC.2⟩

#print axioms pivot_params
#print axioms ks_rank_surplus
#print axioms ks_order_surface
#print axioms anchor_slot_surplus
#print axioms anchor_symbolic_certificate
#print axioms df2_final50_certified
#print axioms df1_high_final50_certified
#print axioms df1_low_surfaces_certified
#print axioms df2Bins_cover
#print axioms df1HighBins_cover
#print axioms df2_symbolic_certificates
#print axioms df1_high_symbolic_certificates
#print axioms df1_low_symbolic_certificates

end ArkLib.ProximityGap.Frontier.PivotHalfDrdosSurfaces
