/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineCofactorPopulation
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineLossAccounting
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineCofactorSelection

/-! # Production population bound with joint degree and loss allocation

All heads, interpolation surfaces, polynomial sections and factor assignments
are constructed. Four-corner certificates price actual tangent heights against
one companion degree, one parent value degree and one positive parent loss.
The integer scale permits rational prices without rounding per component.
-/
set_option autoImplicit false
namespace ArkLib.ProximityGap.Frontier.ReceivedLineLossPopulation
open Finset Polynomial Code
open _root_.ProximityGap _root_.ProximityGap.MCAThresholdLedger
open TwoSurfaceFactorAccounting GeneralLinearFactorExtraction SecondPrimeCoordinateWeight
open WeightedSylvesterDegree SecondPrimeEighthAssembly HalfPredecessorBadEventRichPointBridge
open HalfPredecessorLineCoreGeometry HalfPredecessorSecantLines SecondPrimeLevelPrice
open SecondPrimeResidualAccounting SecondPrimeConditionedPipeline SecondPrimeAnchoredPipeline
open ReceivedLineSectionCap ReceivedLineHeightDiscount ReceivedLineNewtonLoss
open ReceivedLineFactorHeight ReceivedLineResidualAccounting QuadraticOwnershipSurface
open FixedHassePopulation (Level)
open scoped NNReal ENNReal

open ReceivedLineCofactorPopulation (parentLoss savingSlope)
open ReceivedLineLossPrice ReceivedLineLossAccounting

/-- Computable joint-price certificate at one actual parent and factor degree. -/
def Row (n d t c : ℕ) (prim comp : Shape) (p : ℕ)
    (levels : List (ℕ × ℕ)) (jets : ℕ → ℕ → Level) (slopes : ℕ → ℕ → ℕ)
    (l b scale α β γ : ℕ) : Prop :=
  let W := prim.weight t d p - 1 - (l - b) * d
  let T := prim.weight t d p - 1 + (n - t) * l - (prim.r * n - prim.drop * p * c)
  let ζ := slopes l b
  let j := jets l b
  let den := (j.gap - 1) / ((j.s + 2).choose 2 - p * (j.r + 2).choose 2) + 1
  let v := lossCoefficients j.s j.a n d (n - t) W b ζ den
  ζ < b ∧
  FixedHasseSectionCap.JetRoom j.s j.a p j.r c (t - c) j.gap n d t ∧
  comp.s * (comp.s - 1) ≤ max ((2 * b - 2) * W - b * (b - 1) * d) b ∧
  scale * (if b ≤ j.s * (j.s - 1) then chainPrice levels n d t W (j.s * (j.s
    - 1)) b else 0) ≤ α * b + β * b ∧
  scale * (v.1 * b) ≤ den * (α * b + β * b) + scale * v.2.2.1 ∧
  scale * (v.1 * comp.s) ≤ den * (α * comp.s + β * b) + scale * v.2.2.1 ∧
  scale * ((v.1 + v.2.1 * T) * b) ≤ den * (α * b + β * b + γ * T) + scale * (v.2.2.1
    + v.2.2.2 * T) ∧
  scale * ((v.1 + v.2.1 * T) * comp.s) ≤ den * (α * comp.s + β * b + γ * T)
    + scale * (v.2.2.1 + v.2.2.2 * T)

instance (n d t c : ℕ) (prim comp : Shape) (p : ℕ)
    (levels : List (ℕ × ℕ)) (jets : ℕ → ℕ → Level) (slopes : ℕ → ℕ → ℕ)
    (l b scale α β γ : ℕ) :
    Decidable (Row n d t c prim comp p levels jets slopes l b scale α β γ) := by
  unfold Row
  infer_instance

section Pipeline
variable {I F : Type} [Fintype I] [Nonempty I]
variable [Field F] [Finite F] [DecidableEq F]

/-- Full unrestricted bad-scalar bound. Only arithmetic tables and the field
characteristic are assumptions: all polynomial and geometric data are built. -/
theorem badCount_le (n d t e H c J pmax B : ℕ) (prim comp : ℕ → Shape)
    (Eprim Ecomp : ℕ → Envelope) (L : ℕ → ℕ)
    (levels : ℕ → List (ℕ × ℕ)) (jets : ℕ → ℕ → ℕ → Level) (headCap : ℕ → ℕ)
    (slopes : ℕ → ℕ → ℕ → ℕ) (scale : ℕ) (hscale : 0 < scale)
    (alpha beta gamma : ℕ → ℕ → ℕ)
    {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom (d + 1) δ u)
    (hn : Fintype.card I = n) (ht : t ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (hte : t + e = n) (hdt : d < t) (hJt : n * d < t ^ 2)
    (hH : 0 < H) (hc : c ≤ t - e / H) (hover : n + 2 * d < 3 * c)
    (hJ : n < (J * c ^ 2 + (c + (J - 1) * d) - 1) / (c + (J - 1) * d))
    (hheads : ∀ j < J, IntegerQuadraticHeads.headMass n e d c j ≤ headCap (min j pmax))
    (hshape : ∀ p < pmax + 1, Room (prim p) (Eprim p) n d t c p ∧ Room (comp p) (Ecomp p) n d t c p)
    (hcut : ∀ p < pmax + 1, H ≤ L p ∧
      (prim p).b * (comp p).s + (comp p).b * (prim p).s ≤ L p ∧
      1 ≤ (comp p).s ∧ (comp p).s < L p + 1 ∧
      ((comp p).s * (L p + 1 - (comp p).s) + 3 * (L p + 1) * ((comp p).s - 1)) * n <
        (L p + 1) * (L p + 1 - (comp p).s) * (t - d))
    (hchar : ∀ p < pmax + 1,
      max ((2 * (prim p).b - 2) * ((prim p).weight t d p - 1)) (prim p).b < ringChar F)
    (htable : ∀ p < pmax + 1, ∀ l < (prim p).b + 1,
      scale * L p ≤ beta p l ∧
      scale * (headCap p + (prim p).s) + alpha p l * (comp p).s + beta p l * l +
        gamma p l * ((prim p).weight t d p - 1 + (n - t) * l - ((prim p).r * n
          - (prim p).drop * p * c)) ≤ scale * B ∧
      ∀ b < l + 1, 2 ≤ b → Row n d t c (prim p) (comp p) p (levels p) (jets p) (slopes p) l b scale
        (alpha p l) (beta p l) (gamma p l)) :
    fam.G.card ≤ B := by
  classical
  let _ := Fintype.ofFinite F
  have : Infinite (RatFunc F) := ratFunc_infinite F
  let φ := ratFuncHom F
  let domK : I ↪ RatFunc F := dom.trans ⟨φ, φ.injective⟩
  -- Step 1: the removed heads.
  let R := (lineParameters fam).filter fun h => H < (pointsOn fam h).card
  let G0 := fam.G \ R.biUnion (pointsOn fam)
  obtain ⟨hRcore', hNoHead⟩ := removed_heads fam hn ht hte hH
  have hRsub : R ⊆ lineParameters fam := Finset.filter_subset _ _
  have hRcore : ∀ h ∈ R, c ≤ (jointCore dom (u 0) (u 1) h.1 h.2).card :=
    fun h hh => hc.trans (hRcore' h hh)
  have hRJ : R.card < J := card_lt_of_union_overflow fam hn R hRsub hRcore hJ
  have hRmass := IntegerQuadraticHeads.head_mass_le fam hn ht hte R hRsub hRcore hover
  have hcapR := hheads R.card hRJ
  -- Step 2: choose `p` removed heads and their cores.
  set p := min R.card pmax with hpdef
  have hp : p < pmax + 1 := by omega
  obtain ⟨heads, hinj, hmem⟩ := enumerate_finset R (m := p) (min_le_left _ _)
  let Cr : Fin p → Finset I := fun i => jointCore dom (u 0) (u 1) (heads i).1 (heads i).2
  have hCc : ∀ i, c ≤ (Cr i).card := fun i => hRcore _ (hmem i)
  have hCd : ∀ i j, i ≠ j → (Cr i ∩ Cr j).card ≤ d := fun i j hij => by
    simpa using pairwise_core_inter_le fam (by omega) (hRsub (hmem i)) (hRsub (hmem j))
      (fun h => hij (hinj h))
  obtain ⟨own, hown, hsum, hsq, hmeet⟩ := ownership Cr hCc hCd
  -- Every remaining label meets the chosen cores in at most `p d` agreement sites.
  have hmeetG0 : ∀ z ∈ G0,
      ∑ x ∈ fullAgreement dom (u 0) (u 1) z (fam.q z), own x ≤ p * d := by
    intro z hz
    obtain ⟨hzG, hzR⟩ := Finset.mem_sdiff.mp hz
    refine (hmeet _).trans ?_
    calc ∑ i, (fullAgreement dom (u 0) (u 1) z (fam.q z) ∩ Cr i).card
        ≤ ∑ _i : Fin p, d := by
          apply Finset.sum_le_sum
          intro i _
          have hdeg := lineParameter_degree_lt fam (hRsub (hmem i))
          have hqz := fam.degree_lt z hzG
          apply agreement_core_inter_le dom (u 0) (u 1) (fam.q z) (heads i).1 (heads i).2 z
            (by omega) (by omega) (by omega)
          intro heq
          exact hzR (Finset.mem_biUnion.mpr
            ⟨heads i, hmem i, (mem_pointsOn_iff fam _ z).mpr ⟨hzG, heq⟩⟩)
      _ = p * d := by simp
  have hrootGen (Q : (RatFunc F)[X][X][X])
      (hQr : ∀ z : RatFunc F, ∀ q : (RatFunc F)[X], q.natDegree ≤ d →
        ∀ S : Finset I, t ≤ S.card → ∑ x ∈ S, own x ≤ p * d →
        (∀ x ∈ S, q.eval (domK x) = φ (u 0 x) + z * φ (u 1 x)) →
        Q.eval₂ (evalRingHom (C z)) q = 0) :
      ∀ z ∈ G0, Q.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0 := by
    intro z hz
    have hzG := (Finset.mem_sdiff.mp hz).1
    refine hQr (φ z) ((fam.q z).map φ)
      (natDegree_map_le.trans (by have := fam.degree_lt z hzG; omega))
      (fullAgreement dom (u 0) (u 1) z (fam.q z)) (ht.trans (fam.threshold_le z hzG))
      (hmeetG0 z hz) ?_
    intro x hx
    have hag := (Finset.mem_filter.mp hx).2
    simpa only [domK, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
      eval_map_apply, map_add, map_mul] using congrArg φ hag
  -- Step 3: the conditioned surfaces.
  obtain ⟨⟨hw1, hd1, hr1, he1, hl1, hc1⟩, ⟨hw2, hd2, hr2, he2, hl2, hc2⟩⟩ := hshape p hp
  obtain ⟨Q₁, hQ₁ne, hQ₁supp, hQ₁orders, hQ₁root⟩ :=
    ReceivedLineInterpolation.exists_surface_orders (t := t) domK
    (fun x => φ (u 0 x)) (fun x => φ (u 1 x)) (Eprim p) own hown hsum hsq hw1 hd1 hr1 le_rfl he1
    (fun m hm => hl1 m (by omega)) (by rw [hn]; exact hc1)
  obtain ⟨Q₂, hQ₂ne, hQ₂supp, hQ₂root⟩ :=
    QuadraticOwnershipSurface.exists_surface_count (t := t) domK
    (fun x => φ (u 0 x)) (fun x => φ (u 1 x)) (Ecomp p) own hown hsum hsq hw2 hd2 hr2 le_rfl he2
    (fun m hm => hl2 m (by omega)) (by rw [hn]; exact hc2)
  have hcontactQ : (prim p).r * n - (prim p).drop * p * c ≤
      ∑ x, receivedOrder Q₁ (domK x) (φ (u 0 x)) (φ (u 1 x)) := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hQ₁orders x)
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ =>
      Nat.sub_add_cancel (show (prim p).drop * own x ≤ (prim p).r from
        (Nat.mul_le_mul_left _ (hown x)).trans hd1))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum] at he
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hn] at he
    have hc1 : (prim p).drop * (p * c) = (prim p).drop * p * c := by ring
    have hc2 : n * (prim p).r = (prim p).r * n := by ring
    omega
  obtain ⟨hQ₁Deg, hQ₁Tot, hQ₁Wt⟩ := surface_bounds_of_support hQ₁supp
  obtain ⟨hQ₂Deg, hQ₂Tot, _⟩ := surface_bounds_of_support hQ₂supp
  obtain ⟨hLH, hLres, hs2, hs2L, hgap⟩ := hcut p hp
  have hComp := companion_dvd_on φ fam G0 Q₁ Q₂ hQ₁ne hQ₁Deg hQ₁Tot hQ₂Deg hQ₂Tot
    (hrootGen Q₂ hQ₂root) hLres
  have hNoHead' : ∀ h ∈ lineParameters fam, ∀ G ⊆ G0, G ⊆ pointsOn fam h → G.card ≤ L p :=
    fun h hh G hG hGh => (hNoHead h hh G hG hGh).trans hLH
  -- Crop the actual cores: the fixed-jet local charge needs an upper bound too.
  have hcrops : ∀ i : Fin p, ∃ A : Finset I, A ⊆ Cr i ∧ A.card = c :=
    fun i => Finset.exists_subset_card_eq (hCc i)
  choose Cfix hCsub hCcard using hcrops
  have hanc_deg : ∀ i, (heads i).1.natDegree ≤ d ∧ (heads i).2.natDegree ≤ d := fun i => by
    obtain ⟨h1, h2⟩ := lineParameter_degree_lt fam (hRsub (hmem i))
    exact ⟨Nat.le_of_lt_succ h1, Nat.le_of_lt_succ h2⟩
  have hanc_ag : ∀ i, ∀ x ∈ Cfix i,
      (heads i).1.eval (dom x) = u 0 x ∧ (heads i).2.eval (dom x) = u 1 x :=
    fun i x hx => (Finset.mem_filter.mp (hCsub i hx)).2
  have hanc_en : ∀ i, t ≤ (Cfix i).card + (t - c) := by
    intro i
    rw [hCcard i]
    omega
  have hcharK := char_ok_of_ringChar_gt (hchar p hp)
  have hqAll : ∀ z ∈ G0, ((fam.q z).map φ).natDegree ≤ d := by
    intro z hz
    exact natDegree_map_le.trans (by
      have := fam.degree_lt z ((Finset.mem_sdiff.mp hz).1)
      omega)
  have herrAll : ∀ z ∈ G0, (Finset.univ.filter fun x =>
      ((fam.q z).map φ).eval (domK x) ≠ φ (u 0 x) + φ z * φ (u 1 x)).card ≤ n - t := by
    intro z hz
    have hag := ht.trans (fam.threshold_le z ((Finset.mem_sdiff.mp hz).1))
    have he : (Finset.univ.filter fun x =>
        ((fam.q z).map φ).eval (domK x) = φ (u 0 x) + φ z * φ (u 1 x)) =
        fullAgreement dom (u 0) (u 1) z (fam.q z) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, fullAgreement,
        domK, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
        eval_map_apply, ← map_add, ← map_mul, φ.injective.eq_iff]
    have hc := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset I))
      (p := fun x => ((fam.q z).map φ).eval (domK x) = φ (u 0 x) + φ z * φ (u 1 x))
    rw [he, Finset.card_univ, hn] at hc
    simp only [ne_eq]
    omega
  have hcapLocal : ∀ (W : ℕ) (f : (RatFunc F)[X][X][X]) (G : Finset F), Irreducible f →
      2 ≤ f.natDegree → f ∣ Q₁ → f ∣ Q₂ → TotalDegreeLe f (comp p).s → weight d f ≤ W →
      W ≤ (prim p).weight t d p - 1 →
      W = (prim p).weight t d p - 1 - (Q₁.natDegree - f.natDegree) * d →
      f.natDegree ≤ (prim p).b → G ⊆ G0 → L p < G.card →
      (∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0) →
      scale * G.card ≤ alpha p Q₁.natDegree * Bivariate.totalDegree f +
        beta p Q₁.natDegree * f.natDegree + gamma p Q₁.natDegree *
          (weight d f + (n - t) * f.natDegree
            - ∑ x, receivedOrder f (domK x) (φ (u 0 x)) (φ (u 1 x))) := by
    intro W f G hIrr hb2 hdiv hcompDiv hTot hWt hWle hWeq hble hG hlarge hroot
    have hcompDeg : f.natDegree ≤ (comp p).b :=
      (natDegree_le_of_dvd hcompDiv hQ₂ne).trans hQ₂Deg
    have hresultant : f.natDegree * (prim p).s + Q₁.natDegree * (comp p).s < G.card := by
      have h1 := Nat.mul_le_mul_right (prim p).s hcompDeg
      have h2 := Nat.mul_le_mul_right (comp p).s hQ₁Deg
      omega
    have hq : ∀ z ∈ G, ((fam.q z).map φ).natDegree ≤ d :=
      fun z hz => hqAll z (hG hz)
    have herr : ∀ z ∈ G, (Finset.univ.filter fun x =>
        ((fam.q z).map φ).eval (domK x) ≠ φ (u 0 x) + φ z * φ (u 1 x)).card ≤ n - t :=
      fun z hz => herrAll z (hG hz)
    have hcharF : ∀ k : ℕ, 0 < k →
        k ≤ max ((2 * f.natDegree - 2) * W - f.natDegree * (f.natDegree - 1) * d)
          f.natDegree → (k : RatFunc F) ≠ 0 := by
      intro k hk hkle
      apply hcharK k hk
      have h1 : (2 * f.natDegree - 2) * W - f.natDegree * (f.natDegree - 1) * d ≤
          (2 * (prim p).b - 2) * ((prim p).weight t d p - 1) := by
        apply (Nat.sub_le _ _).trans
        exact Nat.mul_le_mul (by omega) hWle
      exact hkle.trans (max_le_max h1 hble)
    let jet := jets p Q₁.natDegree f.natDegree
    let debt := weight d f + (n - t) * f.natDegree-
      ∑ x, receivedOrder f (domK x) (φ (u 0 x)) (φ (u 1 x))
    let Δ := (t - d) * f.natDegree + debt
    let ζ := slopes p Q₁.natDegree f.natDegree
    have hrow := (htable p hp Q₁.natDegree (by omega)).2.2 f.natDegree
      (by have := natDegree_le_of_dvd hdiv hQ₁ne; omega) hb2
    have hζ : ζ < f.natDegree := hrow.1
    have hfc₀ := ReceivedLineCofactorSelection.factor_order φ Q₁ f hQ₁ne hIrr
      (by omega) hdiv hTot hQ₁Tot G (fun z => (fam.q z).map φ) hroot hresultant
      domK (fun x => φ (u 0 x)) (fun x => φ (u 1 x)) d (n - t)
      ((prim p).weight t d p - 1) ((prim p).r * n - (prim p).drop * p * c)
      hq herr hQ₁Wt hcontactQ
    have hdebt : debt ≤ (prim p).weight t d p - 1 + (n - t) * Q₁.natDegree-
        ((prim p).r * n - (prim p).drop * p * c) := by
      dsimp only [debt]
      omega
    have hfc : (n - d) * f.natDegree + weight d f - Δ ≤
        ∑ x, receivedOrder f (domK x) (φ (u 0 x)) (φ (u 1 x)) := by
      have he : n - d = (n - t) + (t - d) := by omega
      dsimp only [Δ, debt]
      rw [he, Nat.add_mul]
      omega
    have hh := ReceivedLinePopulation.population_le (s := jet.s) (a := jet.a) (r := jet.r)
      (D := jet.gap) (chainPrice_cap (levels p)) φ fam ht (hn ▸ hJt)
      f hIrr hb2 (totalDegreeLe_self f) hWt hcharF heads hinj hanc_deg Cfix (fun i => (hCcard i).le)
      hanc_ag hanc_en ζ Δ hζ (by simpa only [hn, domK,
        Function.Embedding.trans_apply, Function.Embedding.coeFn_mk] using hfc)
      G (hG.trans Finset.sdiff_subset) hroot
    have hbm : f.natDegree ≤ Bivariate.totalDegree f := by
      have ht := totalDegreeLe_self f f.natDegree (leadingCoeff_ne_zero.mpr hIrr.ne_zero)
      omega
    have hm := totalDegree_le_of_totalDegreeLe hTot
    have hdeg := natDegree_le_of_dvd hdiv hQ₁ne
    subst W
    rcases hrow with ⟨_,hr,hg,hlo,he1,he2,he3,he4⟩
    have hprice := all_degree_loss (chainPrice (levels p)) jet.s jet.a p jet.r c (t - c)
      jet.gap n d t (n - t) ((prim p).weight t d p - 1 - (Q₁.natDegree - f.natDegree) * d)
      f.natDegree ζ (comp p).s
      ((prim p).weight t d p - 1 + (n - t) * Q₁.natDegree - ((prim p).r * n
        - (prim p).drop * p * c))
      scale (alpha p Q₁.natDegree) (beta p Q₁.natDegree) (gamma p Q₁.natDegree)
      hb2 (by omega) (by omega) hr hg hlo ⟨he1,he2,he3,he4⟩
      (Bivariate.totalDegree f) debt hbm hm hdebt
    apply le_trans _ hprice
    simpa only [hn] using Nat.mul_le_mul_left scale hh
  have htableQ := htable p hp Q₁.natDegree (by omega)
  have hLres' : (prim p).b * (comp p).s + (prim p).s * Q₂.natDegree ≤ L p := by
    have hh := Nat.mul_le_mul_left (prim p).s hQ₂Deg
    nlinarith only [hh,hLres]
  have hTot := residual_shared_loss φ fam G0 Finset.sdiff_subset hn ht hdt hs2 hs2L Q₁ Q₂
    hQ₁ne hQ₂ne hQ₁Deg hQ₁Tot hQ₁Wt hQ₂Tot (hrootGen Q₁ hQ₁root) hComp hgap hNoHead'
    domK (fun x => φ (u 0 x)) (fun x => φ (u 1 x)) (n - t)
    ((prim p).r * n - (prim p).drop * p * c) scale
    (alpha p Q₁.natDegree) (beta p Q₁.natDegree) (gamma p Q₁.natDegree)
    htableQ.1 hcontactQ hLres' hqAll herrAll hcapLocal
  have hAlloc := htableQ.2.1
  -- Step 6: combine.
  have hsplit : fam.G.card ≤ (R.biUnion (pointsOn fam)).card + G0.card := by
    have h1 : G0.card + (fam.G ∩ R.biUnion (pointsOn fam)).card = fam.G.card :=
      Finset.card_sdiff_add_card_inter fam.G (R.biUnion (pointsOn fam))
    have h2 : (fam.G ∩ R.biUnion (pointsOn fam)).card ≤ (R.biUnion (pointsOn fam)).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  have hR := Nat.mul_le_mul_left scale (hRmass.trans hcapR)
  have hs := Nat.mul_le_mul_left scale hsplit
  exact Nat.le_of_mul_le_mul_left (by nlinarith only [hR,hs,hTot,hAlloc]) hscale

end Pipeline
#print axioms badCount_le
end ArkLib.ProximityGap.Frontier.ReceivedLineLossPopulation
