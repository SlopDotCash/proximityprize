/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineCofactorPopulation
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineSharedAccounting
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineCompatibilityBudget
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineOccupancyReserve

/-! # Unrestricted population with a compatibility reserve

Conditioned interpolation constructs both surfaces. Cofactor witnesses supply
contacts, and affine prices share the companion's degree across the large
assigned factors, retaining scalar exceptions and every small assignment.
-/
set_option autoImplicit false
namespace ArkLib.ProximityGap.Frontier.ReceivedLineOccupancyPopulation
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
open ReceivedLineSharedPrice ReceivedLineSharedAccounting

/-- One ordinary section-price certificate, at a chosen weight and loss cap. -/
def PriceRow (n d t c p : ℕ) (levels : List (ℕ × ℕ))
    (j : Level) (b W Δ M α β : ℕ) : Prop :=
  let ζ := savingSlope n d W b Δ
  let den := (j.gap - 1) / ((j.s + 2).choose 2 - p * (j.r + 2).choose 2) + 1
  let pair := coefficients j.s j.a n d W b ζ Δ den
  FixedHasseSectionCap.JetRoom j.s j.a p j.r c (t - c) j.gap n d t ∧
  M * (M - 1) ≤ max ((2 * b - 2) * W - b * (b - 1) * d) b ∧
  (if b ≤ j.s * (j.s - 1) then chainPrice levels n d t W (j.s * (j.s - 1)) b else 0) ≤
    α * b + β * b ∧
  pair.1 * b ≤ den * (α * b + β * b) + pair.2 ∧
  pair.1 * M ≤ den * (α * M + β * b) + pair.2

/-- Compact integer certificate for the cofactor reserve. Zero `v` selects the
three-section compatibility reserve; positive `v` selects integer occupancy. -/
structure Config where
  u : ℕ
  v : ℕ
  L : ℕ
  K : ℕ
  B : ℕ
  splitDen : ℕ
  deriving DecidableEq

def Valid (n d t c p : ℕ) (q : Config) : Prop :=
  0 < q.K ∧ q.L * d ≤ q.B ∧
  if q.v = 0 then (q.L = 0 ∧ q.K = 1 ∧ q.B = 0) ∨ (q.L = 1 ∧ q.K = 2 ∧ q.B = t - d) else
    q.u ≤ q.v ∧ q.K = (q.v - q.u) * (q.u + q.v + 1) ∧
    q.L + q.K = 2 * (q.v - q.u) * (p - 1) ∧
    q.B + (p - 1) * (p - 1 - 1) * d + q.v * (q.v + 1) * n = q.K * (n - t) + 2 * q.v * (p - 1) * c

instance (n d t c p : ℕ) (q : Config) : Decidable (Valid n d t c p q) := by
  unfold Valid
  infer_instance

/-- Both sides of the weight split are checked with the same allocation. -/
def Row (n d t c : ℕ) (prim comp : Shape) (p : ℕ) (cfg : Config)
    (levels : List (ℕ × ℕ)) (jets : ℕ → ℕ → Level) (l b α β : ℕ) : Prop :=
  let Wq := prim.weight t d p - 1
  let W := Wq - (l - b) * d
  let T := Wq + (n - t) * l - (prim.r * n - prim.drop * p * c)
  let S := (l - b) * (cfg.B - cfg.L * d)
  let k := min (W - b * d) (S / cfg.splitDen)
  ((l - b) * d + k ≤ Wq ∧ cfg.L * k ≤ S) ∧
  PriceRow n d t c p levels (jets l b) b (W - k) (T + (t - d) * b) comp.s α β ∧
  PriceRow n d t c p levels (jets l b) b W (T - (S - cfg.L * k) / cfg.K + (t - d) * b) comp.s α β

instance (n d t c : ℕ) (prim comp : Shape) (p : ℕ) (cfg : Config)
    (levels : List (ℕ × ℕ)) (jets : ℕ → ℕ → Level) (l b α β : ℕ) :
    Decidable (Row n d t c prim comp p cfg levels jets l b α β) := by
  unfold Row PriceRow
  infer_instance

section Pipeline
variable {I F : Type} [Fintype I] [Nonempty I]
variable [Field F] [Finite F] [DecidableEq F]

set_option maxHeartbeats 800000 in
/-- Full unrestricted bad-scalar bound. Only arithmetic tables and the field
characteristic are assumptions: all polynomial and geometric data are built. -/
theorem badCount_le (n d t e H c J pmax B : ℕ) (prim comp : ℕ → Shape)
    (Eprim Ecomp : ℕ → Envelope) (L : ℕ → ℕ)
    (levels : ℕ → List (ℕ × ℕ)) (jets : ℕ → ℕ → ℕ → Level) (headCap : ℕ → ℕ)
    (alpha beta : ℕ → ℕ → ℕ) (config : ℕ → Config)
    (hconfig : ∀ p < pmax + 1, Valid n d t c p (config p))
    {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom (d + 1) δ u)
    (hn : Fintype.card I = n) (ht : t ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (hte : t + e = n) (hdt : d < t)
    (hrange : ∀ p < pmax + 1, (config p).v = 0 → (config p).L ≠ 0 → 2 * n ≤ 3 * ((n - t) + d))
    (hJt : n * d < t ^ 2)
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
      L p ≤ beta p l ∧ headCap p + (prim p).s + alpha p l * (comp p).s + beta p l * l ≤ B ∧
      ∀ b < l + 1, 2 ≤ b → Row n d t c (prim p) (comp p) p (config p) (levels p) (jets p) l b
        (alpha p l) (beta p l)) :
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
  have hcapLocal : ∀ (W : ℕ) (f : (RatFunc F)[X][X][X]) (G : Finset F), Irreducible f →
      2 ≤ f.natDegree → f ∣ Q₁ → f ∣ Q₂ → TotalDegreeLe f (comp p).s → weight d f ≤ W →
      W ≤ (prim p).weight t d p - 1 →
      W = (prim p).weight t d p - 1 - (Q₁.natDegree - f.natDegree) * d →
      f.natDegree ≤ (prim p).b → G ⊆ G0 → L p < G.card →
      (∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0) →
      G.card ≤ alpha p Q₁.natDegree * Bivariate.totalDegree f + beta p Q₁.natDegree *
          f.natDegree := by
    intro W f G hIrr hb2 hdiv hcompDiv hTot hWt hWle hWeq hble hG hlarge hroot
    have hcompDeg : f.natDegree ≤ (comp p).b :=
      (natDegree_le_of_dvd hcompDiv hQ₂ne).trans hQ₂Deg
    have hresultant : f.natDegree * (prim p).s + Q₁.natDegree * (comp p).s < G.card := by
      have h1 := Nat.mul_le_mul_right (prim p).s hcompDeg
      have h2 := Nat.mul_le_mul_right (comp p).s hQ₁Deg
      omega
    have hq : ∀ z ∈ G, ((fam.q z).map φ).natDegree ≤ d := by
      intro z hz
      exact natDegree_map_le.trans (by
        have := fam.degree_lt z ((Finset.mem_sdiff.mp (hG hz)).1)
        omega)
    have herr : ∀ z ∈ G, (Finset.univ.filter fun x =>
        ((fam.q z).map φ).eval (domK x) ≠ φ (u 0 x) + φ z * φ (u 1 x)).card ≤ n - t := by
      intro z hz
      have hag := ht.trans (fam.threshold_le z ((Finset.mem_sdiff.mp (hG hz)).1))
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
    let Wq := (prim p).weight t d p - 1
    let Rq := (prim p).r * n - (prim p).drop * p * c
    let T := Wq + (n - t) * Q₁.natDegree - Rq
    let cfg := config p
    have hcfg : Valid n d t c p cfg := hconfig p hp
    let S := (Q₁.natDegree - f.natDegree) * (cfg.B - cfg.L * d)
    let k := min (W - f.natDegree * d) (S / cfg.splitDen)
    have hdeg := natDegree_le_of_dvd hdiv hQ₁ne
    have hbm : f.natDegree ≤ Bivariate.totalDegree f := by
      have hh := totalDegreeLe_self f f.natDegree (leadingCoeff_ne_zero.mpr hIrr.ne_zero)
      omega
    have hm := totalDegree_le_of_totalDegreeLe hTot
    have hrow := (htable p hp Q₁.natDegree (by omega)).2.2 f.natDegree (by omega) hb2
    dsimp only [Row] at hrow
    rw [← hWeq] at hrow
    change ((Q₁.natDegree - f.natDegree) * d + k ≤ Wq ∧ cfg.L * k ≤ S) ∧
      PriceRow n d t c p (levels p) (jets p Q₁.natDegree f.natDegree) f.natDegree (W - k)
        (T + (t - d) * f.natDegree) (comp p).s (alpha p Q₁.natDegree) (beta p Q₁.natDegree) ∧
      PriceRow n d t c p (levels p) (jets p Q₁.natDegree f.natDegree) f.natDegree W
        (T - (S - cfg.L * k) / cfg.K + (t - d) * f.natDegree) (comp p).s
        (alpha p Q₁.natDegree) (beta p Q₁.natDegree) at hrow
    have consume (V Δ : ℕ) (hV : weight d f ≤ V) (hVW : V ≤ W)
        (hc : (n - d) * f.natDegree + weight d f - Δ ≤
          ∑ x, receivedOrder f (domK x) (φ (u 0 x)) (φ (u 1 x)))
        (hr : PriceRow n d t c p (levels p) (jets p Q₁.natDegree f.natDegree)
          f.natDegree V Δ (comp p).s (alpha p Q₁.natDegree) (beta p Q₁.natDegree)) :
        G.card ≤ alpha p Q₁.natDegree * Bivariate.totalDegree f+
          beta p Q₁.natDegree * f.natDegree := by
      let jet := jets p Q₁.natDegree f.natDegree
      let ζ := savingSlope n d V f.natDegree Δ
      have hζ : ζ < f.natDegree := (min_le_left _ _).trans_lt (by omega)
      have hcharV : ∀ k : ℕ, 0 < k →
          k ≤ max ((2 * f.natDegree - 2) * V - f.natDegree * (f.natDegree - 1) * d) f.natDegree →
          (k : RatFunc F) ≠ 0 := by
        intro k hk hle
        exact hcharF k hk (hle.trans (max_le_max
          (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hVW) _) le_rfl))
      have hh := ReceivedLinePopulation.population_le (s := jet.s) (a := jet.a) (r := jet.r)
        (D := jet.gap) (chainPrice_cap (levels p)) φ fam ht (hn ▸ hJt)
        f hIrr hb2 (totalDegreeLe_self f) hV hcharV heads hinj hanc_deg Cfix
        (fun i => (hCcard i).le) hanc_ag hanc_en ζ Δ hζ
        (by simpa only [hn, domK, Function.Embedding.trans_apply,
          Function.Embedding.coeFn_mk] using hc)
        G (hG.trans Finset.sdiff_subset) hroot
      rcases hr with ⟨hr,hg,hlo,he1,he2⟩
      have hprice := all_degree_affine (chainPrice (levels p)) jet.s jet.a p jet.r c (t - c)
        jet.gap n d t V f.natDegree ζ Δ (comp p).s
        (alpha p Q₁.natDegree) (beta p Q₁.natDegree) hb2 hr hg hlo ⟨he1,he2⟩
        (Bivariate.totalDegree f) hbm hm
      apply le_trans _ hprice
      simpa only [hn] using hh
    have heq : (n - d) * f.natDegree = (n - t) * f.natDegree + (t - d) * f.natDegree := by
      have he : n - d = (n - t) + (t - d) := by omega
      rw [he,Nat.add_mul]
    by_cases hsmall : weight d f ≤ W - k
    · have hfc := ReceivedLineCofactorSelection.factor_order φ Q₁ f hQ₁ne hIrr
        (by omega) hdiv hTot hQ₁Tot G (fun z => (fam.q z).map φ) hroot hresultant
        domK (fun x => φ (u 0 x)) (fun x => φ (u 1 x)) d (n - t) Wq Rq
        hq herr hQ₁Wt hcontactQ
      apply consume (W - k) (T + (t - d) * f.natDegree) hsmall (Nat.sub_le _ _) _ hrow.2.1
      rw [heq]
      dsimp only [T,Wq,Rq] at *
      omega
    · have hcharge : (cfg.L : ℤ) * weight d f+
          cfg.K * ReceivedLineSharedLoss.loss d (n - t) f domK (fun x => φ (u 0 x))
            (fun x => φ (u 1 x)) +
          (Q₁.natDegree - f.natDegree : ℕ) * cfg.B ≤ (cfg.L : ℤ) * Wq + cfg.K * T := by
        by_cases hv : cfg.v = 0
        · rcases (ite_eq_left hv ▸ hcfg.2.2) with hcase | hcase
          · obtain ⟨hL,hK,hB⟩ := hcase
            have hh := ReceivedLineCofactorSelection.factor_order φ Q₁ f hQ₁ne hIrr
              (by omega) hdiv hTot hQ₁Tot G (fun z => (fam.q z).map φ) hroot hresultant
              domK (fun x => φ (u 0 x)) (fun x => φ (u 1 x)) d (n - t) Wq Rq
              hq herr hQ₁Wt hcontactQ
            have hr : (weight d f : ℤ) + (n - t : ℕ) * f.natDegree ≤
                (∑ x, (receivedOrder f (domK x) (φ (u 0 x)) (φ (u 1 x)) : ℤ)) + T := by
              exact_mod_cast (show weight d f + (n - t) * f.natDegree ≤
                (∑ x, receivedOrder f (domK x) (φ (u 0 x)) (φ (u 1 x))) + T by omega)
            simp only [hL, hK, hB, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul,
              mul_zero, zero_add, add_zero]
            unfold ReceivedLineSharedLoss.loss
            linarith only [hr]
          · obtain ⟨hL,hK,hB⟩ := hcase
            have hh := ReceivedLineCompatibilityBudget.factor_charge_cap φ Q₁ f hQ₁ne hIrr hb2 hdiv
              (hcharF f.natDegree (by omega) (le_max_right _ _)) (comp p).s (prim p).s
              hTot hQ₁Tot G (fun z => (fam.q z).map φ) hroot hresultant
              domK (fun x => φ (u 0 x)) (fun x => φ (u 1 x)) d (n - t) Wq Rq hq herr
              (by rw [hn]; exact hrange p hp hv (by rw [hL]; decide)) hQ₁Wt hcontactQ
            rw [hn] at hh
            have he : (n : ℤ) - (n - t : ℕ) - d = (t - d : ℕ) := by omega
            simpa only [hL,hK,hB,Nat.cast_one,one_mul,Nat.cast_ofNat,he,T] using hh
        · obtain ⟨huv,hK,hLK,hB⟩ := (ite_eq_right hv ▸ hcfg.2.2)
          have hu : (cfg.u : ℤ) ≤ cfg.v := by exact_mod_cast huv
          have hk : (cfg.K : ℤ) = ((cfg.v : ℤ) - cfg.u) * (cfg.u + cfg.v + 1) := by
            rw [hK,Nat.cast_mul,Nat.cast_sub huv]; push_cast; ring
          have hl : (cfg.L : ℤ) = 2 * ((cfg.v : ℤ) - cfg.u) * (p - 1 : ℕ) - cfg.K := by
            have he : (cfg.L : ℤ) + cfg.K = 2 * ((cfg.v : ℤ) - cfg.u) * (p - 1 : ℕ) := by
              exact_mod_cast hLK
            linarith
          have hb : (cfg.B : ℤ) = cfg.K * (n - t : ℕ)-
              ((p - 1 : ℕ) * (p - 1 - 1 : ℕ) * d - 2 * (cfg.v : ℤ) * (p - 1 : ℕ) * c+
                cfg.v * (cfg.v + 1) * Fintype.card I) := by
            have he : (cfg.B : ℤ) + (p - 1 : ℕ) * (p - 1 - 1 : ℕ) * d+
                cfg.v * (cfg.v + 1) * n =
                  cfg.K * (n - t : ℕ) + 2 * (cfg.v : ℤ) * (p - 1 : ℕ) * c := by
              exact_mod_cast hB
            rw [hn]
            linarith
          have hh := ReceivedLineOccupancyReserve.factor_reserve φ Q₁ f hQ₁ne hdiv dom
            (u 0) (u 1) heads hinj Cfix d (n - t) c hanc_deg hCcard
            (fun i j hij => (Finset.card_le_card
              (Finset.inter_subset_inter (hCsub i) (hCsub j))).trans (hCd i j hij))
            hanc_ag cfg.u cfg.v cfg.L cfg.K cfg.B (Int.natCast_nonneg _) hu hk hl hb
            (Int.natCast_nonneg _)
          have hloss : ReceivedLineSharedLoss.loss d (n - t) Q₁ domK
              (fun x => φ (u 0 x)) (fun x => φ (u 1 x)) ≤ (T : ℤ) := by
            unfold ReceivedLineSharedLoss.loss
            have hw : (weight d Q₁ : ℤ) ≤ Wq := by exact_mod_cast hQ₁Wt
            have hr : (Rq : ℤ) ≤ ∑ x, (receivedOrder Q₁ (domK x) (φ (u 0 x)) (φ (u 1 x)) : ℤ) := by
              exact_mod_cast hcontactQ
            have ht : (Wq : ℤ) + (n - t : ℕ) * Q₁.natDegree - Rq ≤ T := by dsimp [T]; omega
            linarith
          have hw : (weight d Q₁ : ℤ) ≤ Wq := by exact_mod_cast hQ₁Wt
          have hw' := mul_le_mul_of_nonneg_left hw (Int.natCast_nonneg cfg.L)
          have ht' := mul_le_mul_of_nonneg_left hloss (Int.natCast_nonneg cfg.K)
          change (cfg.L : ℤ) * weight d f + cfg.K * ReceivedLineSharedLoss.loss d (n - t) f domK
            (fun x => φ (u 0 x)) (fun x => φ (u 1 x)) + (Q₁.natDegree - f.natDegree : ℕ) * cfg.B ≤
            (cfg.L : ℤ) * weight d Q₁ + cfg.K * ReceivedLineSharedLoss.loss d (n - t) Q₁ domK
              (fun x => φ (u 0 x)) (fun x => φ (u 1 x)) at hh
          linarith only [hh,hw',ht']
      have hδ := ReceivedLineOccupancyReserve.split_price Wq Q₁.natDegree f.natDegree d
        (weight d f) k T cfg.L cfg.K cfg.B
        (ReceivedLineSharedLoss.loss d (n - t) f domK (fun x => φ (u 0 x)) (fun x => φ (u 1 x)))
        hcfg.1 hcfg.2.1 hrow.1.1 (by rw [← hWeq]; omega) hrow.1.2 hcharge
      apply consume W (T - (S - cfg.L * k) / cfg.K + (t - d) * f.natDegree) hWt le_rfl _ hrow.2.2
      rw [heq]
      unfold ReceivedLineSharedLoss.loss at hδ
      have hc : weight d f + (n - t) * f.natDegree ≤
          (∑ x, receivedOrder f (domK x) (φ (u 0 x)) (φ (u 1 x))) +
            (T - (S - cfg.L * k) / cfg.K) := by
        have hh : ((weight d f + (n - t) * f.natDegree : ℕ) : ℤ) ≤
            ((∑ x, receivedOrder f (domK x) (φ (u 0 x)) (φ (u 1 x)) : ℕ) : ℤ)+
              (T - (S - cfg.L * k) / cfg.K : ℕ) := by
          push_cast
          linarith only [hδ]
        exact_mod_cast hh
      omega
  have htableQ := htable p hp Q₁.natDegree (by omega)
  have hTot := residual_shared_degree φ fam G0 Finset.sdiff_subset hn ht hdt hs2 hs2L Q₁ Q₂
    hQ₁ne hQ₂ne hQ₁Deg hQ₁Tot hQ₁Wt hQ₂Tot (hrootGen Q₁ hQ₁root) hComp hgap hNoHead'
    (alpha p Q₁.natDegree) (beta p Q₁.natDegree) htableQ.1 hcapLocal
  have hAlloc := htableQ.2.1
  -- Step 6: combine.
  have hsplit : fam.G.card ≤ (R.biUnion (pointsOn fam)).card + G0.card := by
    have h1 : G0.card + (fam.G ∩ R.biUnion (pointsOn fam)).card = fam.G.card :=
      Finset.card_sdiff_add_card_inter fam.G (R.biUnion (pointsOn fam))
    have h2 : (fam.G ∩ R.biUnion (pointsOn fam)).card ≤ (R.biUnion (pointsOn fam)).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  omega

end Pipeline
#print axioms badCount_le
end ArkLib.ProximityGap.Frontier.ReceivedLineOccupancyPopulation
