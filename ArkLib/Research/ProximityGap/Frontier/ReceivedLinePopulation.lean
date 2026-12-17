/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineSectionCap
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineResidualAccounting
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineInterpolation
import ArkLib.Research.ProximityGap.Frontier.IntegerQuadraticPopulation
import ArkLib.Research.ProximityGap.Frontier.SecondPrimeAnchoredPipeline

/-! # Full bad-scalar families with fixed Hasse heads

The population lift and conditioned assembly adapt the existing ordinary
anchored pipeline. Full triangular Hasse jets now enter the nonlinear price.
All heads, cores, interpolation surfaces, tangent data and factor assignments
are constructed. Remaining hypotheses are the displayed integer inequalities
and characteristic guard, not geometric counting assumptions.
-/
set_option autoImplicit false
namespace ArkLib.ProximityGap.Frontier.ReceivedLinePopulation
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

section Population
variable {I F K : Type} [Fintype I]
variable [Field F] [Finite F] [DecidableEq F] [Field K] [Infinite K]

/-- The all-degree fixed-Hasse cap for actual bad-scalar witnesses, through any
injective extension of the alphabet. The fixed heads are over the original field. -/
theorem population_le {dom : I ↪ F} {d : ℕ} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    {low : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hlow : NonlinearComponentCap low)
    (φ : F →+* K) (fam : BadScalarRichPointFamily dom (d + 1) δ u)
    {s a h r Cfix ell D t W m : ℕ}
    (ht : t ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (hJ : Fintype.card I * d < t ^ 2)
    (f : K[X][X][X]) (hIrr : Irreducible f) (hb : 2 ≤ f.natDegree)
    (hTot : TotalDegreeLe f m) (hWt : weight d f ≤ W)
    (hchar : ∀ k : ℕ, 0 < k →
      k ≤ max ((2 * f.natDegree - 2) * W - f.natDegree * (f.natDegree - 1) * d)
        f.natDegree → (k : K) ≠ 0)
    (anc : Fin h → F[X] × F[X]) (hanc : Function.Injective anc)
    (hanc_deg : ∀ i, (anc i).1.natDegree ≤ d ∧ (anc i).2.natDegree ≤ d)
    (Sanc : Fin h → Finset I) (hsize : ∀ i, (Sanc i).card ≤ Cfix)
    (hanc_ag : ∀ i, ∀ x ∈ Sanc i,
      (anc i).1.eval (dom x) = u 0 x ∧ (anc i).2.eval (dom x) = u 1 x)
    (hanc_en : ∀ i, t ≤ (Sanc i).card + ell)
    (ζ Δ : ℕ) (hζ : ζ < f.natDegree)
    (hcontact : (Fintype.card I - d) * f.natDegree + weight d f - Δ ≤
      ∑ x, receivedOrder f (φ (dom x)) (φ (u 0 x)) (φ (u 1 x)))
    (G : Finset F) (hG : G ⊆ fam.G)
    (hroot : ∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0) :
    G.card ≤ allDegreePrice low s a h r Cfix ell D (Fintype.card I) d t W m f.natDegree ζ Δ := by
  classical
  let _ := Fintype.ofFinite F
  let φEmb : F ↪ K := ⟨φ, φ.injective⟩
  let domK : I ↪ K := dom.trans φEmb
  let u₀K : I → K := fun x => φ (u 0 x)
  let u₁K : I → K := fun x => φ (u 1 x)
  let S : Finset K := G.map φEmb
  let qK : K → K[X] := Function.extend φ (fun z => (fam.q z).map φ) (fun _ => 0)
  have hqK (z : F) : qK (φ z) = (fam.q z).map φ := φ.injective.extend_apply _ _ z
  have hcard : S.card = G.card := Finset.card_map φEmb
  rw [← hcard]
  let ancK : Fin h → K[X] × K[X] := fun i => ((anc i).1.map φ, (anc i).2.map φ)
  have hancK : Function.Injective ancK := by
    intro i j hij
    apply hanc
    simp only [ancK, Prod.mk.injEq] at hij
    exact Prod.ext (Polynomial.map_injective φ φ.injective hij.1)
      (Polynomial.map_injective φ φ.injective hij.2)
  refine all_sections_le hlow domK u₀K u₁K
    (fun i => (ancK i).1) (fun i => (ancK i).2) hancK Sanc hsize
    (fun i => ⟨natDegree_map_le.trans (hanc_deg i).1,
      natDegree_map_le.trans (hanc_deg i).2⟩) ?ag hanc_en
    f hIrr hb (coeff_totalDegree_of_totalDegreeLe hTot) (coeff_weight_of_weight_le hWt)
    hJ hchar ζ Δ hζ hcontact S qK ?hq ?hF0 ?hAgree
  case hq =>
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    change (qK (φ z)).natDegree ≤ d
    rw [hqK z]
    have hdeg := fam.degree_lt z (hG hz)
    exact natDegree_map_le.trans (by omega)
  case hF0 =>
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    change f.eval₂ (evalRingHom (C (φ z))) (qK (φ z)) = 0
    rw [hqK z]
    exact hroot z hz
  case hAgree =>
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    change t ≤ (Finset.univ.filter fun x =>
      (qK (φ z)).eval (φ (dom x)) = φ (u 0 x) + φ z * φ (u 1 x)).card
    rw [hqK z]
    have hsub : fullAgreement dom (u 0) (u 1) z (fam.q z) ⊆
        Finset.univ.filter fun x => ((fam.q z).map φ).eval (φ (dom x)) =
          φ (u 0 x) + φ z * φ (u 1 x) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      rw [eval_map_apply]
      have hag := (Finset.mem_filter.mp hx).2
      simpa only [map_add, map_mul] using congrArg φ hag
    exact (ht.trans (fam.threshold_le z (hG hz))).trans (Finset.card_le_card hsub)
  case ag =>
    intro i x hx
    obtain ⟨hA, hB⟩ := hanc_ag i x hx
    refine ⟨?_, ?_⟩
    · change ((anc i).1.map φ).eval (φ (dom x)) = φ (u 0 x)
      rw [eval_map_apply, hA]
    · change ((anc i).2.map φ).eval (φ (dom x)) = φ (u 1 x)
      rw [eval_map_apply, hB]

end Population

/-- Parent contact defect at its actual value degree. -/
def parentLoss (n d t c : ℕ) (prim : Shape) (p l : ℕ) : ℕ :=
  (n - d) * l + (prim.weight t d p - 1) - (prim.r * n - prim.drop * p * c)

/-- An admissible integer supporting slope for the discriminant saving. -/
def savingSlope (n d W b Δ : ℕ) : ℕ := min (b - 1) (((n - d) * b + W - Δ) / n)

/-- Local price; the jet level can depend on the actual parent and factor degrees. -/
def factorPrice (n d t c : ℕ) (prim comp : Shape) (p : ℕ)
    (levels : List (ℕ × ℕ)) (jets : ℕ → ℕ → Level) (l W b : ℕ) : ℕ :=
  let jet := jets l b
  let Δ := parentLoss n d t c prim p l
  allDegreePrice (chainPrice levels) jet.s jet.a p jet.r c (t - c) jet.gap n d t W comp.s b
    (savingSlope n d W b Δ) Δ

/-- The full label charge, including linear factors and failed guards. -/
def jetCost (n d t c L : ℕ) (prim comp : Shape) (p : ℕ)
    (levels : List (ℕ × ℕ)) (jets : ℕ → ℕ → Level) (l b : ℕ) : ℕ :=
  if b ≤ 1 then L else max L
    (factorPrice n d t c prim comp p levels jets l (prim.weight t d p - 1 - (l - b) * d) b)

lemma factor_contact_indexed {K I : Type} [Field K] [Fintype I]
    (dom : I ↪ K) (u v : I → K) (F Q : K[X][X][X]) (hQ : Q ≠ 0) (hdiv : F ∣ Q)
    (d W R : ℕ) (hd : d ≤ Fintype.card I) (hw : weight d Q ≤ W)
    (hr : R ≤ ∑ x, receivedOrder Q (dom x) (u x) (v x)) :
    (Fintype.card I - d) * F.natDegree + weight d F-
      ((Fintype.card I - d) * Q.natDegree + W - R) ≤
      ∑ x, receivedOrder F (dom x) (u x) (v x) := by
  have hsep : ∀ i j : I, i ≠ j → IsUnit (C (dom i) - C (dom j) : K[X]) := by
    intro i j hij
    rw [← map_sub]
    exact ((sub_ne_zero.mpr (fun he => hij (dom.injective he))).isUnit).map C
  have hh := factor_mass_generic (A := K[X]) (ι := I)
    (F.map Bivariate.swap.toRingHom) (Q.map Bivariate.swap.toRingHom)
    ((Polynomial.map_ne_zero_iff Bivariate.swap.injective).mpr hQ)
    (Polynomial.map_dvd Bivariate.swap.toRingHom hdiv)
    (fun i => C (dom i)) (fun i => C (u i) + Polynomial.X * C (v i)) hsep
    d Q.natDegree W R hd natDegree_map_le hw hr
  rwa [natDegree_map_eq_of_injective (f := Bivariate.swap.toRingEquiv.toRingHom)
    Bivariate.swap.toRingEquiv.injective] at hh

section Pipeline
variable {I F : Type} [Fintype I] [Nonempty I]
variable [Field F] [Finite F] [DecidableEq F]

/-- Full unrestricted bad-scalar bound. Only arithmetic tables and the field
characteristic are assumptions: all polynomial and geometric data are built. -/
theorem badCount_le (n d t e H c J pmax B : ℕ) (prim comp : ℕ → Shape)
    (Eprim Ecomp : ℕ → Envelope) (L : ℕ → ℕ)
    (levels : ℕ → List (ℕ × ℕ)) (jets : ℕ → ℕ → ℕ → Level) (headCap : ℕ → ℕ)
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
    (htable : ∀ p < pmax + 1, ∀ l < (prim p).b + 1, ∀ b < l + 1,
      headCap p + (prim p).s ≤ B ∧
      (0 < b → l * jetCost n d t c (L p) (prim p) (comp p) p (levels p) (jets p) l b ≤
        b * (B - (headCap p + (prim p).s)))) :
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
      2 ≤ f.natDegree → f ∣ Q₁ → TotalDegreeLe f (comp p).s → weight d f ≤ W →
      W ≤ (prim p).weight t d p - 1 → f.natDegree ≤ (prim p).b → G ⊆ G0 →
      (∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0) →
      G.card ≤ factorPrice n d t c (prim p) (comp p) p (levels p) (jets p)
        Q₁.natDegree W f.natDegree := by
    intro W f G hIrr hb2 hdiv hTot hWt hWle hble hG hroot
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
    let Δ := parentLoss n d t c (prim p) p Q₁.natDegree
    let ζ := savingSlope n d W f.natDegree Δ
    have hζ : ζ < f.natDegree := (min_le_left _ _).trans_lt (by omega)
    have hfc := factor_contact_indexed domK (fun x => φ (u 0 x)) (fun x => φ (u 1 x))
      f Q₁ hQ₁ne hdiv d ((prim p).weight t d p - 1) ((prim p).r * n - (prim p).drop * p * c)
      (by rw [hn]; omega) hQ₁Wt hcontactQ
    rw [hn] at hfc
    have hh := population_le (s := jet.s) (a := jet.a) (r := jet.r)
      (D := jet.gap) (chainPrice_cap (levels p)) φ fam ht (hn ▸ hJt)
      f hIrr hb2 hTot hWt hcharF heads hinj hanc_deg Cfix (fun i => (hCcard i).le)
      hanc_ag hanc_en ζ Δ hζ (by simpa only [hn, Δ, parentLoss, domK,
        Function.Embedding.trans_apply, Function.Embedding.coeFn_mk] using hfc)
      G (hG.trans Finset.sdiff_subset) hroot
    simpa only [factorPrice, hn, jet, ζ, Δ] using hh
  -- Every residual factor, including low degrees and failed jet guards, is counted.
  obtain ⟨l, S, labels, hlEq, hl, hSpos, hSdeg, hTot, hEach⟩ :=
    residual_accounting_actual_degree φ fam G0 Finset.sdiff_subset hn ht hdt hs2 hs2L Q₁ Q₂ hQ₁ne
      hQ₂ne hQ₁Deg hQ₁Tot hQ₁Wt hQ₂Tot (hrootGen Q₁ hQ₁root) hComp hgap hNoHead' hcapLocal
  -- Step 5: the finite allocation.
  have hbase := (htable p hp 0 (by omega) 0 (by omega)).1
  have hAlloc : headCap p + (prim p).s + ∑ f ∈ S, labels f ≤ B := by
    by_cases hz : l = 0
    · have hemp : S = ∅ := by
        by_contra hne
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have h1 := Finset.single_le_sum (f := natDegree) (fun _ _ => Nat.zero_le _) ha
        have hh : ∑ f ∈ S, f.natDegree ≤ 0 := hz ▸ hSdeg
        have h1 := h1.trans hh
        exact (hSpos a ha).not_ge h1
      simpa [hemp] using hbase
    · apply sum_prices_le S natDegree labels (Nat.pos_of_ne_zero hz) hbase hSdeg
      intro f hf
      have h1 := Finset.single_le_sum (f := natDegree) (fun _ _ => Nat.zero_le _) hf
      have h1 := h1.trans hSdeg
      have hrow := (htable p hp l (by omega) f.natDegree (by omega)).2 (hSpos f hf)
      have hcf : labels f ≤
          jetCost n d t c (L p) (prim p) (comp p) p (levels p) (jets p) l f.natDegree :=
        by simpa only [jetCost, hlEq] using hEach f hf
      exact (Nat.mul_le_mul_left _ hcf).trans hrow
  -- Step 6: combine.
  have hsplit : fam.G.card ≤ (R.biUnion (pointsOn fam)).card + G0.card := by
    have h1 : G0.card + (fam.G ∩ R.biUnion (pointsOn fam)).card = fam.G.card :=
      Finset.card_sdiff_add_card_inter fam.G (R.biUnion (pointsOn fam))
    have h2 : (fam.G ∩ R.biUnion (pointsOn fam)).card ≤ (R.biUnion (pointsOn fam)).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  omega

end Pipeline
#print axioms factor_contact_indexed
#print axioms population_le
#print axioms badCount_le
end ArkLib.ProximityGap.Frontier.ReceivedLinePopulation
