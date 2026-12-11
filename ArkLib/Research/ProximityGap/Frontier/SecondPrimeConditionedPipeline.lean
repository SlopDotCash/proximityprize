/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SecondPrimeLevelPrice
import ArkLib.Research.ProximityGap.Frontier.SecondPrimeResidualAccounting
import ArkLib.Research.ProximityGap.Frontier.TangentHeadWindows

/-! # Head removal and conditioned two-surface accounting: the generic bad-count bound

`pipeline_badCount_le` bounds the bad-scalar family of any received pair by a budget `B`, from
finitely many numerical hypotheses, all checkable by `decide`:

1. every polynomial affine head carrying more than `H` labels is removed; the removed heads have
   joint cores of size at least `c ≤ t - e / H`, there are fewer than `J` of them (the
   Cauchy–Schwarz union of `J` such cores would exceed the domain), and their labels are bounded
   by `headMass` (`SecondPrimeResidualAccounting.head_mass_le`), which the table caps by
   `headCap (min j pmax)`;
2. for `p = min(j, pmax)` removed heads, the conditioned primary `prim p` and companion `comp p`
   (order `r`, value degree `b`, scalar/value degree `s`, drop `u`, site orders `r - u own(x)`,
   strict weight `r t - p u d`) exist by `Shape.ok`, and both vanish on every remaining label;
3. the remaining labels are counted by `SecondPrimeResidualAccounting.residual_accounting` with
   the stacked polar price `SecondPrimeLevelPrice.chainPrice (levels p)`, and a finite table
   bounds every value-degree partition.

The theorem makes no assumption on the evaluation domain beyond injectivity and length `n`, and
on the field beyond the characteristic bound `hchar`.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.SecondPrimeConditionedPipeline

open Finset Polynomial Code
open _root_.ProximityGap _root_.ProximityGap.MCAThresholdLedger
open ArkLib.ProximityGap.Frontier.TwoSurfaceFactorAccounting
open ArkLib.ProximityGap.Frontier.GeneralLinearFactorExtraction
open ArkLib.ProximityGap.Frontier.WeightedSylvesterDegree
open ArkLib.ProximityGap.Frontier.SecondPrimeEighthAssembly
open ArkLib.ProximityGap.Frontier.HalfPredecessorBadEventRichPointBridge
open ArkLib.ProximityGap.Frontier.HalfPredecessorLineCoreGeometry
open ArkLib.ProximityGap.Frontier.HalfPredecessorSecantLines
open ArkLib.ProximityGap.Frontier.SecondPrimeLevelPrice
open ArkLib.ProximityGap.Frontier.SecondPrimeResidualAccounting
open scoped NNReal ENNReal

/-- A mixed Hasse surface shape: order `r`, value degree `b`, scalar/value degree `s`, and the
order drop on each owning chosen core. -/
structure Shape where
  r : ℕ
  b : ℕ
  s : ℕ
  drop : ℕ

/-- Strict coordinate weight of a shape conditioned on `p` cores. -/
def Shape.weight (k : Shape) (t d p : ℕ) : ℕ := k.r * t - p * k.drop * d

/-- The numerical existence conditions of a conditioned surface (per-site row inequality and
global count with `p` cores of exactly `c` sites). -/
def Shape.ok (k : Shape) (n d t c p : ℕ) : Prop :=
  0 < k.weight t d p ∧ k.drop * p ≤ k.r ∧ k.r ≤ k.s + 1 ∧
    (∀ m < p + 1, 2 * rows k.s (k.r - k.drop * m) +
        2 * m * (rows k.s k.r - rows k.s (k.r - k.drop)) + m * (k.drop ^ 2 * (k.s + 1)) ≤
      2 * rows k.s k.r + m ^ 2 * (k.drop ^ 2 * (k.s + 1))) ∧
    2 * n * rows k.s k.r + p * (p - 1) * d * (k.drop ^ 2 * (k.s + 1)) <
      2 * cols k.s k.b d (k.weight t d p) +
        2 * (p * c) * (rows k.s k.r - rows k.s (k.r - k.drop))

instance (k : Shape) (n d t c p : ℕ) : Decidable (k.ok n d t c p) := by
  unfold Shape.ok; infer_instance

/-- Residual label price of a primary factor of value degree `b` inside a residual primary of
total value degree `l`. -/
def cost (n d t L : ℕ) (prim comp : Shape) (p : ℕ) (levels : List (ℕ × ℕ)) (l b : ℕ) : ℕ :=
  if b ≤ 1 then L
  else max L (chainPrice levels n d t (prim.weight t d p - 1 - (l - b) * d) comp.s b)

section Pipeline

variable {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
variable [Field F] [Fintype F] [DecidableEq F]

/-- **Generic conditioned two-surface bound.** -/
theorem pipeline_badCount_le (n d t e H c J pmax B : ℕ) (prim comp : ℕ → Shape) (L : ℕ → ℕ)
    (levels : ℕ → List (ℕ × ℕ)) (headCap : ℕ → ℕ)
    {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom (d + 1) δ u)
    (hn : Fintype.card I = n) (ht : t ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (hte : t + e = n) (hdt : d < t) (hJt : n * d < t ^ 2)
    (hH : 0 < H) (hc : c ≤ t - e / H) (hover : n + 2 * d < 3 * c)
    (hJ : n < (J * c ^ 2 + (c + (J - 1) * d) - 1) / (c + (J - 1) * d))
    (hheads : ∀ j < J, headMass n e d c j ≤ headCap (min j pmax))
    (hshape : ∀ p < pmax + 1, (prim p).ok n d t c p ∧ (comp p).ok n d t c p)
    (hcut : ∀ p < pmax + 1, H ≤ L p ∧
      (prim p).b * (comp p).s + (comp p).b * (prim p).s ≤ L p ∧
      1 ≤ (comp p).s ∧ (comp p).s < L p + 1 ∧
      ((comp p).s * (L p + 1 - (comp p).s) + 3 * (L p + 1) * ((comp p).s - 1)) * n <
        (L p + 1) * (L p + 1 - (comp p).s) * (t - d))
    (hchar : ∀ p < pmax + 1,
      max ((2 * (prim p).b - 2) * ((prim p).weight t d p - 1)) (prim p).b < ringChar F)
    (htable : ∀ p < pmax + 1, ∀ l < (prim p).b + 1, ∀ b < l + 1,
      headCap p + (prim p).s ≤ B ∧
      (0 < b → l * cost n d t (L p) (prim p) (comp p) p (levels p) l b ≤
        b * (B - (headCap p + (prim p).s)))) :
    fam.G.card ≤ B := by
  classical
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
  have hRmass := head_mass_le fam hn ht hte R hRsub hRcore hover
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
  obtain ⟨⟨hw1, hd1, hr1, hl1, hc1⟩, ⟨hw2, hd2, hr2, hl2, hc2⟩⟩ := hshape p hp
  obtain ⟨Q₁, hQ₁ne, hQ₁supp, hQ₁root⟩ := conditioned_surface (t := t) domK
    (fun x => φ (u 0 x)) (fun x => φ (u 1 x)) own hown hsum hsq hw1 hd1 hr1 le_rfl
    (fun m hm => hl1 m (by omega)) (by rw [hn]; exact hc1)
  obtain ⟨Q₂, hQ₂ne, hQ₂supp, hQ₂root⟩ := conditioned_surface (t := t) domK
    (fun x => φ (u 0 x)) (fun x => φ (u 1 x)) own hown hsum hsq hw2 hd2 hr2 le_rfl
    (fun m hm => hl2 m (by omega)) (by rw [hn]; exact hc2)
  obtain ⟨hQ₁Deg, hQ₁Tot, hQ₁Wt⟩ := surface_bounds_of_support hQ₁supp
  obtain ⟨hQ₂Deg, hQ₂Tot, _⟩ := surface_bounds_of_support hQ₂supp
  obtain ⟨hLH, hLres, hs2, hs2L, hgap⟩ := hcut p hp
  have hComp := companion_dvd_on φ fam G0 Q₁ Q₂ hQ₁ne hQ₁Deg hQ₁Tot hQ₂Deg hQ₂Tot
    (hrootGen Q₂ hQ₂root) hLres
  have hNoHead' : ∀ h ∈ lineParameters fam, ∀ G ⊆ G0, G ⊆ pointsOn fam h → G.card ≤ L p :=
    fun h hh G hG hGh => (hNoHead h hh G hG hGh).trans hLH
  -- Step 4: residual factor accounting.
  obtain ⟨l, S, labels, hl, hSpos, hSdeg, hTot, hEach⟩ :=
    residual_accounting φ fam G0 Finset.sdiff_subset hn ht hdt hJt hs2 hs2L Q₁ Q₂ hQ₁ne hQ₂ne
      hQ₁Deg hQ₁Tot hQ₁Wt hQ₂Tot (hrootGen Q₁ hQ₁root) hComp hgap hNoHead'
      (chainPrice_cap (levels p)) (char_ok_of_ringChar_gt (hchar p hp))
  -- Step 5: the finite allocation.
  have hbase := (htable p hp 0 (by omega) 0 (by omega)).1
  have hAlloc : headCap p + (prim p).s + ∑ f ∈ S, labels f ≤ B := by
    by_cases hz : l = 0
    · have hemp : S = ∅ := by
        by_contra hne
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have h1 := Finset.single_le_sum (f := natDegree) (fun _ _ => Nat.zero_le _) ha
        rw [hSdeg, hz] at h1
        exact (hSpos a ha).not_ge h1
      simpa [hemp] using hbase
    · apply TangentHeadWindows.sum_prices S natDegree labels (Nat.pos_of_ne_zero hz) hbase hSdeg
      intro f hf
      have h1 := Finset.single_le_sum (f := natDegree) (fun _ _ => Nat.zero_le _) hf
      rw [hSdeg] at h1
      have hrow := (htable p hp l (by omega) f.natDegree (by omega)).2 (hSpos f hf)
      have hcf : labels f ≤ cost n d t (L p) (prim p) (comp p) p (levels p) l f.natDegree :=
        hEach f hf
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

#print axioms pipeline_badCount_le

end ArkLib.ProximityGap.Frontier.SecondPrimeConditionedPipeline
