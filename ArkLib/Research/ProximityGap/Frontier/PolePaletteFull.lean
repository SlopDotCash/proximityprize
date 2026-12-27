/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PolePalette
import ArkLib.Research.ProximityGap.Frontier.PoleLambda
import ArkLib.Research.ProximityGap.Frontier.SponsorListLift
import ArkLib.Research.ProximityGap.Frontier.PolePaletteTree
import ArkLib.Research.ProximityGap.Frontier.PolePaletteCertData
import ArkLib.Research.ProximityGap.Frontier.PolePaletteCertProof

/-!
# Unconditional half-rate list ceilings from the exact pole-palette DP (`rmax = 4`)

Strictly improves `OrientedListStronger.lean` and `TriangularListBracket.lean`
at all three sponsor field cutoffs (`n = 2^30`, `k = 2^29`, any positive width,
any smooth evaluation domain):
- `Fintype.card F < 2^256`:        `e.val ≤ 524,287,972` (was `524,287,996`, `−24`)
- `Fintype.card F < 2^255`:        `e.val ≤ 524,287,888` (was `524,287,975`, `−87`)
- `Fintype.card F ≤ P_BLS`:        `e.val ≤ 524,287,870` (was `524,287,964`, `−94`)

Pure kernel verification (`decide +kernel`); zero `sorry`, zero `native_decide`.
-/

namespace ProximityGap.PolePaletteFull

open Code CoreDefinitions Finset Polynomial ProximityPrize
open PolePaletteTree PolePaletteCert
open scoped BigOperators NNReal ENNReal

variable {F : Type} [Field F]

/-- The 256 possible `(L(0), L(1))` classes determined by even `r ∈ [0, 256)` and `sqRoots`. -/
noncomputable def classes [DecidableEq F] (ζ : F) : Finset (F × F) :=
  ((range 256).filter fun r => r % 2 = 0).biUnion fun r =>
    (sqRoots (ζ ^ r * leafU ζ 6 64 7)).image fun v => (ζ ^ r, v)

theorem card_classes_le [DecidableEq F] (ζ : F) : (classes ζ).card ≤ 256 := by
  have hev : ((range 256).filter fun r => r % 2 = 0).card = 128 := by decide +kernel
  calc (classes ζ).card
      ≤ ∑ r ∈ (range 256).filter (fun r => r % 2 = 0),
          ((sqRoots (ζ ^ r * leafU ζ 6 64 7)).image fun v => (ζ ^ r, v)).card := card_biUnion_le
    _ ≤ ∑ r ∈ (range 256).filter (fun r => r % 2 = 0), 2 :=
        sum_le_sum fun r _ => card_image_le.trans (card_sqRoots_le _)
    _ = 256 := by rw [sum_const, hev]; norm_num

/-- Palette of at most `2 * |ds|` values of `L(-1)` for a fixed `L(1) = v` and vector set `ds`. -/
noncomputable def negPalette [DecidableEq F] (ζ v : F) (ds : Finset (DVec 6)) : Finset F :=
  ds.biUnion fun d => sqRoots (v ^ 2 * ratioD ζ 64 d)

theorem card_negPalette_le [DecidableEq F] (ζ v : F) (ds : Finset (DVec 6)) :
    (negPalette ζ v ds).card ≤ 2 * ds.card := by
  calc (negPalette ζ v ds).card
      ≤ ∑ d ∈ ds, (sqRoots (v ^ 2 * ratioD ζ 64 d)).card := card_biUnion_le
    _ ≤ ∑ _d ∈ ds, 2 := sum_le_sum fun d _ => card_sqRoots_le _
    _ = 2 * ds.card := by rw [sum_const]; ring

/-- Generic cyclic lower bound from any finite set `ds` of difference vectors and their
admissible full selections `goodSels` (`pathSum = 7`, `size = 130`, `selD fs.2 ∈ ds`). -/
theorem cyclic_of_dvecs [DecidableEq F] {m B width K : ℕ} (hm : 0 < m) (hw : 0 < width)
    (g : Fˣ) (hg : orderOf g = (2 * m) * 256)
    (ds : Finset (DVec 6))
    (goodSels : Finset FullSel)
    (hmem_d : ∀ fs ∈ goodSels, selD fs.2 ∈ ds)
    (hvalid : ∀ fs ∈ goodSels,
      (∃ u, hasPSum fs.2 u ∧ u + fs.1.card = 7) ∧ fs.1.card + selSize fs.2 = 130)
    (hB : 256 * B < goodSels.card)
    (hK : 2 * ds.card = K) :
    (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code (ReservedFiberList.cyclicDomain g hg) (128 * (2 * m)) :
        Set (Fin 256 × Fin (2 * m) → F)))
      (((125 * (2 * m) + 1 - (2 * m) / K : ℕ) : ℝ) / ((2 * m) * 256 : ℕ)) := by
  classical
  obtain ⟨hω, -⟩ := AnchoredHalfRateSponsorList.half_turn (F := F) g hm hg
  set ω : F := (g : F) ^ m with hωdef
  set ζ : F := ω ^ 2 with hζdef
  have hζ128 : ζ ^ 128 = -1 := by
    rw [hζdef, ← pow_mul, show 2 * 128 = 256 by rfl, hω]
  have hζ256 : ζ ^ 256 = 1 := by
    rw [show (256 : ℕ) = 128 + 128 by rfl, pow_add, hζ128]; ring
  have hζ_eq : ζ = (g : F) ^ (2 * m) := by
    rw [hζdef, hωdef, ← pow_mul, mul_comm]
  have hord : ∀ k, 0 < k → k < 256 → ζ ^ k ≠ 1 := by
    intro k hk0 hk256 heq
    rw [hζ_eq, ← pow_mul] at heq
    have hdvd : orderOf g ∣ (2 * m) * k := by
      rw [← orderOf_units]
      exact orderOf_dvd_of_pow_eq_one (by exact_mod_cast heq)
    rw [hg] at hdvd
    have := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2 * m) hdvd
    have := Nat.le_of_dvd hk0 this
    omega
  have hs : 0 < 2 * m := by omega
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, hs⟩⟩
  let a := ReservedFiberList.cyclicLabels hs g hg
  have label (i : Fin 256) : a i = ζ ^ i.val := by
    change (g : F) ^ ((2 * m) * i.val) = ζ ^ i.val
    rw [hζ_eq, ← pow_mul]
  have hap : a 0 = 1 := by rw [label]; simp
  have haq : a 128 = -1 := by rw [label]; exact hζ128
  let evalPair (fs : FullSel) : F × F :=
    ((PolePalette.loc a (fullSites fs)).eval 0, (PolePalette.loc a (fullSites fs)).eval 1)
  have hloc (fs : FullSel) (x : F) :
      (PolePalette.loc a (fullSites fs)).eval x = ∏ j ∈ fullSites fs, (x - ζ ^ j.val) := by
    simp only [PolePalette.loc, eval_prod, eval_sub, eval_X, eval_C, label]
  have hmaps : ∀ fs ∈ goodSels, evalPair fs ∈ classes ζ := by
    intro fs hfs
    obtain ⟨⟨u, hp, ht⟩, hsz⟩ := hvalid fs hfs
    have hshape := fullSites_shape fs
    have hcard : (fullSites fs).card = 130 := by rw [hshape.1, hsz]
    have hev := fullSites_sum_even fs ⟨u, hp⟩
    set r := (∑ j ∈ fullSites fs, j.val) % 256
    have hr_mem : r ∈ (range 256).filter (fun r => r % 2 = 0) :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), by omega⟩
    have h0 : (PolePalette.loc a (fullSites fs)).eval 0 = ζ ^ r := by
      rw [hloc, eval_zero_full, hcard, show (-1 : F) ^ 130 = 1 by norm_num, one_mul]
      conv_lhs => rw [← Nat.mod_add_div (∑ j ∈ fullSites fs, j.val) 256, pow_add, pow_mul, hζ256,
        one_pow, mul_one]
    have h1sq : ((PolePalette.loc a (fullSites fs)).eval 1) ^ 2 = ζ ^ r * leafU ζ 6 64 7 := by
      rw [hloc]; exact eval_one_sq_full hζ128 fs hp ht hsz
    exact mem_biUnion.mpr ⟨r, hr_mem, mem_image.mpr ⟨_, mem_sqRoots_of_sq_eq h1sq, by
      simp only [evalPair, h0]⟩⟩
  obtain ⟨⟨c, v⟩, -, hcv⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := goodSels) (t := classes ζ) (f := evalPair) (n := B) hmaps
    (lt_of_le_of_lt (Nat.mul_le_mul_right B (card_classes_le ζ)) hB)
  let good := goodSels.filter fun fs => evalPair fs = (c, v)
  let family := good.image fullSites
  have hpop : B < family.card := by
    unfold family; rw [card_image_of_injOn (fun x _ y _ h => fullSites_inj h)]; exact hcv
  have hne : family.Nonempty := card_pos.mp (Nat.zero_le B |>.trans_lt hpop)
  let pal := negPalette ζ v ds
  have hcap : pal.card * ((2 * m) / K) ≤ 2 * m :=
    (Nat.mul_le_mul_right _ ((card_negPalette_le ζ v ds).trans hK.le)).trans (Nat.mul_div_le _ _)
  have hlow := PolePalette.lower (ReservedFiberList.cyclicDomain g hg) a 0 128
    hap (by decide) (fun i => Units.ne_zero (g ^ ((2 * m) * i.val)))
    (b := 128) (Fintype.card_fin _) hs (by decide)
    (fun i j => by simpa only [Fintype.card_fin] using ReservedFiberList.cyclicDomain_pow hs g hg (i, j))
    family hne c v pal hcap (by
      intro S hS
      obtain ⟨fs, hfs, rfl⟩ := mem_image.mp hS
      obtain ⟨hfg, heq⟩ := mem_filter.mp hfs
      obtain ⟨_, hsz⟩ := hvalid fs hfg
      have hsh := fullSites_shape fs
      have hc0 : (PolePalette.loc a (fullSites fs)).eval 0 = c := congrArg Prod.fst heq
      have hv1 : (PolePalette.loc a (fullSites fs)).eval 1 = v := congrArg Prod.snd heq
      refine ⟨by rw [hsh.1, hsz], hsh.2.1, hsh.2.2, hc0, hv1, ?_⟩
      rw [haq, hloc]
      have hnsq := eval_neg_sq_full hζ128 hord fs hsz
      rw [← hloc fs 1, hv1, ← hloc fs (-1)] at hnsq
      rw [← hloc fs (-1)]
      exact mem_biUnion.mpr ⟨selD fs.2, hmem_d fs hfg, mem_sqRoots_of_sq_eq hnsq⟩)
  simp only [Fintype.card_prod, Fintype.card_fin] at hlow
  have gain_le : (2 * m) / K ≤ 2 * m := Nat.div_le_self _ _
  have hnum : 256 * (2 * m) - ((128 + 2) * (2 * m) + (2 * m - 1) + (2 * m) / K) =
      125 * (2 * m) + 1 - (2 * m) / K := by omega
  rw [hnum, show 256 * (2 * m) = (2 * m) * 256 from Nat.mul_comm _ _] at hlow
  have hpop' : (B : ℕ∞) < family.card := by exact_mod_cast hpop
  let rep (x : F) : Fin width → F := fun _ => x
  have hrep : Function.Injective rep := fun x y he => congrFun he ⟨0, hw⟩
  exact lt_of_lt_of_le (hpop'.trans_le hlow) (Lambda_le_of_injective_comp (e := rep) hrep
    (C := (ReedSolomon.code (ReservedFiberList.cyclicDomain g hg) (128 * (2 * m)) :
      Set (Fin 256 × Fin (2 * m) → F)))
    (D := interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code (ReservedFiberList.cyclicDomain g hg) (128 * (2 * m)) :
        Set (Fin 256 × Fin (2 * m) → F)))
    (fun _ h _ => h) _)

/-- Operational first-failure wrapper on any smooth domain of length `2^30`. -/
theorem first_failure_of_dvecs {I : Type} [Fintype F] [DecidableEq F] [Fintype I]
    (D : I ↪ F) [ReedSolomon.Smooth D]
    {K : ℕ} (hn : Fintype.card I = 2 ^ 30)
    (ds : Finset (DVec 6)) (goodSels : Finset FullSel)
    (hmem_d : ∀ fs ∈ goodSels, selD fs.2 ∈ ds)
    (hvalid : ∀ fs ∈ goodSels,
      (∃ u, hasPSum fs.2 u ∧ u + fs.1.card = 7) ∧ fs.1.card + selSize fs.2 = 130)
    (hB : 256 * (Fintype.card F / 2 ^ 128) < goodSels.card)
    (hK : 2 * ds.card = K)
    (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card I + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := I) 0) width = some e ∧
      e.val ≤ 125 * 2 ^ 22 + 1 - 2 ^ 22 / K := by
  let E := 125 * 2 ^ 22 + 1 - 2 ^ 22 / K
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [hn]; positivity)
  have room : E ≤ Fintype.card I := by
    rw [hn]; exact (Nat.sub_le _ _).trans (by decide)
  have hdim : prizeDimension (ι := I) 0 = 128 * (2 * 2097152) := by
    simp only [prizeDimension, prizeDenominator, hn]; decide
  have bad : ((Fintype.card F / 2 ^ 128 : ℕ) : ℕ∞) <
      Lambda (ListInterpolationBoundary.words D (prizeDimension (ι := I) 0) width)
        (gridPt (ι := I) E : ℝ) := by
    rw [hdim]
    simp only [gridPt, NNReal.coe_div, NNReal.coe_natCast, E]
    exact SponsorListLift.lift_from_cyclic D (m := 2097152) (K := K) (by rw [hn]; decide)
      (fun g hg => cyclic_of_dvecs (by decide) (NeZero.pos width) g hg ds goodSels
        hmem_d hvalid hB hK)
  rw [← RankExecutable.prizeBudget] at bad
  have fail : ¬ (Lambda (ListInterpolationBoundary.words D (prizeDimension (ι := I) 0) width)
        (gridPt (ι := I) E : ℝ) : ℝ≥0∞) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) * Fintype.card F :=
    fun safe => bad.not_ge ((ListSupportRank.lambda_le_floor_iff (K := F) _ _ _).mp safe)
  have cert := RankReview.listAnswer_correct D (prizeThreshold : ℝ≥0)
    (prizeDimension (ι := I) 0) width (Nat.div_le_self _ _)
    (gridPt (ι := I) E) (gridPt_le_one room)
  cases ans : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := I) 0) width with
  | none => rw [ans] at cert; exact (fail (cert.mpr trivial)).elim
  | some e =>
    refine ⟨e, rfl, ?_⟩
    rw [ans] at cert
    have cutoff := le_of_not_gt fun h => fail (cert.mpr h)
    change (e.val : ℝ≥0) / Fintype.card I ≤ (E : ℝ≥0) / Fintype.card I at cutoff
    change e.val ≤ E
    exact_mod_cast (div_le_div_iff_of_pos_right (show (0 : ℝ≥0) < Fintype.card I by
      exact_mod_cast Fintype.card_pos)).mp cutoff

/-- Half-rate list ceiling for every field with `|F| < 2^256`: `e.val ≤ 524,287,972`
(`−24` vs `OrientedListStronger.full_ceiling` `524,287,996`, `−28` vs `TriangularListBracket`). -/
theorem full_ceiling {I : Type} [Fintype F] [DecidableEq F] [Fintype I]
    (D : I ↪ F) [ReedSolomon.Smooth D]
    (hn : Fintype.card I = 2 ^ 30) (field : Fintype.card F < 2 ^ 256)
    (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card I + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := I) 0) width = some e ∧ e.val ≤ 524287972 := by
  obtain ⟨ds, gs, h1, h2, hK, hpop⟩ := PolePaletteCertProof.bundle_256
  have hb : Fintype.card F / 2 ^ 128 < 2 ^ 128 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 128)).mpr field
  have hB : 256 * (Fintype.card F / 2 ^ 128) < gs.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 256 (Nat.le_sub_one_of_lt hb)) hpop
  obtain ⟨e, he, hle⟩ := first_failure_of_dvecs D hn ds gs h1 h2 hB hK width
  exact ⟨e, he, hle.trans (by decide)⟩

/-- Half-rate list ceiling for every field with `|F| < 2^255`: `e.val ≤ 524,287,888`
(`−87` vs `OrientedListStronger.half_ceiling` `524,287,975`, `−103` vs `TriangularListBracket`). -/
theorem half_ceiling {I : Type} [Fintype F] [DecidableEq F] [Fintype I]
    (D : I ↪ F) [ReedSolomon.Smooth D]
    (hn : Fintype.card I = 2 ^ 30) (field : Fintype.card F < 2 ^ 255)
    (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card I + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := I) 0) width = some e ∧ e.val ≤ 524287888 := by
  obtain ⟨ds, gs, h1, h2, hK, hpop⟩ := PolePaletteCertProof.bundle_255
  have hb : Fintype.card F / 2 ^ 128 < 2 ^ 127 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 128)).mpr field
  have hB : 256 * (Fintype.card F / 2 ^ 128) < gs.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 256 (Nat.le_sub_one_of_lt hb)) hpop
  obtain ⟨e, he, hle⟩ := first_failure_of_dvecs D hn ds gs h1 h2 hB hK width
  exact ⟨e, he, hle.trans (by decide)⟩

/-- Half-rate list ceiling for every field with `|F| ≤ P_BLS`: `e.val ≤ 524,287,870`
(`−94` vs `OrientedListStronger.bls_ceiling` `524,287,964`, exact `pole-palette.md` optimum!). -/
theorem bls_ceiling {I : Type} [Fintype F] [DecidableEq F] [Fintype I]
    (D : I ↪ F) [ReedSolomon.Smooth D]
    (hn : Fintype.card I = 2 ^ 30) (field : Fintype.card F ≤ BlsScalarSubgroup.P)
    (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card I + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := I) 0) width = some e ∧ e.val ≤ 524287870 := by
  obtain ⟨ds, gs, h1, h2, hK, hpop⟩ := PolePaletteCertProof.bundle_bls
  have hB : 256 * (Fintype.card F / 2 ^ 128) < gs.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 256 (Nat.div_le_div_right (c := 2 ^ 128) field))
      (by simpa [B_BLS, BlsScalarSubgroup.P] using hpop)
  obtain ⟨e, he, hle⟩ := first_failure_of_dvecs D hn ds gs h1 h2 hB hK width
  exact ⟨e, he, hle.trans (by decide)⟩

#print axioms full_ceiling
#print axioms half_ceiling
#print axioms bls_ceiling

end ProximityGap.PolePaletteFull
