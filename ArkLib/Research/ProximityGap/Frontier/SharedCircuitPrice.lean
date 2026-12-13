/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CircuitDensity

/-! # A joint charge for shared and detecting circuits

A circuit which fits the direction can be used at most n − t + 1 times.
A circuit which detects the direction can be used just once. Charging
the two at different rates improves the density estimate for t > k + 1.
-/

set_option autoImplicit false
namespace ProximityGap.SharedCircuitPrice
open Finset
open scoped NNReal
variable {I F : Type} [Field F] [DecidableEq I] [Fintype I]

private def Fits (C : Submodule F (I → F)) (v : I → F) (U : Finset I) : Prop :=
  ∃ b ∈ C, ∀ i ∈ U, b i = v i

omit [DecidableEq I] [Fintype I] in
private theorem two (C : Submodule F (I → F)) (u v : I → F)
    {A B : Finset I} {z w : F} (ne : z ≠ w)
    (h : Fits C (fun i => u i + z * v i) A)
    (g : Fits C (fun i => u i + w * v i) B) :
    ∃ b ∈ C, ∀ i ∈ A, i ∈ B → b i = v i := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := g
  refine ⟨(z - w)⁻¹ • (f - g), C.smul_mem _ (C.sub_mem hf hg), ?_⟩
  intro i ia ib
  change (z - w)⁻¹ * (f i - g i) = v i
  rw [ef i ia, eg i ib, show u i + z * v i - (u i + w * v i) = (z - w) * v i by ring]
  exact inv_mul_cancel_left₀ (sub_ne_zero.mpr ne) _

open Classical in
omit [DecidableEq I] in
private theorem per_circuit (dom : I ↪ F) (k t : ℕ) (u v : I → F) (S : F → Finset I)
    (W : Finset F) (U : Finset I) (hU : k ≤ U.card)
    (sub : ∀ z ∈ W, U ⊆ S z)
    (large : ∀ z ∈ W, t ≤ (S z).card)
    (fold : ∀ z ∈ W, Fits (ReedSolomon.code dom k) (fun i => u i + z * v i) (S z))
    (bad : ∀ z ∈ W, ¬ Fits (ReedSolomon.code dom k) v (S z)) :
    W.card * (1 + if ¬ Fits (ReedSolomon.code dom k) v U then Fintype.card I - t else 0)
      ≤ Fintype.card I - t + 1 := by
  classical
  let C := ReedSolomon.code dom k
  by_cases fit : Fits C v U
  · rw [ite_eq_right (not_not.mpr fit), add_zero, mul_one]
    obtain ⟨b, hb, eb⟩ := fit
    have outside : ∀ z : W, ∃ i ∈ S z.val, b i ≠ v i := by
      intro z
      by_contra! h
      exact bad z.val z.property ⟨b, hb, h⟩
    choose x hx off using outside
    have pin (z w : W) (h : x z ∈ S w.val) : z = w := by
      by_contra ne
      obtain ⟨a, ha, ea⟩ := two C u v (fun e => ne (Subtype.ext e))
        (fold z.val z.property) (fold w.val w.property)
      have eq : a = b := ReedSolomon.eq_of_agree_of_card_le ha hb hU (fun i hi =>
        (ea i (sub z.val z.property hi) (sub w.val w.property hi)).trans (eb i hi).symm)
      exact off z (eq ▸ ea _ (hx z) h)
    by_cases hw : W.Nonempty
    · obtain ⟨z, hz⟩ := hw
      let w : W := ⟨z, hz⟩
      have hc := card_le_card_of_injOn (s := (univ : Finset W).erase w)
        (t := univ \ S w.val) (f := x)
        (fun z h => mem_sdiff.mpr ⟨mem_univ _, fun hh => (mem_erase.mp h).1 (pin z w hh)⟩)
        (fun z _ r _ eq => pin z r (by rw [eq]; exact hx r))
      rw [card_erase_of_mem (mem_univ w), card_sdiff, inter_univ, card_univ, card_univ,
        Fintype.card_coe] at hc
      have := large w.val w.property
      omega
    · simp [not_nonempty_iff_eq_empty.mp hw]
  · rw [ite_eq_left fit, add_comm 1]
    have hc : W.card ≤ 1 := by
      apply card_le_one.mpr
      intro z hz w hw
      by_contra ne
      obtain ⟨a, ha, ea⟩ := two C u v ne (fold z hz) (fold w hw)
      exact fit ⟨a, ha, fun i hi => ea i (sub z hz hi) (sub w hw hi)⟩
    exact (Nat.mul_le_mul_right _ hc).trans (le_of_eq (one_mul _))

open Classical in
omit [DecidableEq I] in
/-- Count one witness per scalar, charging even circuits which fit the direction.
This includes arbitrary evaluation domains and arbitrary received rows. -/
theorem mca_count_mul_le [Fintype F]
    (dom : I ↪ F) (k t : ℕ) (δ : ℝ≥0) (u v : I → F) (ht : 0 < t)
    (hδ : ∀ S : Finset I, (1-δ) * (Fintype.card I : ℝ≥0) ≤ S.card → t ≤ S.card) :
    (univ.filter (mcaEvent (F := F) (ReedSolomon.code dom k : Set (I → F)) δ u v)).card *
      (t.choose (k + 1) + (Fintype.card I - t) * (t - 1).choose k) ≤
      (Fintype.card I).choose (k + 1) * (Fintype.card I - t + 1) := by
  classical
  let C := ReedSolomon.code dom k
  let Z := univ.filter (mcaEvent (F := F) (C : Set (I → F)) δ u v)
  have witness (z : F) (hz : z ∈ Z) : ∃ S : Finset I, t ≤ S.card ∧
      Fits C (fun i => u i + z * v i) S ∧ ¬ Fits C v S := by
    obtain ⟨S, hs, ⟨f, hf, ef⟩, hn⟩ := (mem_filter.mp hz).2
    refine ⟨S, hδ S hs, ⟨f, hf, ef⟩, ?_⟩
    rintro ⟨b, hb, eb⟩
    apply hn
    refine ⟨f - z • b, C.sub_mem hf (C.smul_mem z hb), b, hb, fun i hi => ⟨?_, eb i hi⟩⟩
    change f i - z * b i = u i
    rw [ef i hi, eb i hi]
    simp
  choose! S large fold bad using witness
  let e := Fintype.card I - t
  let Q := (univ : Finset I).powersetCard (k + 1)
  let cost (U : Finset I) : ℕ := 1 + if ¬ Fits C v U then e else 0
  let pay (z : F) (U : Finset I) : ℕ := if U ⊆ S z then cost U else 0
  have row (z : F) (hz : z ∈ Z) :
      t.choose (k + 1) + e * (t - 1).choose k ≤ ∑ U ∈ Q, pay z U := by
    have filter : Q.filter (fun U => U ⊆ S z) = (S z).powersetCard (k + 1) := by
      ext U
      simp [Q, mem_powersetCard, and_comm]
    have hd : (t - 1).choose k ≤
        (((S z).powersetCard (k + 1)).filter (fun U => ¬ Fits C v U)).card :=
      (Nat.choose_le_choose k (Nat.sub_le_sub_right (large z hz) 1)).trans
        (CircuitDensity.detecting_density (C : Set (I → F)) v (S z) k
          (fun _ hc _ hd _ hcard hag => ReedSolomon.eq_of_agree_of_card_le hc hd hcard hag)
          (card_pos.mp (ht.trans_le (large z hz))) (bad z hz))
    dsimp only [pay]
    rw [← sum_filter, filter]
    dsimp only [cost]
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
      mul_one, card_powersetCard, mul_comm e]
    exact Nat.add_le_add (Nat.choose_le_choose _ (large z hz)) (Nat.mul_le_mul_right _ hd)
  have col (U : Finset I) (hu : U ∈ Q) : ∑ z ∈ Z, pay z U ≤ e + 1 := by
    dsimp only [pay]
    rw [← sum_filter, sum_const, smul_eq_mul]
    have hu' := (mem_powersetCard.mp hu).2
    exact per_circuit dom k t u v S _ U (by omega) (fun _ h => (mem_filter.mp h).2)
      (fun _ h => large _ (mem_filter.mp h).1) (fun _ h => fold _ (mem_filter.mp h).1)
      (fun _ h => bad _ (mem_filter.mp h).1)
  calc
    Z.card * (t.choose (k + 1) + e * (t - 1).choose k) =
        ∑ _z ∈ Z, (t.choose (k + 1) + e * (t - 1).choose k) := by simp
    _ ≤ ∑ z ∈ Z, ∑ U ∈ Q, pay z U := sum_le_sum row
    _ = ∑ U ∈ Q, ∑ z ∈ Z, pay z U := sum_comm
    _ ≤ ∑ _U ∈ Q, (e + 1) := sum_le_sum col
    _ = (Fintype.card I).choose (k + 1) * (e + 1) := by simp [Q]

#print axioms mca_count_mul_le

open Classical in
private noncomputable def extra (C : Submodule F (I → F)) (v : I → F) (K S : Finset I) :
    Finset I :=
  (S \ K).filter fun x => ¬ Fits C v (insert x K)

omit [Fintype I] in
/-- Count detecting circuits with one of their sites distinguished. -/
private theorem flags [Nonempty I] (C : Submodule F (I → F)) (v : I → F)
    (S : Finset I) (k : ℕ) (uniq : ∀ c ∈ C, ∀ d ∈ C, ∀ T : Finset I, k ≤ T.card →
      (∀ i ∈ T, c i = d i) → c = d)
    (hs : S.Nonempty) (bad : ¬ Fits C v S) :
    (k + 1) * (S.card - 1).choose k ≤ ∑ K ∈ S.powersetCard k, (extra C v K S).card := by
  classical
  let U := (S.powersetCard (k + 1)).filter fun J => ¬ Fits C v J
  let P := S.powersetCard k
  have lo : (S.card - 1).choose k ≤ U.card :=
    CircuitDensity.detecting_density (C : Set (I → F)) v S k uniq hs bad
  have left (J : Finset I) (hj : J ∈ U) :
      k + 1 = ∑ K ∈ P, if K ⊆ J then 1 else 0 := by
    obtain ⟨sub, hc⟩ := mem_powersetCard.mp (mem_filter.mp hj).1
    have he : P.filter (fun K => K ⊆ J) = J.powersetCard k := by
      ext K
      simp only [P, mem_filter, mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans sub, h.2⟩, h.1⟩⟩
    rw [← card_filter, he, card_powersetCard, hc, Nat.choose_succ_self_right]
  have right (K : Finset I) (hk : K ∈ P) :
      (∑ J ∈ U, if K ⊆ J then 1 else 0) ≤ (extra C v K S).card := by
    rw [← card_filter]
    have extension (J : Finset I) (hj : J ∈ U.filter fun J => K ⊆ J) :
        ∃ x ∈ extra C v K S, J = insert x K := by
      obtain ⟨hj, sub⟩ := mem_filter.mp hj
      obtain ⟨hjs, hbad⟩ := mem_filter.mp hj
      obtain ⟨hjs, cj⟩ := mem_powersetCard.mp hjs
      have ck := (mem_powersetCard.mp hk).2
      obtain ⟨x, hx, hxk⟩ : ∃ x ∈ J, x ∉ K := by
        by_contra! hn
        have := card_le_card (show J ⊆ K from fun _ h => hn _ h)
        omega
      have eq : insert x K = J := eq_of_subset_of_card_le (insert_subset hx sub)
        (by rw [card_insert_of_notMem hxk]; omega)
      exact ⟨x, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hjs hx, hxk⟩, by rw [eq]; exact hbad⟩, eq.symm⟩
    choose! x hx eq using extension
    exact card_le_card_of_injOn (f := x) (fun J hj => hx J hj)
      (fun J hj L hl h => by rw [eq J hj, eq L hl, h])
  calc
    _ ≤ (k + 1) * U.card := Nat.mul_le_mul_left _ lo
    _ = ∑ J ∈ U, (k + 1) := by simp [mul_comm]
    _ = ∑ J ∈ U, ∑ K ∈ P, if K ⊆ J then 1 else 0 := sum_congr rfl left
    _ = ∑ K ∈ P, ∑ J ∈ U, if K ⊆ J then 1 else 0 := sum_comm
    _ ≤ _ := sum_le_sum right

open Classical in
private theorem fit_charge (dom : I ↪ F) (k t a b c : ℕ)
    (cost : ∀ d : ℕ, 1 ≤ d → d ≤ t - k → (a + b * d) * (1 + (Fintype.card I - t) / d) ≤ c)
    (hkt : k < t) (u v : I → F) (f : F → I → F) (S : F → Finset I)
    (full : ∀ z i, i ∈ S z ↔ f z i = u i + z * v i)
    (W : Finset F) (K : Finset I) (hK : K.card = k)
    (sub : ∀ z ∈ W, K ⊆ S z) (large : ∀ z ∈ W, t ≤ (S z).card)
    (code : ∀ z ∈ W, f z ∈ ReedSolomon.code dom k)
    (bad : ∀ z ∈ W, ¬ Fits (ReedSolomon.code dom k) v (S z)) (z : F) (hz : z ∈ W) :
    a + b ≤ c / W.card ∧ ((S z).card = t →
      a + b * (extra (ReedSolomon.code dom k) v K (S z)).card ≤ c / W.card) := by
  classical
  let C := ReedSolomon.code dom k
  let E (w : F) := extra C v K (S w)
  have fold (w : F) (hw : w ∈ W) : Fits C (fun i => u i + w * v i) (S w) :=
    ⟨f w, code w hw, fun i hi => (full w i).mp hi⟩
  have cp := per_circuit dom k t u v S W K hK.ge sub large fold bad
  have mpos := card_pos.mpr (show W.Nonempty from ⟨z, hz⟩)
  have cap : W.card ≤ Fintype.card I - t + 1 :=
    (Nat.le_mul_of_pos_right _ (Nat.zero_lt_one.trans_le (Nat.le_add_right _ _))).trans cp
  have base : a + b ≤ c / W.card := by
    apply (Nat.le_div_iff_mul_le mpos).mpr
    have h := cost 1 le_rfl (by omega)
    rw [mul_one, Nat.div_one, add_comm 1] at h
    exact (Nat.mul_le_mul_left _ cap).trans h
  refine ⟨base, fun exactSize => ?_⟩
  have ins (w : F) : E w ⊆ S w \ K := filter_subset _ _
  have part (w : F) : (S w \ E w).card + (E w).card = (S w).card :=
    card_sdiff_add_card_eq_card (fun _ h => (mem_sdiff.mp (ins w h)).1)
  have common (p : F) (hp : p ∈ W) (r : F) (hr : r ∈ W) : S p \ E p ⊆ S r \ E r := by
    intro i hi
    obtain ⟨hi, off⟩ := mem_sdiff.mp hi
    by_cases hk : i ∈ K
    · exact mem_sdiff.mpr ⟨sub r hr hk, fun h => (mem_sdiff.mp (ins r h)).2 hk⟩
    have fit : Fits C v (insert i K) := by
      by_contra ne
      exact off (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi, hk⟩, ne⟩)
    obtain ⟨w, hw, ew⟩ := fit
    have eq : f p + (r - p) • w = f r := by
      apply ReedSolomon.eq_of_agree_of_card_le
        (C.add_mem (code p hp) (C.smul_mem _ hw)) (code r hr) hK.ge
      intro x hx
      change f p x + (r - p) * w x = f r x
      rw [(full p x).mp (sub p hp hx), (full r x).mp (sub r hr hx),
        ew _ (mem_insert_of_mem hx)]
      ring
    refine mem_sdiff.mpr ⟨(full r i).mpr ?_, fun h =>
      (mem_filter.mp h).2 ⟨w, hw, ew⟩⟩
    rw [← eq]
    change f p i + (r - p) * w i = _
    rw [(full p i).mp hi, ew _ (mem_insert_self ..)]
    ring
  have dmax : (E z).card ≤ t - k := by
    have h := card_le_card (ins z)
    rwa [card_sdiff_of_subset (sub z hz), exactSize, hK] at h
  by_cases pos : 0 < (E z).card
  · have low (w : F) (hw : w ∈ W) : (E z).card ≤ (E w).card := by
      have := card_le_card (common w hw z hz)
      have := part w
      have := part z
      have := large w hw
      omega
    have dis : (↑W : Set F).PairwiseDisjoint E := by
      intro p hp r hr ne
      apply disjoint_left.mpr
      intro i hi hj
      obtain ⟨g, hg, eg⟩ := two C u v ne (fold p hp) (fold r hr)
      apply (mem_filter.mp hi).2
      refine ⟨g, hg, ?_⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | h
      · exact eg x (mem_sdiff.mp (ins p hi)).1 (mem_sdiff.mp (ins r hj)).1
      · exact eg x (sub p hp h) (sub r hr h)
    have su : W.biUnion E ⊆ univ \ (S z \ E z) := by
      intro i hi
      obtain ⟨w, hw, hew⟩ := mem_biUnion.mp hi
      exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp (common z hz w hw h)).2 hew⟩
    have cnt : W.card * (E z).card ≤ Fintype.card I - (S z \ E z).card := by
      calc
        _ = ∑ _w ∈ W, (E z).card := by simp
        _ ≤ ∑ w ∈ W, (E w).card := sum_le_sum low
        _ = (W.biUnion E).card := (card_biUnion dis).symm
        _ ≤ _ := by simpa [card_sdiff_of_subset (subset_univ _)] using card_le_card su
    have m : W.card ≤ 1 + (Fintype.card I - t) / (E z).card := by
      have he : W.card - 1 ≤ (Fintype.card I - t) / (E z).card := by
        apply (Nat.le_div_iff_mul_le pos).mpr
        rw [Nat.sub_mul, one_mul]
        have := part z
        omega
      omega
    exact (Nat.le_div_iff_mul_le mpos).mpr
      ((Nat.mul_le_mul_left _ m).trans (cost _ pos dmax))
  · change a + b * (E z).card ≤ _
    rw [Nat.eq_zero_of_not_pos pos, mul_zero, add_zero]
    exact (Nat.le_add_right _ b).trans base

open Classical in
omit [DecidableEq I] in
/-- Round the occupancy at each k-set before summing. The hypotheses are finite
inequalities for the chosen prices and a size comparison for oversized witnesses. -/
theorem local_count [Fintype F] [Nonempty I]
    (dom : I ↪ F) (k t a b c : ℕ) (δ : ℝ≥0) (u v : I → F) (hkt : k < t)
    (hδ : ∀ S : Finset I, (1-δ) * (Fintype.card I : ℝ≥0) ≤ S.card → t ≤ S.card)
    (cost : ∀ d : ℕ, 1 ≤ d → d ≤ t - k → (a + b * d) * (1 + (Fintype.card I - t) / d) ≤ c)
    (over : a * t.choose k + b * ((k + 1) * (t - 1).choose k) ≤ (t + 1).choose k * (a + b)) :
    (univ.filter (mcaEvent (F := F) (ReedSolomon.code dom k : Set (I → F)) δ u v)).card *
      (a * t.choose k + b * ((k + 1) * (t - 1).choose k)) ≤ (Fintype.card I).choose k * c := by
  classical
  let C := ReedSolomon.code dom k
  let Z := univ.filter (mcaEvent (F := F) (C : Set (I → F)) δ u v)
  let H (z : F) (g : I → F) := univ.filter (fun i => g i = u i + z * v i)
  have witness (z : F) (hz : z ∈ Z) :
      ∃ g ∈ C, t ≤ (H z g).card ∧ ¬ Fits C v (H z g) := by
    obtain ⟨S, hs, ⟨g, hg, eg⟩, hn⟩ := (mem_filter.mp hz).2
    have sub : S ⊆ H z g := fun _ h => mem_filter.mpr ⟨mem_univ _, eg _ h⟩
    refine ⟨g, hg, (hδ S hs).trans (card_le_card sub), ?_⟩
    rintro ⟨d, hd, ed⟩
    apply hn
    refine ⟨g - z • d, C.sub_mem hg (C.smul_mem z hd), d, hd, fun i hi => ⟨?_, ed i (sub hi)⟩⟩
    change g i - z * d i = u i
    rw [eg i hi, ed i (sub hi)]
    simp
  choose! f code large bad using witness
  let S (z : F) := H z (f z)
  have full (z : F) (i : I) : i ∈ S z ↔ f z i = u i + z * v i := by simp [S, H]
  let Q := (univ : Finset I).powersetCard k
  let W (K : Finset I) := Z.filter (fun z => K ⊆ S z)
  let rate (K : Finset I) := c / (W K).card
  let pay (z : F) (K : Finset I) := if K ⊆ S z then rate K else 0
  have row (z : F) (hz : z ∈ Z) :
      a * t.choose k + b * ((k + 1) * (t - 1).choose k) ≤ ∑ K ∈ Q, pay z K := by
    have filter : Q.filter (fun K => K ⊆ S z) = (S z).powersetCard k := by
      ext K
      simp [Q, mem_powersetCard, and_comm]
    dsimp only [pay]
    rw [← sum_filter, filter]
    have inc (K : Finset I) (hk : K ∈ (S z).powersetCard k) :
        a + b ≤ rate K ∧ ((S z).card = t → a + b * (extra C v K (S z)).card ≤ rate K) := by
      obtain ⟨hs, ck⟩ := mem_powersetCard.mp hk
      exact fit_charge dom k t a b c cost hkt u v f S full (W K) K ck
        (fun _ h => (mem_filter.mp h).2) (fun _ h => large _ (mem_filter.mp h).1)
        (fun _ h => code _ (mem_filter.mp h).1) (fun _ h => bad _ (mem_filter.mp h).1)
        z (mem_filter.mpr ⟨hz, hs⟩)
    have sz : t ≤ (S z).card := large z hz
    rcases sz.eq_or_lt with he | lt
    · have fl := flags C v (S z) k
        (fun _ hc _ hd _ hcard hag => ReedSolomon.eq_of_agree_of_card_le hc hd hcard hag)
        (card_pos.mp ((by omega : 0 < t).trans_le sz)) (bad z hz)
      rw [← he] at fl
      apply le_trans _ (sum_le_sum fun K hk => (inc K hk).2 he.symm)
      rw [sum_add_distrib, sum_const, smul_eq_mul, card_powersetCard, ← he, ← mul_sum, mul_comm a]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ fl) _
    · apply over.trans
      apply le_trans _ (sum_le_sum fun K hk => (inc K hk).1)
      rw [sum_const, smul_eq_mul, card_powersetCard]
      exact Nat.mul_le_mul_right _ (Nat.choose_le_choose k lt)
  have col (K : Finset I) (_ : K ∈ Q) : ∑ z ∈ Z, pay z K ≤ c := by
    dsimp only [pay]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    exact Nat.div_mul_le_self _ _
  calc
    Z.card * (a * t.choose k + b * ((k + 1) * (t - 1).choose k)) =
        ∑ _z ∈ Z, (a * t.choose k + b * ((k + 1) * (t - 1).choose k)) := by simp
    _ ≤ ∑ z ∈ Z, ∑ K ∈ Q, pay z K := sum_le_sum row
    _ = ∑ K ∈ Q, ∑ z ∈ Z, pay z K := sum_comm
    _ ≤ ∑ _K ∈ Q, c := sum_le_sum col
    _ = (Fintype.card I).choose k * c := by simp [Q]

#print axioms local_count

end ProximityGap.SharedCircuitPrice
