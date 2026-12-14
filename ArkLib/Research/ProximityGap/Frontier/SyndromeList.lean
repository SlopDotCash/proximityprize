/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SyndromeDepth
import ArkLib.Research.ProximityGap.Frontier.SyndromeMDS
import ArkLib.Research.ProximityGap.Frontier.SyndromeErrors
import ArkLib.Research.ProximityGap.Frontier.SyndromeLiftImage

/-! # Reed–Solomon list overflow from a short intersection of syndrome spaces

The search variables are a list of at most 2e + 1 − (n − k) supports.
One computes the common subspace and counts distinct lifts on it. No
received word or tuple of messages occurs in this decision test.
-/

namespace ProximityGap.SyndromeDepth

open Code Module ReedSolomon

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]
  {k e B m : ℕ} (α : I ↪ K)

/-- Index the error supports by the exact radius, including possible padding. -/
abbrev Mask (I : Type) (e : ℕ) := {S : Finset I // S.card = e}

/-- A vector on a support extended by zero. -/
def pad (S : Mask I e) : (↥S.val → K) →ₗ[K] (I → K) where
  toFun f i := if h : i ∈ S.val then f ⟨i, h⟩ else 0
  map_add' f g := by ext i; by_cases h : i ∈ S.val <;> simp [h]
  map_smul' c f := by ext i; by_cases h : i ∈ S.val <;> simp [h]

omit [Fintype I] in
private theorem pad_off (S : Mask I e) (f : ↥S.val → K) :
    ∀ i ∉ S.val, pad S f i = 0 := by
  intro i hi
  simp [pad, hi]

omit [Fintype I] in
private theorem pad_inj (S : Mask I e) : Function.Injective (pad (K := K) S) := by
  intro f g heq
  funext i
  simpa [pad, i.property] using congrFun heq i.val

omit [Fintype I] in
private theorem pad_eq (S : Mask I e) (x : I → K) (hx : ∀ i ∉ S.val, x i = 0) :
    pad S (fun i => x i.val) = x := by
  ext i
  by_cases hi : i ∈ S.val
  · simp [pad, hi]
  · simp [pad, hi, hx i hi]

/-- The parity check restricted to a support. -/
noncomputable def checkOn (k : ℕ) (S : Mask I e) : (↥S.val → K) →ₗ[K] ((I → K) ⧸ code α k) :=
  (code α k).mkQ.comp (pad S)

/-- The column span of a support in the quotient model. -/
noncomputable def columns (k : ℕ) (S : Mask I e) : Submodule K ((I → K) ⧸ code α k) :=
  LinearMap.range (checkOn α k S)

/-- Decode on the support, extending the lift linearly away from its domain. -/
noncomputable def liftOn (k : ℕ) (S : Mask I e) : ((I → K) ⧸ code α k) →ₗ[K] (I → K) :=
  (pad S).comp (checkOn α k S).leftInverse

omit [Fintype I] in
/-- The parity-check image of a support has dimension at most its size. -/
theorem columns_le (k : ℕ) (S : Mask I e) : finrank K (columns α k S) ≤ e := by
  have hr := (checkOn α k S).finrank_range_le
  rwa [finrank_fintype_fun_eq_card, Fintype.card_coe, S.property] at hr

omit [Fintype I] in
private theorem in_columns (S : Mask I e) (x : I → K)
    (hx : ∀ i ∉ S.val, x i = 0) : (code α k).mkQ x ∈ columns α k S := by
  refine ⟨fun i => x i.val, ?_⟩
  change (code α k).mkQ (pad S (fun i => x i.val)) = _
  rw [pad_eq S x hx]

omit [Fintype I] in
private theorem lift_off (S : Mask I e) (z : (I → K) ⧸ code α k) :
    ∀ i ∉ S.val, liftOn α k S z i = 0 :=
  pad_off _ _

private theorem check_inj (hk : k ≤ Fintype.card I) (he : e ≤ Fintype.card I - k)
    (S : Mask I e) : LinearMap.ker (checkOn α k S) = ⊥ := by
  apply LinearMap.ker_eq_bot.mpr
  intro f g h
  exact pad_inj S (syndrome_injective α hk (S.property.trans_le he)
    (pad_off S f) (pad_off S g) h)

private theorem lift_check (hk : k ≤ Fintype.card I) (he : e ≤ Fintype.card I - k)
    (S : Mask I e) (x : I → K) (hx : ∀ i ∉ S.val, x i = 0) :
    liftOn α k S ((code α k).mkQ x) = x := by
  let f : ↥S.val → K := fun i => x i.val
  have hr : pad S f = x := pad_eq S x hx
  rw [← hr]
  exact congrArg (pad S) (LinearMap.leftInverse_apply_of_inj (check_inj α hk he S) f)

private theorem check_lift (hk : k ≤ Fintype.card I) (he : e ≤ Fintype.card I - k)
    (S : Mask I e) {z : (I → K) ⧸ code α k} (hz : z ∈ columns α k S) :
    (code α k).mkQ (liftOn α k S z) = z := by
  obtain ⟨f, rfl⟩ := hz
  exact congrArg (code α k).mkQ (lift_check α hk he S _ (pad_off S f))

/-- Different lifts at a common syndrome already use a spanning union of columns. -/
theorem columns_span (hk : k ≤ Fintype.card I) (he : e ≤ Fintype.card I - k)
    (S T : Mask I e) (z : (I → K) ⧸ code α k)
    (hS : z ∈ columns α k S) (hT : z ∈ columns α k T)
    (hd : liftOn α k S z ≠ liftOn α k T z) : columns α k S ⊔ columns α k T = ⊤ := by
  have hu : Fintype.card I - k ≤ (S.val ∪ T.val).card := by
    by_contra! h
    exact hd (syndrome_injective α hk h.le
      (fun i hi => lift_off α S z i fun ha => hi (Finset.mem_union_left _ ha))
      (fun i hi => lift_off α T z i fun ha => hi (Finset.mem_union_right _ ha))
      ((check_lift α hk he S hS).trans (check_lift α hk he T hT).symm))
  apply top_unique
  intro u _
  obtain ⟨x, hx, rfl⟩ := syndrome_surjective α hu u
  let y : I → K := fun i => if i ∈ S.val then x i else 0
  have hy : ∀ i ∉ S.val, y i = 0 := by intro i hi; simp [y, hi]
  have ht : ∀ i ∉ T.val, (x - y) i = 0 := by
    intro i hi
    by_cases hs : i ∈ S.val
    · simp [y, hs]
    · have hx' := hx i (by simp [hs, hi])
      simp [y, hs, hx']
  exact Submodule.mem_sup.mpr ⟨_, in_columns α S y hy, _, in_columns α T _ ht,
    by rw [← map_add, add_sub_cancel]⟩

/-- A support spans a subspace if its syndrome columns contain that entire space. -/
def Spans (X : Submodule K ((I → K) ⧸ code α k)) (S : Finset I) : Prop :=
  ∀ z ∈ X, ∃ x : I → K, (∀ a ∉ S, x a = 0) ∧ (code α k).mkQ x = z

/-- The inclusion-minimal supports of size at most the error budget spanning X. -/
def minimalSupports (e : ℕ) (X : Submodule K ((I → K) ⧸ code α k)) : Set (Finset I) :=
  {S | S.card ≤ e ∧ Spans α X S ∧ ∀ T ⊆ S, Spans α X T → S ⊆ T}

/-- A padded support can be reduced by deleting all its identically zero coordinates. -/
noncomputable def active (X : Submodule K ((I → K) ⧸ code α k)) (S : Mask I e) :
    Finset I := by
  classical
  exact S.val.filter fun a => ∃ z ∈ X, liftOn α k S z a ≠ 0

omit [Fintype I] in
private theorem mem_active {X : Submodule K ((I → K) ⧸ code α k)} {S : Mask I e} {a : I} :
    a ∈ active α X S ↔ ∃ z ∈ X, liftOn α k S z a ≠ 0 := by
  classical
  rw [active, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨z, _, h⟩
  exact by_contra fun ha => h (lift_off α S z a ha)

omit [Fintype I] in
private theorem active_sub (X : Submodule K ((I → K) ⧸ code α k)) (S : Mask I e) :
    active α X S ⊆ S.val := by
  classical
  exact Finset.filter_subset _ _

private theorem active_spans (hk : k ≤ Fintype.card I) (he : e ≤ Fintype.card I - k)
    {X : Submodule K ((I → K) ⧸ code α k)} {S : Mask I e} (hs : X ≤ columns α k S) :
    Spans α X (active α X S) := by
  intro z hz
  refine ⟨_, ?_, check_lift α hk he S (hs hz)⟩
  intro a ha
  by_contra hn
  exact ha ((mem_active α).mpr ⟨z, hz, hn⟩)

private theorem active_least (hk : k ≤ Fintype.card I) (he : e ≤ Fintype.card I - k)
    {X : Submodule K ((I → K) ⧸ code α k)} {S : Mask I e} {T : Finset I}
    (ht : T ⊆ S.val) (h : Spans α X T) : active α X S ⊆ T := by
  intro a ha
  obtain ⟨z, hz, hne⟩ := (mem_active α).mp ha
  obtain ⟨x, hx, rfl⟩ := h z hz
  rw [lift_check α hk he S _ (fun i hi => hx i fun h' => hi (ht h'))] at hne
  exact by_contra fun ha' => hne (hx a ha')

/-- The lift count has a formulation using only containments of column spans.
In particular it is independent of the choice of extending linear inverses. -/
theorem liftCount_eq_minimal (hk : k ≤ Fintype.card I) (he : e ≤ Fintype.card I - k)
    (X : Submodule K ((I → K) ⧸ code α k)) :
    liftCount (columns α k) (liftOn α k) X (I := Mask I e) =
      (minimalSupports α e X).ncard := by
  have classify (S T : Mask I e) (hs : X ≤ columns α k S) (ht : X ≤ columns α k T) :
      active α X S = active α X T ↔ ∀ z ∈ X, liftOn α k S z = liftOn α k T z := by
    constructor
    · intro h z hz
      apply syndrome_injective α hk (T.property.trans_le he) _ (lift_off α T z)
        ((check_lift α hk he S (hs hz)).trans (check_lift α hk he T (ht hz)).symm)
      intro a ha
      by_contra hn
      have hmem := (mem_active α (S := S)).mpr ⟨z, hz, hn⟩
      rw [h] at hmem
      exact ha (active_sub α X T hmem)
    · intro h
      ext a
      rw [mem_active, mem_active]
      exact exists_congr fun z => and_congr_right fun hz => by rw [h z hz]
  rw [liftCount_eq_ncard_image _ _ _ (active α X) classify]
  congr 1
  ext T
  constructor
  · rintro ⟨S, hS, rfl⟩
    have hsub := active_sub α X S
    exact ⟨(Finset.card_le_card hsub).trans_eq S.property, active_spans α hk he hS,
      fun _ ht h => active_least α hk he (ht.trans hsub) h⟩
  · rintro ⟨hT, h, hmin⟩
    obtain ⟨U, hU, _, hu⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ T) hT (by rw [Finset.card_univ]; omega)
    let S : Mask I e := ⟨U, hu⟩
    have hs : X ≤ columns α k S := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := h z hz
      exact in_columns α S x (fun i hi => hx i fun h' => hi (hU h'))
    have hle : active α X S ⊆ T := active_least α hk he hU h
    exact ⟨S, hs, Finset.Subset.antisymm hle (hmin _ hle (active_spans α hk he hs))⟩

variable [Finite K]

/-- Exact syndrome realization at a fixed width. This does not require enough
field elements to separate a list by a single scalar syndrome. -/
theorem lambda_exceeds_iff_realized (hk : k ≤ Fintype.card I)
    (he : e < Fintype.card I - k) :
    (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin m) (code α k : Set (I → K)))
      (1 - ((Fintype.card I - e : ℕ) : ℝ) / Fintype.card I) ↔
    Realized (columns α k) (liftOn α k) (B + 1) m (I := Mask I e) := by
  rw [lambda_exceeds_iff_errors _ _ _ _ (by omega) (by omega)]
  constructor
  · rintro ⟨S, x, hs, hx, hsyn, hinj⟩
    let t : Fin (B + 1) → Mask I e := fun i => ⟨S i, hs i⟩
    let z := fun j => (code α k).mkQ (x 0 j)
    have hl (i j) : liftOn α k (t i) (z j) = x i j := by
      dsimp only [z]
      rw [hsyn 0 i j]
      exact lift_check α hk he.le _ _ (hx i j)
    refine ⟨z, t, ?_, ?_⟩
    · intro i j
      dsimp only [z]
      rw [hsyn 0 i j]
      exact in_columns α _ _ (hx i j)
    · intro i j hij
      by_contra! ha
      exact hij (hinj (funext fun b => (hl i b).symm.trans ((ha b).trans (hl j b))))
  · rintro ⟨z, t, hz, hinj⟩
    refine ⟨fun i => (t i).val, fun i j => liftOn α k (t i) (z j), fun i => (t i).property,
      fun i j => lift_off α _ _, ?_, ?_⟩
    · exact fun i i' j => (check_lift α hk he.le _ (hz i j)).trans
        (check_lift α hk he.le _ (hz i' j)).symm
    · intro i j hij
      by_contra hne
      obtain ⟨b, hb⟩ := hinj i j hne
      exact hb (congrFun hij b)

/-- A short intersection with distinct lifts characterizes overflow under either
of the two field size hypotheses. -/
theorem lambda_exceeds_iff_witness (hk : k ≤ Fintype.card I)
    (he : e < Fintype.card I - k) (hm : 0 < m) (hB : 0 < B)
    (hq : (B + 1).choose 2 ≤ Nat.card K ∨ (B + 1) * e ≤ Nat.card K) :
    (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin m) (code α k : Set (I → K)))
      (1 - ((Fintype.card I - e : ℕ) : ℝ) / Fintype.card I) ↔
    Witness (columns α k) (liftOn α k) (B + 1) e (I := Mask I e) := by
  rw [lambda_exceeds_iff_realized α hk he]
  constructor
  · exact fun h => h.witness (by omega) (columns_le α k) (columns_span α hk he.le)
  · intro hw
    rcases hq with hq | hq
    · exact hw.realized hm hq
    apply hw.realized_of_support hm hq Subtype.val (fun i => i.property.le)
    · exact fun i z _ a ha => by
        by_contra hn
        exact ha (lift_off α i z a hn)
    · intro i j z hi hj hij
      exact syndrome_injective α hk (j.property.trans_le he.le)
        (fun a ha => by by_contra hne; exact ha (hij a hne))
        (lift_off α j z) ((check_lift α hk he.le i hi).trans (check_lift α hk he.le j hj).symm)

/-- The rank search can count distinct restricted maps, without choosing labels
for the entire list. Because the intersection is nonzero, the number of cuts
is at most twice the error count plus one minus the redundancy. -/
theorem lambda_exceeds_iff_count (hk : k ≤ Fintype.card I)
    (he : e < Fintype.card I - k) (hm : 0 < m) (hB : 0 < B)
    (hq : (B + 1).choose 2 ≤ Nat.card K ∨ (B + 1) * e ≤ Nat.card K) :
    (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin m) (code α k : Set (I → K)))
      (1 - ((Fintype.card I - e : ℕ) : ℝ) / Fintype.card I) ↔
    ∃ (s : List (Mask I e)) (X : Submodule K ((I → K) ⧸ code α k)),
      cut (columns α k) ⊤ s = X ∧ X ≠ ⊥ ∧
      s.length + finrank K X + (Fintype.card I - k) ≤ 2 * e + 2 ∧
      B + 1 ≤ liftCount (columns α k) (liftOn α k) X (I := Mask I e) := by
  rw [lambda_exceeds_iff_witness α hk he hm hB hq, witness_iff_count, syndrome_finrank α hk]

/-- At the designated length the active-coordinate bound works for arbitrarily
large finite fields, including extension fields and all positive widths. -/
theorem production (hn : Fintype.card I = 2 ^ 30) (he : e < 2 ^ 30 - k)
    (hm : 0 < m) (hq : 2 ^ 128 ≤ Nat.card K) :
    ((Nat.card K / 2 ^ 128 : ℕ) : ℕ∞) <
      Lambda (interleavedCodeSet (κ := Fin m) (code α k : Set (I → K)))
        (1 - ((2 ^ 30 - e : ℕ) : ℝ) / (2 ^ 30 : ℝ)) ↔
    ∃ (s : List (Mask I e)) (X : Submodule K ((I → K) ⧸ code α k)),
      cut (columns α k) ⊤ s = X ∧ X ≠ ⊥ ∧
      s.length + finrank K X + (2 ^ 30 - k) ≤ 2 * e + 2 ∧
      Nat.card K / 2 ^ 128 + 1 ≤ (minimalSupports α e X).ncard := by
  have hs : (Nat.card K / 2 ^ 128 + 1) * e ≤ Nat.card K := by
    have h := Nat.mul_le_mul_left (Nat.card K / 2 ^ 128 + 1)
      (show e ≤ 2 ^ 30 by omega)
    omega
  have hk : k ≤ Fintype.card I := by omega
  have he' : e < Fintype.card I - k := by rwa [hn]
  have hc := liftCount_eq_minimal α hk he'.le
  have h := lambda_exceeds_iff_count α (B := Nat.card K / 2 ^ 128)
    hk he' hm (by omega) (Or.inr hs)
  simpa only [hc, hn, Nat.cast_pow, Nat.cast_ofNat] using h

#print axioms liftCount_eq_minimal
#print axioms columns_span
#print axioms lambda_exceeds_iff_realized
#print axioms lambda_exceeds_iff_witness
#print axioms lambda_exceeds_iff_count
#print axioms production

end ProximityGap.SyndromeDepth
