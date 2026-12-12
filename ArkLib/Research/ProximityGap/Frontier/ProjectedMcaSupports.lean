/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FourRateSmoothMca128

/-! # Detecting an MCA overrun without assigning scalar labels

Work in the syndrome space, or directly in the space of rows. Each allowed error
support gives a subspace of attainable vectors. Project along one bad vector and
test the remaining supports for pairwise distinct linear functionals on their
common projection. See `docs/research/proximity-gap/mca-projected-supports.md`.
-/

set_option autoImplicit false
namespace ProximityGap.ProjectedMcaSupports
open Finset
variable {F V ι : Type} [Field F] [AddCommGroup V] [Module F V]

private theorem unique_offset {W : Submodule F V} {x v : V} (hv : v ∉ W)
    {a b : F} (ha : x + a • v ∈ W) (hb : x + b • v ∈ W) : a = b := by
  by_contra hn
  have h : (a-b) • v ∈ W := by
    rw [sub_smul, ← add_sub_add_left_eq_sub (a • v) (b • v) x]
    exact W.sub_mem ha hb
  exact hv (by simpa [inv_smul_smul₀ (sub_ne_zero.mpr hn)] using W.smul_mem (a-b)⁻¹ h)

/-- The inverse image in the original space of the projection of a support along `v`. -/
def projected (W : Submodule F V) (v : V) : Submodule F V where
  carrier := {x | ∃ a : F, x + a • v ∈ W}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b, ?_⟩
    rw [add_smul, add_add_add_comm]
    exact W.add_mem ha hb
  smul_mem' := by
    rintro c x ⟨a,ha⟩
    refine ⟨c*a, ?_⟩
    rw [mul_smul, ← smul_add]
    exact W.smul_mem c ha

/-- Changing the projecting vector by an element of the support space
does not change the projection. -/
theorem projected_sub {W : Submodule F V} (v : V) {c : V} (hc : c ∈ W) :
    projected W (v - c) = projected W v := by
  ext x
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    rw [smul_sub, ← add_sub_assoc] at ha
    simpa using W.add_mem ha (W.smul_mem a hc)
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    rw [smul_sub, ← add_sub_assoc]
    exact W.sub_mem ha (W.smul_mem a hc)

/-- An affine hit on a support where the pair is not jointly explainable. -/
def hit (W : ι → Submodule F V) (a b : V) (z : F) : Prop :=
  ∃ i, a + z • b ∈ W i ∧ b ∉ W i

/-- One marked hit and `B` additional distinct hits. -/
def overrun (W : ι → Submodule F V) (B : ℕ) : Prop :=
  ∃ (a b : V) (z : F) (g : Fin B → F),
    hit W a b z ∧ Function.Injective g ∧ ∀ i, g i ≠ z ∧ hit W a b (g i)

/-- A test using one vector, one anchor support and ranks of projected subspaces.
The common space `X` may be taken to be the intersection of the projections. -/
def test (W : ι → Submodule F V) (B : ℕ) : Prop :=
  ∃ (s : ι) (v : V) (f : Fin B → ι) (X : Submodule F V),
    v ∈ W s ∧ ¬ X ≤ W s ∧ (∀ i, v ∉ W (f i)) ∧
    (∀ i, X ≤ projected (W (f i)) v) ∧
    ∀ i j, i ≠ j → ¬ X ≤ projected (W (f i) ⊓ W (f j)) v

/-- The direction of any one of the affine hits gives a projected subspace test. -/
theorem necessary (W : ι → Submodule F V) (B : ℕ) (h : overrun W B) : test W B := by
  classical
  obtain ⟨a,b,z,g,⟨s,hz,hs⟩,hin,hg⟩ := h
  let v := a + z • b
  have data (i : Fin B) : ∃ t, v ∉ W t ∧ b + (g i-z)⁻¹ • v ∈ W t := by
    obtain ⟨hne,t,ht,hb⟩ := hg i
    have hdiff := sub_ne_zero.mpr hne
    refine ⟨t,fun hv => hne (unique_offset hb ht hv),?_⟩
    have eq : b + (g i-z)⁻¹ • v = (g i-z)⁻¹ • (a + g i • b) := by
      apply (smul_right_injective _ hdiff)
      dsimp only
      rw [smul_add, smul_inv_smul₀ hdiff, smul_inv_smul₀ hdiff]
      unfold v
      module
    rw [eq]
    exact (W t).smul_mem _ ht
  choose f hf hmem using data
  let X := ⨅ i, projected (W (f i)) v
  have hx : b ∈ X := (Submodule.mem_iInf _).mpr fun i => ⟨_, hmem i⟩
  refine ⟨s,v,f,X,hz,fun hle => hs (hle hx),hf,fun i => iInf_le _ i,?_⟩
  intro i j hij hle
  obtain ⟨c,hi,hj⟩ := hle hx
  have he := (unique_offset (hf i) (hmem i) hi).trans
    (unique_offset (hf j) hj (hmem j))
  exact hij (hin (sub_left_inj.mp (inv_injective he)))

variable [Fintype F]

omit [Field F] in
open Classical in
private theorem outside_image {α : Type} (T : Finset α) (f : α → F)
    (ht : T.card < Fintype.card F) : ∃ a : F, a ∉ T.image f := by
  classical
  by_contra! h
  have hc := card_le_card (show univ ⊆ T.image f from fun x _ => h x)
  rw [card_univ] at hc
  exact ht.not_ge (hc.trans card_image_le)

private theorem avoid {α : Type} (T : Finset α) (X : Submodule F V)
    (U : α → Submodule F V) (hu : ∀ i, ¬ X ≤ U i)
    (ht : T.card < Fintype.card F) : ∃ x ∈ X, ∀ i ∈ T, x ∉ U i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, X.zero_mem, by simp⟩
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi] at ht
    obtain ⟨x,hx,ho⟩ := ih (by omega)
    by_cases he : x ∈ U i
    · obtain ⟨y,hy,hn⟩ := Set.not_subset.mp (show ¬ (X : Set V) ⊆ U i from hu i)
      have bad (j : α) : ∃ c : F, ∀ a : F, j ∈ T → y + a • x ∈ U j → a = c := by
        by_cases h : ∃ a : F, y + a • x ∈ U j
        · obtain ⟨c,hc⟩ := h
          exact ⟨c,fun _ hj ha => unique_offset (ho j hj) ha hc⟩
        · exact ⟨0,fun a _ ha => (h ⟨a,ha⟩).elim⟩
      choose f hf using bad
      obtain ⟨a,ha⟩ := outside_image T f (by omega)
      refine ⟨y + a • x,X.add_mem hy (X.smul_mem _ hx),?_⟩
      intro j hj hw
      rcases mem_insert.mp hj with rfl | hj
      · exact hn (by simpa using (U j).sub_mem hw ((U j).smul_mem a he))
      exact ha (mem_image.mpr ⟨j,hj,(hf j a hj hw).symm⟩)
    · exact ⟨x,hx,by simpa [he] using ho⟩

/-- The field-size condition pays for the forbidden pair coincidences.
The diagonal entries forbid joint explanation at the distinguished point. -/
theorem sufficient (W : ι → Submodule F V) (B : ℕ) (hb : 0 < B)
    (hq : B * B < Fintype.card F) (h : test W B) : overrun W B := by
  classical
  obtain ⟨s,v,f,X,hs,hX,hv,hproj,hpair⟩ := h
  let U (ij : Fin B × Fin B) := if ij.1 = ij.2 then W s else
    projected (W (f ij.1) ⊓ W (f ij.2)) v
  have hu : ∀ ij, ¬ X ≤ U ij := by
    intro ij
    dsimp [U]
    split
    · exact hX
    · rename_i hn
      exact hpair _ _ hn
  obtain ⟨x,hx,ho⟩ := avoid univ X U hu (by simp [hq])
  let i₀ : Fin B := ⟨0,hb⟩
  have hxs : x ∉ W s := by simpa [U] using ho (i₀,i₀) (mem_univ _)
  have hex (i : Fin B) : ∃ c : F, x + c • v ∈ W (f i) := hproj i hx
  choose c hc using hex
  have hin : Function.Injective c := by
    intro i j he
    by_contra hn
    have hx' : x ∉ projected (W (f i) ⊓ W (f j)) v := by
      simpa [U,hn] using ho (i,j) (mem_univ _)
    exact hx' ⟨c i,hc i,by rw [he]; exact hc j⟩
  have hB : B < Fintype.card F := (Nat.le_mul_of_pos_right B hb).trans_lt hq
  obtain ⟨t,ht⟩ := outside_image univ c (by simpa using hB)
  have hne (i : Fin B) : c i - t ≠ 0 := sub_ne_zero.mpr fun h =>
    ht (mem_image.mpr ⟨i,mem_univ _,h⟩)
  refine ⟨v,x+t • v,0,fun i => (c i-t)⁻¹,⟨s,by simpa using hs,?_⟩,?_,?_⟩
  · intro h
    exact hxs (by simpa using (W s).sub_mem h ((W s).smul_mem t hs))
  · intro i j hij
    exact hin (sub_left_inj.mp (inv_injective hij))
  · intro i
    refine ⟨inv_ne_zero (hne i),f i,?_,fun ht' => hne i
      (sub_eq_zero.mpr (unique_offset (hv i) (hc i) ht'))⟩
    have he : v + (c i-t)⁻¹ • (x + t • v) = (c i-t)⁻¹ • (x + c i • v) := by
      apply smul_right_injective _ (hne i)
      dsimp only
      rw [smul_add, smul_inv_smul₀ (hne i), smul_inv_smul₀ (hne i)]
      module
    rw [he]
    exact (W (f i)).smul_mem _ (hc i)

/-- A test with no choice of bad scalars, valid for every nonzero 128-bit budget
in fields of order strictly below `2 ^ 256`. -/
theorem prize_iff (W : ι → Submodule F V) (hl : 2 ^ 128 ≤ Fintype.card F)
    (hu : Fintype.card F < 2 ^ 256) :
    overrun W (Fintype.card F / 2 ^ 128) ↔ test W (Fintype.card F / 2 ^ 128) := by
  let B := Fintype.card F / 2 ^ 128
  have hb : 0 < B := Nat.div_pos hl (by decide)
  have hB : B < 2 ^ 128 := by dsimp [B]; omega
  have hsq := (Nat.mul_lt_mul_of_pos_left hB hb).trans_le (Nat.div_mul_le_self _ _)
  exact ⟨necessary W B,sufficient W B hb hsq⟩

#print axioms necessary
#print axioms sufficient
#print axioms prize_iff
end ProximityGap.ProjectedMcaSupports

namespace ProximityGap.ProjectedMcaSupports
open Finset Code
open scoped NNReal ENNReal

variable {F I : Type} [Field F] [Fintype I]

/-- Rows admitting one codeword explanation on a specified set. This is the
inverse image of the corresponding error space under the syndrome quotient. -/
def explained (C : Submodule F (I → F)) (S : Finset I) : Submodule F (I → F) where
  carrier := {u | ∃ c ∈ C, ∀ i ∈ S, c i = u i}
  zero_mem' := ⟨0,C.zero_mem,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨c,hc,he⟩ ⟨d,hd,hf⟩
    exact ⟨c+d,C.add_mem hc hd,fun i hi => by simp [he i hi, hf i hi]⟩
  smul_mem' := by
    rintro r x ⟨c,hc,he⟩
    exact ⟨r • c,C.smul_mem r hc,fun i hi => by simp [he i hi]⟩

/-- The allowed supports keep the closed-ball convention of `mcaEvent`. -/
abbrev spaces (C : Submodule F (I → F)) (δ : ℝ≥0)
    (S : {S : Finset I // (1 - δ) * (Fintype.card I : ℝ≥0) ≤ (S.card : ℝ≥0)}) :=
  explained C S.val

/-- It suffices to guess entries of the vector outside one agreement set.
Every remaining operation on the row spaces is an inclusion or an intersection. -/
def sparseTest (C : Submodule F (I → F)) (δ : ℝ≥0) (B : ℕ) : Prop :=
  let J := {S : Finset I // (1 - δ) * (Fintype.card I : ℝ≥0) ≤ (S.card : ℝ≥0)}
  let W := spaces C δ
  ∃ (s : J) (v : I → F) (f : Fin B → J) (X : Submodule F (I → F)),
    (∀ i ∈ s.val, v i = 0) ∧ ¬ X ≤ W s ∧ (∀ i, v ∉ W (f i)) ∧
    (∀ i, X ≤ projected (W (f i)) v) ∧
    ∀ i j, i ≠ j → ¬ X ≤ projected (W (f i) ⊓ W (f j)) v

/-- Removing one codeword from the anchor preserves every projection test. -/
theorem sparse_iff (C : Submodule F (I → F)) (δ : ℝ≥0) (B : ℕ) :
    test (spaces C δ) B ↔ sparseTest C δ B := by
  constructor
  · rintro ⟨s,v,f,X,⟨c,hc,he⟩,hx,hv,hp,hd⟩
    have hw (i : Fin B) : c ∈ spaces C δ (f i) := ⟨c,hc,fun _ _ => rfl⟩
    refine ⟨s,v-c,f,X,?_,hx,?_,?_,?_⟩
    · intro i hi
      simp [he i hi]
    · intro i hi
      exact hv i (by simpa using (spaces C δ (f i)).add_mem hi (hw i))
    · intro i
      rw [projected_sub v (hw i)]
      exact hp i
    · intro i j hij
      have h : c ∈ spaces C δ (f i) ⊓ spaces C δ (f j) := ⟨hw i,hw j⟩
      rw [projected_sub v h]
      exact hd i j hij
  · rintro ⟨s,v,f,X,hs,h⟩
    exact ⟨s,v,f,X,⟨0,C.zero_mem,fun i hi => (hs i hi).symm⟩,h⟩

/-- The folded hit and exclusion of the direction encode exactly the same-support test. -/
theorem hit_iff (C : Submodule F (I → F)) (δ : ℝ≥0) (a b : I → F) (z : F) :
    hit (spaces C δ) a b z ↔ mcaEvent (F := F) (C : Set (I → F)) δ a b z := by
  constructor
  · rintro ⟨⟨S,hS⟩,hfold,hd⟩
    refine ⟨S,hS,hfold,?_⟩
    rintro ⟨_,_,w,hw,h⟩
    exact hd ⟨w,hw,fun i hi => (h i hi).2⟩
  · rintro ⟨S,hS,⟨c,hc,he⟩,hbad⟩
    refine ⟨⟨S,hS⟩,⟨c,hc,he⟩,?_⟩
    rintro ⟨d,hd,hf⟩
    apply hbad
    refine ⟨c - z • d,C.sub_mem hc (C.smul_mem z hd),d,hd,?_⟩
    intro i hi
    exact ⟨by simp [he i hi,hf i hi],hf i hi⟩

variable [Fintype F]

open Classical in
private theorem count_iff (C : Submodule F (I → F)) (δ : ℝ≥0) (B : ℕ) :
    overrun (spaces C δ) B ↔ ∃ a b : I → F,
      B < (univ.filter (mcaEvent (F := F) (C : Set (I → F)) δ a b)).card := by
  classical
  constructor
  · rintro ⟨a,b,z,g,hz,hin,hg⟩
    refine ⟨a,b,?_⟩
    have hn : z ∉ univ.image g := by
      intro h
      obtain ⟨i,_,hi⟩ := mem_image.mp h
      exact (hg i).1 hi
    have hh : B < (insert z (univ.image g)).card := by
      rw [card_insert_of_notMem hn,card_image_of_injective _ hin,card_univ,Fintype.card_fin]
      omega
    apply hh.trans_le
    apply card_le_card
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,(hit_iff C δ a b y).mp ?_⟩
    rcases mem_insert.mp hy with rfl | hy
    · exact hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact (hg i).2
  · rintro ⟨a,b,h⟩
    let S := univ.filter (mcaEvent (F := F) (C : Set (I → F)) δ a b)
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < S.card from (Nat.zero_le _).trans_lt h)
    have hc : B ≤ (S.erase z).card := by
      rw [card_erase_of_mem hz]
      change B < S.card at h
      omega
    obtain ⟨U,hU,hu⟩ := exists_subset_card_eq hc
    let g := (Fintype.equivFinOfCardEq ((Fintype.card_coe U).trans hu)).symm
    refine ⟨a,b,z,fun i => g i,(hit_iff C δ a b z).mpr (mem_filter.mp hz).2,?_,?_⟩
    · exact Subtype.val_injective.comp g.injective
    intro i
    obtain ⟨hne,hmem⟩ := mem_erase.mp (hU (g i).property)
    exact ⟨hne,(hit_iff C δ a b _).mpr (mem_filter.mp hmem).2⟩

variable [Nonempty I]

/-- The exact sponsor tolerance for any scalar linear code in the stated field range.
The predicate on the right uses only subspaces, inclusions and a single vector. -/
theorem epsMCA_iff (C : Submodule F (I → F)) (δ : ℝ≥0)
    (hl : 2 ^ 128 ≤ Fintype.card F) (hu : Fintype.card F < 2 ^ 256) :
    epsMCA (F := F) (C : Set (I → F)) δ ≤ ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔
      ¬ test (spaces C δ) (Fintype.card F / 2 ^ 128) := by
  classical
  let B := Fintype.card F / 2 ^ 128
  rw [← prize_iff _ hl hu, count_iff]
  obtain ⟨lo,hi⟩ := FourRateSmoothMca128.prize_band (Fintype.card F) Fintype.card_pos
  constructor
  · rintro hs ⟨a,b,h⟩
    let G := univ.filter (mcaEvent (F := F) (C : Set (I → F)) δ a b)
    have bound := MCAWitnessSpread.epsMCA_ge_card_div_of_mcaEvent_set
      (C : Set (I → F)) δ ![a,b] G (fun _ hγ => (mem_filter.mp hγ).2)
    exact hi.not_ge ((ENNReal.div_le_div_right
      (by exact_mod_cast (show B + 1 ≤ G.card from h)) _).trans (bound.trans hs))
  · intro h
    refine le_trans (epsMCA_le_of_badCount_le (C : Set (I → F)) δ B ?_) lo
    exact fun u => le_of_not_gt fun hbad => h ⟨u 0,u 1,hbad⟩

/-- The 128-bit scalar MCA criterion with a single sparse input vector. -/
theorem epsMCA_iff_sparse (C : Submodule F (I → F)) (δ : ℝ≥0)
    (hl : 2 ^ 128 ≤ Fintype.card F) (hu : Fintype.card F < 2 ^ 256) :
    epsMCA (F := F) (C : Set (I → F)) δ ≤ ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔
      ¬ sparseTest C δ (Fintype.card F / 2 ^ 128) := by
  rw [epsMCA_iff C δ hl hu, sparse_iff]

#print axioms epsMCA_iff_sparse
#print axioms hit_iff
#print axioms epsMCA_iff
end ProximityGap.ProjectedMcaSupports
