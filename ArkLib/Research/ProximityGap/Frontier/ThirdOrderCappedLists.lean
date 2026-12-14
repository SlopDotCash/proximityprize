/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CappedPartitionSupport
import ArkLib.Research.ProximityGap.Frontier.ThirdOrderTieredLists

/-! # Order-three lists at length `2^30` on capped and truncated supports

`ThirdOrderTieredLists` certifies order-three partition profiles with the tiered charge: at most
`⌊W/3⌋` separant stages have order three. This file shrinks the support itself
(`CappedPartitionSupport`): it keeps the eligible exponents with `b₃ ≤ c` and total jet degree at
most `v`. Then

* at most `c` stages have order three (`close_list_le_tiered_of_top_le`), so the list charge is
  `tieredSum (2^30) A k k v c 3`;
* the origin rank is at most `capBlockBudget m W v c`: the block cover of
  `ThirdOrderOriginBlocks`, with the column side of each block restricted by `b₃ ≤ c` and the
  blocks with jet degree above `v` removed (`capped_origin_rank`);
* the support has at least `capSourceBudget D L W v c` exponents (`capped_source_card_lower`).

With `c` three to eleven below `⌊W/3⌋` and `v` one to four below the natural jet cap
`⌊(mA-1)/D⌋` (`strict`, `strict246`), the order-three charge drops by more than the support
loses. The certified radii rise at all four rates and both budgets.

The counts are replayed in the kernel through `fastBelow3`. A capped count is a difference of two
uncapped counts (`countBelow3_split`), and `countBelow3_eq_fastX` extends the replay of the
closed form to `t ≤ 320`, `l < 216`.

## Main statements

* `card_capSlice3`, `countBelow3_split`: capped triple counts.
* `capped_origin_rank`, `capped_source_card_lower`: the rank and support bounds.
* `CapSound.scalar`, `CapSound.all_width`: a capped profile whose rank, source and tiered-charge
  conditions hold for `B` bounds every list at radius `1 - A/2^30` by `B`, over every field of
  characteristic `0` or at least `2^30` and every injective domain of size `2^30`, and over every
  prime field at every interleaving width.
* `bls_production`: for every prime `p` at least the BLS12-381 scalar prime, every injective
  domain of size `2^30` and every width, the lists are at most `⌊p/2^128⌋` at
  344,324,636 / 590,526,857 / 753,349,117 / 859,955,369 errors (`bls_errors`).
* `production_budget`: the same for every prime `p ≥ 2^255` at
  344,383,241 / 590,607,528 / 753,414,014 / 860,010,727 errors (`errors`).
* `gain`: the gains over `ThirdOrderTieredLists`, 131,507 / 179,375 / 347,271 / 452,044 (BLS) and
  138,756 / 174,030 / 334,753 / 443,246 (`2^127`) errors.
* `production246`: for every prime `p ≥ 2^246`, at rate `1/16`, the lists are at most
  `⌊p/2^128⌋` at 853,449,477 errors (`errors246`, budget `2^118`). This is 667,354 errors above
  `SecondOrderSponsorLists` at that rate.
-/

namespace ProximityGap.ThirdOrderCappedLists

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset
open PartitionOriginCertificate ThirdOrderOriginBlocks SecondOrderBlockCounts
open ThirdOrderAllWidthLists TieredSeparantLists CappedPartitionSupport

/-! ### Capped triples -/

/-- The triples of weights `1, 2, 3` with sum at most `t`, weight in `[lo, hi)` and weight-three
exponent at most `c`. -/
abbrev CapSlice3 (t lo hi c : ℕ) :=
  {q : ℕ × ℕ × ℕ // q.1 + q.2.1 + q.2.2 ≤ t ∧ lo ≤ q.1 + 2*q.2.1 + 3*q.2.2 ∧
    q.1 + 2*q.2.1 + 3*q.2.2 < hi ∧ q.2.2 ≤ c}

/-- Split a capped triple slice by its exponent of weight three. -/
def capSlice3Equiv (t lo hi c : ℕ) :
    CapSlice3 t lo hi c ≃
      Σ b : Fin (min t c + 1), Slice (t-b.val) (lo-3*b.val) (hi-3*b.val) where
  toFun q :=
    ⟨⟨q.val.2.2, by have := q.property; omega⟩,
      ⟨(q.val.1, q.val.2.1), by have := q.property; dsimp only; omega⟩⟩
  invFun s :=
    ⟨(s.2.val.1, s.2.val.2, s.1.val), by
      have h₁ := s.2.property
      have h₂ := s.1.isLt
      dsimp only at h₁ ⊢
      omega⟩
  left_inv q := rfl
  right_inv s := rfl

instance (t lo hi c : ℕ) : Fintype (CapSlice3 t lo hi c) :=
  Fintype.ofEquiv _ (capSlice3Equiv t lo hi c).symm

/-- The number of triples of sum at most `t`, weight below `l` and weight-three exponent at
most `c`. -/
def capBelow3 (t l c : ℕ) : ℕ :=
  ∑ b ∈ range (min t c + 1), countBelow (t-b) (l-3*b)

theorem capBelow3_zero (t c : ℕ) : capBelow3 t 0 c = 0 := by
  simp [capBelow3, countBelow_zero]

/-- Exact cardinality of a capped triple slice. -/
theorem card_capSlice3 (t lo hi c : ℕ) :
    Fintype.card (CapSlice3 t lo hi c) = capBelow3 t hi c - capBelow3 t lo c := by
  rw [Fintype.card_congr (capSlice3Equiv t lo hi c), Fintype.card_sigma]
  simp only [card_slice]
  rw [Fin.sum_univ_eq_sum_range
    (fun b => countBelow (t-b) (hi-3*b) - countBelow (t-b) (lo-3*b)) (min t c + 1)]
  unfold capBelow3
  by_cases h : lo ≤ hi
  · exact sum_tsub_distrib _ fun b _ => countBelow_mono _ (by omega)
  · have hz : ∀ b ∈ range (min t c + 1),
        countBelow (t-b) (hi-3*b) - countBelow (t-b) (lo-3*b) = 0 :=
      fun b _ => Nat.sub_eq_zero_of_le (countBelow_mono _ (by omega))
    rw [sum_eq_zero hz]
    exact (Nat.sub_eq_zero_of_le (sum_le_sum fun b _ => countBelow_mono _ (by omega))).symm

/-- Without an effective cap the capped count is the full count. -/
theorem capBelow3_of_le {t c : ℕ} (h : t ≤ c) (l : ℕ) : capBelow3 t l c = countBelow3 t l := by
  unfold capBelow3 countBelow3
  rw [min_eq_left h]

/-- The triples with weight-three exponent above `c` are a shifted copy of all triples of sum at
most `t - (c+1)`. -/
theorem countBelow3_split {t c : ℕ} (h : c < t) (l : ℕ) :
    countBelow3 t l = capBelow3 t l c + countBelow3 (t-(c+1)) (l-3*(c+1)) := by
  unfold capBelow3 countBelow3
  rw [min_eq_right h.le]
  obtain ⟨s, rfl⟩ : ∃ s, t = c + 1 + s := ⟨t - (c+1), by omega⟩
  rw [show c + 1 + s + 1 = (c + 1) + (s + 1) by ring, Finset.sum_range_add,
    show c + 1 + s - (c + 1) = s by omega]
  congr 1
  apply sum_congr rfl
  intro x _
  congr 1 <;> omega

/-! ### The closed form on `t ≤ 320`, `l < 216` -/

/-- The recurrence check of `ThirdOrderTieredLists.rowCheck'` on the weights `200 ≤ l < 216`. -/
def rowHi (t : ℕ) : Bool :=
  allFrom (fun l => fastBelow3 (t+1) l == countBelow (t+1) l + fastBelow3 t (l-3)) 200 16

/-- The recurrence check on all weights `l < 216`. -/
def rowAll (t : ℕ) : Bool :=
  allFrom (fun l => fastBelow3 (t+1) l == countBelow (t+1) l + fastBelow3 t (l-3)) 0 216

theorem base_hi : allFrom (fun l => fastBelow3 0 l == countBelow 0 l) 200 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem rows_hi₀ : allFrom rowHi 0 100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows_hi₁ : allFrom rowHi 100 100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows_hi₂ : allFrom rowHi 200 100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows_all : allFrom rowAll 300 20 = true := by decide +kernel

theorem rowHi_ok {t : ℕ} (ht : t < 300) : rowHi t = true := by
  rcases (show t < 100 ∨ (100 ≤ t ∧ t < 200) ∨ (200 ≤ t ∧ t < 300) by omega) with h|h|h
  · exact allFrom_spec rows_hi₀ t (Nat.zero_le _) (by omega)
  · exact allFrom_spec rows_hi₁ t h.1 (by omega)
  · exact allFrom_spec rows_hi₂ t h.1 (by omega)

theorem rowAll_ok {t : ℕ} (h₁ : 300 ≤ t) (h₂ : t < 320) : rowAll t = true :=
  allFrom_spec rows_all t h₁ (by omega)

/-- On `t ≤ 320`, `l < 216` the closed form is the literal count. -/
theorem countBelow3_eq_fastX : ∀ t ≤ 320, ∀ l < 216, countBelow3 t l = fastBelow3 t l := by
  intro t
  induction t with
  | zero =>
    intro _ l hl
    rw [countBelow3_zero_left]
    rcases Nat.lt_or_ge l 200 with h | h
    · exact (beq_iff_eq.mp (allFrom_spec ThirdOrderTieredLists.base_check' l (Nat.zero_le _)
        (by omega))).symm
    · exact (beq_iff_eq.mp (allFrom_spec base_hi l h (by omega))).symm
  | succ t ih =>
    intro ht l hl
    rw [countBelow3_succ, ih (by omega) (l-3) (by omega)]
    have hrow : (fastBelow3 (t+1) l == countBelow (t+1) l + fastBelow3 t (l-3)) = true := by
      rcases Nat.lt_or_ge t 300 with h | h
      · rcases Nat.lt_or_ge l 200 with h' | h'
        · exact allFrom_spec (ThirdOrderTieredLists.rowCheck'_ok h) l (Nat.zero_le _)
            (by omega)
        · exact allFrom_spec (rowHi_ok h) l h' (by omega)
      · exact allFrom_spec (rowAll_ok h (by omega)) l (Nat.zero_le _) (by omega)
    exact (beq_iff_eq.mp hrow).symm

/-- The capped count through the closed form. -/
def fastCap3 (t l c : ℕ) : ℕ :=
  if c < t then fastBelow3 t l - fastBelow3 (t-(c+1)) (l-3*(c+1)) else fastBelow3 t l

theorem capBelow3_eq_fast {t l : ℕ} (c : ℕ) (ht : t ≤ 320) (hl : l < 216) :
    capBelow3 t l c = fastCap3 t l c := by
  unfold fastCap3
  split_ifs with h
  · have hs := countBelow3_split h l
    rw [← countBelow3_eq_fastX t ht l hl,
      ← countBelow3_eq_fastX (t-(c+1)) (by omega) (l-3*(c+1)) (by omega)]
    omega
  · rw [capBelow3_of_le (by omega), countBelow3_eq_fastX t ht l hl]

/-! ### The capped block cover -/

noncomputable section

private theorem encoded_cover {I J K F : Type*} [Fintype J] [Field F]
    (M : Matrix I J F) (G : Finset K) (R : K → Set I) (C : K → Set J)
    (RR CC : K → Type*) [∀ k, Fintype (RR k)] [∀ k, Fintype (CC k)]
    (ri : ∀ k, R k ↪ RR k) (ci : ∀ k, C k ↪ CC k)
    (cover : ∀ i j, M i j ≠ 0 → ∃ k ∈ G, i ∈ R k ∧ j ∈ C k) :
    M.rank ≤ ∑ k ∈ G, min (Fintype.card (RR k)) (Fintype.card (CC k)) := by
  classical
  let (k : K) : Fintype (R k) := Fintype.ofInjective (ri k) (ri k).injective
  let (k : K) : Fintype (C k) := Fintype.ofInjective (ci k) (ci k).injective
  let rows (k : K) := (Set.toFinite (R k)).toFinset
  let cols (k : K) := (Set.toFinite (C k)).toFinset
  apply (HigherJetBigrading.rank_le_sum_min M G rows cols ?_).trans
  · apply sum_le_sum
    intro k _
    apply min_le_min
    · simpa only [rows, Set.Finite.card_toFinset] using Fintype.card_le_of_injective _ (ri k).injective
    · simpa only [cols, Set.Finite.card_toFinset] using Fintype.card_le_of_injective _ (ci k).injective
  · intro i j h
    simpa [rows,cols] using cover i j h

private abbrev JT := JetVariable 3 →₀ ℕ
private abbrev LT := LocalVariable 3 →₀ ℕ

private def col0 (j : JT) : ℕ := j (some 0)
private def col1 (j : JT) : ℕ := j (some 1)
private def col2 (j : JT) : ℕ := j (some 2)
private def col3 (j : JT) : ℕ := j (some 3)
private def deriv (j : JT) := col1 j + 2*col2 j + 3*col3 j
private def total (j : JT) := col0 j + col1 j + col2 j + col3 j
private def err (i : LT) := i (localE 3)
private def first (i : LT) := i (localY 0)
private def second (i : LT) := i (localY 1)
private def third (i : LT) := i (localY 2)
private def jet (i : LT) := err i + first i + second i + third i
private def response (i : LT) := second i + 2*third i + 3*err i

private theorem total_eq (j : JT) : totalJetDegree j = total j := by
  rw [totalJetDegree_eq_sum, Fin.sum_univ_four]
  rfl

private theorem deriv_eq (j : JT) : fullDerivativeJetWeight j = deriv j := by
  simp [fullDerivativeJetWeight, jetDerivativeWeight, Finsupp.weight_eq_sum, Fintype.sum_option,
    Fin.sum_univ_succ, deriv,col1,col2,col3,Nat.mul_comm,Nat.add_assoc]

private theorem col3_eq (j : JT) : j (some (Fin.last 3)) = col3 j := rfl

private theorem source_ext {i j : JT} (hx : i none = j none) (h0 : col0 i = col0 j)
    (h1 : col1 i = col1 j) (h2 : col2 i = col2 j) (h3 : col3 i = col3 j) : i=j := by
  ext v
  rcases v with _|v
  · exact hx
  · fin_cases v <;> assumption

private theorem target_ext {i j : LT} (hx : i (localT 3) = j (localT 3))
    (h0 : err i = err j) (h1 : first i = first j) (h2 : second i = second j)
    (h3 : third i = third j) : i=j := by
  ext v
  rcases v with _|_|v
  · exact hx
  · exact h0
  · fin_cases v <;> assumption

private theorem active {F : Type} [Field F] {D W m c v : ℕ} {L : ℝ} (hD : 0 < D)
    (i : LowContactIndex 3 m) (j : ↥(cappedExponents D 3 W L c v hD))
    (nz : cappedMatrix m hD c v (0 : F) 0 i j ≠ 0) :
    jet i.val = total j.val ∧
      localContactOrder 3 i.val + deriv j.val = j.val none + total j.val + response i.val := by
  let s := SourceColumn.ofExponent j.val
  have hn : (localConstraintAt m (0:F) 0 (sourceMonomial s.x s.y₀ s.higher)).coeff i.val ≠ 0 := by
    rw [← SourceColumn.polynomial_eq_sourceMonomial, localConstraintAt, LinearMap.comp_apply,
      coeff_projectLowContact, ite_eq_left i.property]
    exact nz
  obtain ⟨h₁,h₂⟩ := HigherJetBigrading.nonzero_labels (by decide : 0<3) _ _ _ _ hn
  simp only [Finsupp.weight_eq_sum,Fintype.sum_option,Fin.sum_univ_three] at h₁ h₂
  simp [s,SourceColumn.ofExponent, localJetDegreeWeight,HigherJetBigrading.targetWeight,
    jet,total,col0,col1,col2,col3,err,first,second,third,localE,localAux,localY,
    Nat.add_assoc] at h₁ h₂ ⊢
  rw [localContactOrder_eq]
  simp only [deriv,response,col1,col2,col3,second,third,err,localT,localE,localAux,localY]
  constructor <;> omega

private def rowSet (m W t z : ℕ) : Set (LowContactIndex 3 m) :=
  {i | jet i.val = t ∧ localContactOrder 3 i.val + W = z+t+response i.val}

private def columnSet {D W c v : ℕ} {L : ℝ} (hD : 0<D) (t z : ℕ) :
    Set ↥(cappedExponents D 3 W L c v hD) :=
  {j | total j.val = t ∧ j.val none + W = z+deriv j.val}

private def rowEncoding (m W t z : ℕ) :
    rowSet m W t z ↪ Slice3 t (W-(z+t)) (W+m-(z+t)) where
  toFun i :=
    ⟨(second i.val.val, third i.val.val, err i.val.val), by
      have ht := i.property.1
      have hz := i.property.2
      have hl := i.val.property
      dsimp [jet,response] at ht hz
      dsimp only
      omega⟩
  inj' := by
    intro i j he
    have h1 := congrArg (fun q => q.val.1) he
    have h2 := congrArg (fun q => q.val.2.1) he
    have h3 := congrArg (fun q => q.val.2.2) he
    dsimp at h1 h2 h3
    apply Subtype.ext
    apply Subtype.ext
    have it := i.property.1
    have jt := j.property.1
    have iz := i.property.2
    have jz := j.property.2
    dsimp [jet,response] at it jt iz jz
    rw [localContactOrder_eq] at iz jz
    change _ + 3*err _ + _ = _ at iz jz
    exact target_ext (by omega) h3 (by omega) h1 h2

private def columnEncoding {D W c v : ℕ} {L : ℝ} (hD : 0<D) (t z : ℕ) :
    columnSet (W := W) (c := c) (v := v) (L := L) hD t z ↪ CapSlice3 t (W-z) (W+1) c where
  toFun j :=
    ⟨(col1 j.val.val, col2 j.val.val, col3 j.val.val), by
      have ht := j.property.1
      have hz := j.property.2
      have hel := mem_cappedExponents.mp j.val.property
      have hl := hel.1.1
      have hc := hel.2.1
      rw [deriv_eq] at hl
      rw [col3_eq] at hc
      dsimp [total,deriv] at ht hz hl
      dsimp only
      omega⟩
  inj' := by
    intro i j he
    have h1 := congrArg (fun q => q.val.1) he
    have h2 := congrArg (fun q => q.val.2.1) he
    have h3 := congrArg (fun q => q.val.2.2) he
    dsimp at h1 h2 h3
    apply Subtype.ext
    apply Subtype.ext
    have it := i.property.1
    have jt := j.property.1
    have iz := i.property.2
    have jz := j.property.2
    dsimp [total,deriv] at it jt iz jz
    exact source_ext (by omega) (by omega) h1 h2 h3

/-- The order-three block budget with the column side capped by `b₃ ≤ c`, over the jet degrees
`t ≤ v`. -/
def capBlockBudget (m W v c : ℕ) : ℕ :=
  ∑ t ∈ range (v+1), ∑ z ∈ range (W+m),
    min (countBelow3 t (W+m-(z+t)) - countBelow3 t (W-(z+t)))
      (capBelow3 t (W+1) c - capBelow3 t (W-z) c)

/-- Over every field, the capped origin matrix has rank at most `capBlockBudget m W v c`. -/
theorem capped_origin_rank {F : Type} [Field F] {D W m c v : ℕ} {L : ℝ} (hD : 0 < D) :
    (cappedMatrix (d := 3) (W := W) (L := L) m hD c v (0:F) 0).rank ≤
      capBlockBudget m W v c := by
  let G := range (v+1) ×ˢ range (W+m)
  apply (encoded_cover _ G (fun k => rowSet m W k.1 k.2) (fun k => columnSet hD k.1 k.2)
    _ _ (fun k => rowEncoding m W k.1 k.2) (fun k => columnEncoding hD k.1 k.2) ?_).trans
  · simp [G,capBlockBudget,Finset.sum_product,card_slice3,card_capSlice3]
  · intro i j nz
    obtain ⟨ht,hz⟩ := active hD i j nz
    let t := total j.val
    let z := j.val none + W - deriv j.val
    have hel := mem_cappedExponents.mp j.property
    have hj := hel.1.1
    rw [deriv_eq] at hj
    have ht' := hel.2.2
    rw [total_eq] at ht'
    have hm := i.property
    refine ⟨(t,z), ?_, ?_, ?_⟩
    · simp only [G,mem_product,mem_range,t,z]; omega
    · change jet i.val = t ∧ _
      exact ⟨ht,by dsimp [z,t]; omega⟩
    · exact ⟨rfl,by dsimp [z]; omega⟩

/-! ### The capped source support -/

private def makeExponent (x a b c e : ℕ) : JT :=
  Finsupp.equivFunOnFinite.symm fun
  | none => x
  | some i => ![a,b,c,e] i

/-- Capped source columns counted by total degree and capped three-derivative partition. -/
def capSourceBudget (D L W v c : ℕ) : ℕ :=
  ∑ t ∈ range (v+1), capBelow3 t (W+1) c * (L-D*t)

private abbrev SourceSlots (D L W v c : ℕ) :=
  Σ t : Fin (v+1), CapSlice3 t.val 0 (W+1) c × Fin (L-D*t.val)

private theorem sourceSlots_card (D L W v c : ℕ) :
    Fintype.card (SourceSlots D L W v c) = capSourceBudget D L W v c := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod,Fintype.card_fin,card_capSlice3,capBelow3_zero,Nat.sub_zero]
  exact Fin.sum_univ_eq_sum_range (fun t => capBelow3 t (W+1) c * (L-D*t)) (v+1)

private def makeColumn {D L W v c : ℕ} (hD : 0 < D) (s : SourceSlots D L W v c) :
    ↥(cappedExponents D 3 W (L:ℝ) c v hD) :=
  let t := s.1.val
  let q := s.2.1.val
  let x := s.2.2.val
  ⟨makeExponent x (t-q.1-q.2.1-q.2.2) q.1 q.2.1 q.2.2, by
    rw [mem_cappedExponents]
    have hq := s.2.1.property
    have hx := s.2.2.isLt
    have hv := s.1.isLt
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · rw [deriv_eq]
      change s.2.1.val.1 + 2*s.2.1.val.2.1 + 3*s.2.1.val.2.2 ≤ W
      omega
    · rw [total_eq]
      change ((x+D*(t-q.1-q.2.1-q.2.2+q.1+q.2.1+q.2.2) : ℕ) : ℝ) < L
      have hqt : q.1+q.2.1+q.2.2≤t := hq.1
      rw [show t-q.1-q.2.1-q.2.2+q.1+q.2.1+q.2.2=t by omega]
      exact_mod_cast (show x+D*t<L by dsimp [t,x]; omega)
    · rw [col3_eq]
      change s.2.1.val.2.2 ≤ c
      exact hq.2.2.2
    · rw [total_eq]
      change t-q.1-q.2.1-q.2.2+q.1+q.2.1+q.2.2 ≤ v
      have hqt : q.1+q.2.1+q.2.2≤t := hq.1
      dsimp [t] at hqt ⊢
      omega⟩

private theorem makeColumn_injective {D L W v c : ℕ} (hD : 0<D) :
    Function.Injective (makeColumn (L := L) (W := W) (v := v) (c := c) hD) := by
  rintro ⟨⟨t,ht⟩,⟨⟨a,b,e⟩,hq⟩,⟨x,hx⟩⟩ ⟨⟨t',ht'⟩,⟨⟨a',b',e'⟩,hq'⟩,⟨x',hx'⟩⟩ he
  have ex := congrArg (fun w => w.val none) he
  have e0 := congrArg (fun w => col0 w.val) he
  have e1 := congrArg (fun w => col1 w.val) he
  have e2 := congrArg (fun w => col2 w.val) he
  have e3 := congrArg (fun w => col3 w.val) he
  change x=x' at ex
  change t-a-b-e=t'-a'-b'-e' at e0
  change a=a' at e1
  change b=b' at e2
  change e=e' at e3
  change a+b+e ≤ t ∧ _ at hq
  change a'+b'+e' ≤ t' ∧ _ at hq'
  have et : t=t' := by omega
  subst t' a' b' e' x'
  rfl

/-- The enumerated columns inject into the capped order-three support. -/
theorem capped_source_card_lower {D L W v c : ℕ} (hD : 0 < D) :
    capSourceBudget D L W v c ≤ (cappedExponents D 3 W (L:ℝ) c v hD).card := by
  rw [←sourceSlots_card,←Fintype.card_coe]
  exact Fintype.card_le_of_injective _ (makeColumn_injective hD)

end

/-! ### Kernel-evaluable budgets -/

/-- The capped block budget through `fastBelow3`, restricted to blocks with a nonempty row
range. -/
def fastCapBlock (m W v c : ℕ) : ℕ :=
  sumTo (fun t => sumTo (fun z =>
    min (fastBelow3 t (W+m-(z+t)) - fastBelow3 t (W-(z+t)))
      (fastCap3 t (W+1) c - fastCap3 t (W-z) c)) (W+m-t)) (v+1)

theorem fastCapBlock_eq {m W v c : ℕ} (hv : v ≤ 320) (hW : W+m < 216) (hm : 1 ≤ m) :
    fastCapBlock m W v c = capBlockBudget m W v c := by
  rw [fastCapBlock, sumTo_eq, capBlockBudget]
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  rw [sumTo_eq, ← sum_subset (range_mono (Nat.sub_le (W+m) t)) ?_]
  · apply sum_congr rfl
    intro z hz
    rw [mem_range] at hz
    rw [countBelow3_eq_fastX t (by omega) (W+m-(z+t)) (by omega),
      countBelow3_eq_fastX t (by omega) (W-(z+t)) (by omega),
      capBelow3_eq_fast c (by omega) (by omega), capBelow3_eq_fast c (by omega) (by omega)]
  · intro z _ hz
    rw [mem_range, not_lt] at hz
    simp only [show W+m-(z+t) = 0 by omega, countBelow3_zero, Nat.zero_sub, Nat.zero_min]

/-- The capped source budget through `fastBelow3`. -/
def fastCapSource (D L W v c : ℕ) : ℕ :=
  sumTo (fun t => fastCap3 t (W+1) c * (L-D*t)) (v+1)

theorem fastCapSource_eq {D L W v c : ℕ} (hv : v ≤ 320) (hW : W+1 < 216) :
    fastCapSource D L W v c = capSourceBudget D L W v c := by
  rw [fastCapSource, sumTo_eq, capSourceBudget]
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  rw [capBelow3_eq_fast c (by omega) hW]

/-! ### Sound capped profiles -/

/-- A capped order-three list profile at length `2^30`: message dimension `k`, agreement `A`,
multiplicity `m`, derivative budget `W`, truncation `v` of the jet degree, cap `c` on `b₃`, rank
bound `r` and source lower bound `N`. The coarse degree is `k-1` and the cutoff is `m·A`. -/
structure CapProfile where
  k : ℕ
  A : ℕ
  m : ℕ
  W : ℕ
  v : ℕ
  c : ℕ
  r : ℕ
  N : ℕ
  deriving DecidableEq

/-- The arithmetic side conditions under which a capped profile certifies the list budget `B`.
No jet-cap condition is needed: the truncation bounds the jet degree by `v`. -/
structure CapSound (p : CapProfile) (B : ℕ) : Prop where
  kA : p.k ≤ p.A
  An : p.A ≤ 2^30
  four : 4 ≤ p.k
  kn : p.k ≤ 2^30
  vn : p.v < 2^30
  block : capBlockBudget p.m p.W p.v p.c = p.r
  source : capSourceBudget (p.k-1) (p.m*p.A) p.W p.v p.c = p.N
  surplus : 2^30*p.r < p.N
  budget : tieredSum (2^30) p.A p.k p.k p.v p.c 3 ≤ (B:ℚ)

/-- Over characteristic zero or characteristic at least `2^30`, on every injective domain of
size `2^30`, every Reed–Solomon list at the closed profile radius has at most `B` members. -/
theorem CapSound.scalar {p : CapProfile} {B : ℕ} (h : CapSound p B) {F : Type} [Field F]
    (hchar : ringChar F = 0 ∨ 2^30 ≤ ringChar F) (dom : Fin (2^30) ↪ F) :
    Code.Lambda (code dom p.k : Set (Fin (2^30) → F)) (1-(p.A:ℝ)/2^30) ≤ (B:ℕ∞) := by
  classical
  let g : ℝ := ((p.A-p.k:ℕ):ℝ)/2^30
  have hD : 0<p.k-1 := by have := h.four; omega
  have rank := capped_origin_rank (F := F) (m := p.m) (W := p.W) (c := p.c) (v := p.v)
    (L := ((p.m*p.A : ℕ) : ℝ)) hD
  rw [h.block] at rank
  have lower := capped_source_card_lower (L := p.m*p.A) (W := p.W) (v := p.v) (c := p.c) hD
  rw [h.source] at lower
  have threshold : capacityAgreementThreshold g (2^30) p.k = p.A := by
    have he : g*((2^30:ℕ):ℝ) = ((p.A-p.k:ℕ):ℝ) := by dsimp [g]; ring
    rw [capacityAgreementThreshold,he,Nat.ceil_natCast,Nat.add_sub_of_le h.kA]
  have rad : capacityRadius g (2^30) p.k = 1-(p.A:ℝ)/2^30 := by
    dsimp [capacityRadius,g]
    rw [Nat.cast_sub h.kA]
    ring
  rw [←rad,←Nat.ceil_natCast (R := ℝ) B]
  apply lambda_le_ceil_of_closePolynomialSet_bound (show 0≤g by dsimp [g]; positivity)
    (by positivity)
  intro f
  rw [threshold]
  obtain ⟨H, cert, hsupp⟩ := CappedPartitionSupport.supported_certificate_of_origin_rank
    (ℓ := 0) (k := p.k) (A := p.A) hD
    (show ((p.m*p.A:ℕ):ℝ) ≤ ((p.m*p.A:ℕ):ℝ) from le_rfl)
    (show p.k ≤ p.k-1+1 by omega) dom (fun x => Polynomial.C (f x)) (by intro x; simp)
    rank (h.surplus.trans_le lower)
  have ch : ringChar F=0 ∨ max (p.k-1) (max 3 p.v) < ringChar F := by
    apply hchar.imp_right
    intro hp
    have h₁ : p.k-1 < 2^30 := (Nat.sub_lt (by have := h.four; omega) one_pos).trans_le h.kn
    have h₃ : 3 < 2^30 := by norm_num
    exact max_lt (h₁.trans_le hp) (max_lt (h₃.trans_le hp) (h.vn.trans_le hp))
  obtain ⟨list, hlist, hcard⟩ := close_list_le_tiered_of_top_le dom f cert
    (fun u hu => (hsupp u hu).2.1) h.kA h.An ch
  have hK : max p.k (3+1) = p.k := max_eq_left h.four
  rw [hK] at hcard
  have hq : (list.card : ℚ) ≤ B := hcard.trans h.budget
  have hn : list.card ≤ B := by exact_mod_cast hq
  rw [← hlist]
  refine ⟨list.finite_toSet, ?_⟩
  rw [Set.ncard_coe_finset]
  exact_mod_cast hn

/-- Over every prime field admitting the sites, the same bound holds simultaneously for every
center and every interleaving width. -/
theorem CapSound.all_width {p : CapProfile} {B : ℕ} (h : CapSound p B) {q : ℕ}
    [Fact q.Prime] (dom : Fin (2^30) ↪ ZMod q) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom p.k : Set (Fin (2^30) → ZMod q))) (1-(p.A:ℝ)/2^30) ≤ (B:ℕ∞) := by
  let φ := algebraMap (ZMod q) (RatFunc (ZMod q))
  have hq : 2^30≤q := by simpa using Fintype.card_le_of_injective dom dom.injective
  have ch : ringChar (RatFunc (ZMod q))=q := ringChar.eq _ q
  exact (Lambda_interleaved_le_ratFunc dom _ width _).trans
    (h.scalar (Or.inr (hq.trans_eq ch.symm)) (dom.trans ⟨φ,φ.injective⟩))

/-! ### The budget `⌊P_BLS/2^128⌋`: every prime `p` at least the BLS12-381 scalar prime -/

/-- The four capped order-three profiles for the BLS budget, in descending rate order. -/
def blsProfiles : Fin 4 → CapProfile
  | 0 => ⟨536870912,729417188,107,60,144,17,24945937,26785495911439902⟩
  | 1 => ⟨268435456,483214967,103,81,183,21,46135300,49537401184534142⟩
  | 2 => ⟨134217728,320392707,101,97,239,23,67152728,72104692681664795⟩
  | 3 => ⟨67108864,213786455,98,110,310,25,84773222,91024554317216689⟩

set_option maxRecDepth 100000 in
private theorem blsBlock₀ : fastCapBlock 107 60 144 17 = 24945937 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem blsBlock₁ : fastCapBlock 103 81 183 21 = 46135300 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem blsBlock₂ : fastCapBlock 101 97 239 23 = 67152728 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem blsBlock₃ : fastCapBlock 98 110 310 25 = 84773222 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₀ :
    fastCapSource (536870912-1) (107*729417188) 60 144 17 = 26785495911439902 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₁ :
    fastCapSource (268435456-1) (103*483214967) 81 183 21 = 49537401184534142 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₂ :
    fastCapSource (134217728-1) (101*320392707) 97 239 23 = 72104692681664795 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₃ :
    fastCapSource (67108864-1) (98*213786455) 110 310 25 = 91024554317216689 := by decide +kernel

private theorem blsTop₀ : sumTo (fun i => (144 - i) * (1 + 2*536870912*(144 - i - 1))^3) 17 =
    7097338749293608699361778300906113288 := by decide +kernel

private theorem blsTop₁ : sumTo (fun i => (183 - i) * (1 + 2*268435456*(183 - i - 1))^3) 21 =
    2881840486952107055785023475485249073 := by decide +kernel

private theorem blsTop₂ : sumTo (fun i => (239 - i) * (1 + 2*134217728*(239 - i - 1))^3) 23 =
    1192545483342314502871412430749045884 := by decide +kernel

private theorem blsTop₃ : sumTo (fun i => (310 - i) * (1 + 2*67108864*(310 - i - 1))^3) 25 =
    473572399575934940475509803990392090 := by decide +kernel

private theorem blsLow₀ : sumTo (fun j => j*(1+2*536870912*(j-1))^2) (144+1) =
    123354069375935883289569480 := by decide +kernel

private theorem blsLow₁ : sumTo (fun j => j*(1+2*268435456*(j-1))^2) (183+1) =
    80516730152138881198211524 := by decide +kernel

private theorem blsLow₂ : sumTo (fun j => j*(1+2*134217728*(j-1))^2) (239+1) =
    58612554918578524331733000 := by decide +kernel

private theorem blsLow₃ : sumTo (fun j => j*(1+2*67108864*(j-1))^2) (310+1) =
    41501811961174307236789325 := by decide +kernel

private theorem blsCharge₀ :
    tieredSum (2^30) 729417188 536870912 536870912 144 17 3 ≤ (blsBudget:ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, blsTop₀, blsLow₀]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

private theorem blsCharge₁ :
    tieredSum (2^30) 483214967 268435456 268435456 183 21 3 ≤ (blsBudget:ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, blsTop₁, blsLow₁]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

private theorem blsCharge₂ :
    tieredSum (2^30) 320392707 134217728 134217728 239 23 3 ≤ (blsBudget:ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, blsTop₂, blsLow₂]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

private theorem blsCharge₃ :
    tieredSum (2^30) 213786455 67108864 67108864 310 25 3 ≤ (blsBudget:ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, blsTop₃, blsLow₃]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

/-- All four capped BLS profiles certify the BLS budget. -/
theorem bls_sound (i : Fin 4) : CapSound (blsProfiles i) blsBudget := by
  fin_cases i
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      (fastCapBlock_eq (by decide) (by decide) (by decide)).symm.trans blsBlock₀,
      (fastCapSource_eq (by decide) (by decide)).symm.trans blsSource₀, by decide, blsCharge₀⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      (fastCapBlock_eq (by decide) (by decide) (by decide)).symm.trans blsBlock₁,
      (fastCapSource_eq (by decide) (by decide)).symm.trans blsSource₁, by decide, blsCharge₁⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      (fastCapBlock_eq (by decide) (by decide) (by decide)).symm.trans blsBlock₂,
      (fastCapSource_eq (by decide) (by decide)).symm.trans blsSource₂, by decide, blsCharge₂⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      (fastCapBlock_eq (by decide) (by decide) (by decide)).symm.trans blsBlock₃,
      (fastCapSource_eq (by decide) (by decide)).symm.trans blsSource₃, by decide, blsCharge₃⟩

/-- For every prime `p` at least the BLS12-381 scalar prime, at length `2^30`, the capped BLS
profiles give the integer 128-bit list budget `⌊p/2^128⌋` at all four radii and all widths. -/
theorem bls_production {p : ℕ} [Fact p.Prime] (hp : BlsScalarSubgroup.P ≤ p) (i : Fin 4)
    (dom : Fin (2^30) ↪ ZMod p) (width : ℕ) :
    let c := blsProfiles i
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom c.k : Set (Fin (2^30) → ZMod p))) (1-(c.A:ℝ)/2^30) ≤ ((p/2^128:ℕ):ℕ∞) := by
  apply ((bls_sound i).all_width dom width).trans
  rw [blsBudget_eq]
  exact_mod_cast Nat.div_le_div_right hp

/-- The certified error counts and message dimensions of the four capped BLS profiles. -/
theorem bls_errors (i : Fin 4) :
    2^30 - (blsProfiles i).A = ![344324636, 590526857, 753349117, 859955369] i ∧
      (blsProfiles i).k * ![2, 4, 8, 16] i = 2^30 := by
  fin_cases i <;> decide

/-! ### The budget `2^127`: every prime `p ≥ 2^255` -/

/-- The four capped order-three profiles for the budget `2^127`, in descending rate order. -/
def profiles : Fin 4 → CapProfile
  | 0 => ⟨536870912,729358583,110,62,147,17,28786993,30909798372775620⟩
  | 1 => ⟨268435456,483134296,104,82,186,22,48826942,52427529830540829⟩
  | 2 => ⟨134217728,320327810,102,98,242,24,70896605,76124650155778224⟩
  | 3 => ⟨67108864,213731097,100,112,315,26,93426198,100315616779477470⟩

set_option maxRecDepth 100000 in
private theorem block₀ : fastCapBlock 110 62 147 17 = 28786993 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem block₁ : fastCapBlock 104 82 186 22 = 48826942 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem block₂ : fastCapBlock 102 98 242 24 = 70896605 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem block₃ : fastCapBlock 100 112 315 26 = 93426198 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem source₀ :
    fastCapSource (536870912-1) (110*729358583) 62 147 17 = 30909798372775620 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem source₁ :
    fastCapSource (268435456-1) (104*483134296) 82 186 22 = 52427529830540829 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem source₂ :
    fastCapSource (134217728-1) (102*320327810) 98 242 24 = 76124650155778224 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem source₃ :
    fastCapSource (67108864-1) (100*213731097) 112 315 26 = 100315616779477470 := by decide +kernel

private theorem top₀ : sumTo (fun i => (147 - i) * (1 + 2*536870912*(147 - i - 1))^3) 17 =
    7745716925896272603032493497323096379 := by decide +kernel

private theorem top₁ : sumTo (fun i => (186 - i) * (1 + 2*268435456*(186 - i - 1))^3) 22 =
    3199765234394619675388082221773491989 := by decide +kernel

private theorem top₂ : sumTo (fun i => (242 - i) * (1 + 2*134217728*(242 - i - 1))^3) 24 =
    1300497575865610323934042031864681884 := by decide +kernel

private theorem top₃ : sumTo (fun i => (315 - i) * (1 + 2*67108864*(315 - i - 1))^3) 26 =
    523115297342973204878741713327234745 := by decide +kernel

private theorem low₀ : sumTo (fun j => j*(1+2*536870912*(j-1))^2) (147+1) =
    133972271213473514901219966 := by decide +kernel

private theorem low₁ : sumTo (fun j => j*(1+2*268435456*(j-1))^2) (186+1) =
    85932920761365313460650991 := by decide +kernel

private theorem low₂ : sumTo (fun j => j*(1+2*134217728*(j-1))^2) (242+1) =
    61613482917912987247342299 := by decide +kernel

private theorem low₃ : sumTo (fun j => j*(1+2*67108864*(j-1))^2) (315+1) =
    44246354753532892733817450 := by decide +kernel

private theorem charge₀ :
    tieredSum (2^30) 729358583 536870912 536870912 147 17 3 ≤ ((2^127:ℕ):ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, top₀, low₀]
  norm_num [dimensionSensitiveIncidenceProduct]

private theorem charge₁ :
    tieredSum (2^30) 483134296 268435456 268435456 186 22 3 ≤ ((2^127:ℕ):ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, top₁, low₁]
  norm_num [dimensionSensitiveIncidenceProduct]

private theorem charge₂ :
    tieredSum (2^30) 320327810 134217728 134217728 242 24 3 ≤ ((2^127:ℕ):ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, top₂, low₂]
  norm_num [dimensionSensitiveIncidenceProduct]

private theorem charge₃ :
    tieredSum (2^30) 213731097 67108864 67108864 315 26 3 ≤ ((2^127:ℕ):ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, top₃, low₃]
  norm_num [dimensionSensitiveIncidenceProduct]

/-- All four capped profiles certify the budget `2^127`. -/
theorem sound (i : Fin 4) : CapSound (profiles i) (2^127) := by
  fin_cases i
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      (fastCapBlock_eq (by decide) (by decide) (by decide)).symm.trans block₀,
      (fastCapSource_eq (by decide) (by decide)).symm.trans source₀, by decide, charge₀⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      (fastCapBlock_eq (by decide) (by decide) (by decide)).symm.trans block₁,
      (fastCapSource_eq (by decide) (by decide)).symm.trans source₁, by decide, charge₁⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      (fastCapBlock_eq (by decide) (by decide) (by decide)).symm.trans block₂,
      (fastCapSource_eq (by decide) (by decide)).symm.trans source₂, by decide, charge₂⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      (fastCapBlock_eq (by decide) (by decide) (by decide)).symm.trans block₃,
      (fastCapSource_eq (by decide) (by decide)).symm.trans source₃, by decide, charge₃⟩

/-- At length `2^30`, every prime `p ≥ 2^255` gives the integer 128-bit list budget
`⌊p/2^128⌋` at the four capped radii and all widths. -/
theorem production_budget {p : ℕ} [Fact p.Prime] (hp : 2^255 ≤ p) (i : Fin 4)
    (dom : Fin (2^30) ↪ ZMod p) (width : ℕ) :
    let c := profiles i
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom c.k : Set (Fin (2^30) → ZMod p))) (1-(c.A:ℝ)/2^30) ≤ ((p/2^128:ℕ):ℕ∞) := by
  apply ((sound i).all_width dom width).trans
  exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0<2^128)).mpr
    ((by decide : 2^127*2^128 ≤ 2^255).trans hp)

/-- The certified error counts and message dimensions of the four capped `2^127` profiles. -/
theorem errors (i : Fin 4) :
    2^30 - (profiles i).A = ![344383241, 590607528, 753414014, 860010727] i ∧
      (profiles i).k * ![2, 4, 8, 16] i = 2^30 := by
  fin_cases i <;> decide

/-- What the cap and the truncation add to `ThirdOrderTieredLists`, in errors. -/
theorem gain (i : Fin 4) :
    2^30 - (blsProfiles i).A = 2^30 - (ThirdOrderTieredLists.blsProfiles i).A +
        ![131507, 179375, 347271, 452044] i ∧
      2^30 - (profiles i).A = 2^30 - (ThirdOrderTieredLists.profiles i).A +
        ![138756, 174030, 334753, 443246] i := by
  fin_cases i <;> decide

/-- Every profile truncates strictly below its natural jet cap `⌊(mA-1)/(k-1)⌋` and caps strictly
below `⌊W/3⌋`, so neither `ThirdOrderTieredLists.TieredSound` nor the uncapped support applies to
it. -/
theorem strict (i : Fin 4) :
    ((blsProfiles i).k - 1) * ((blsProfiles i).v + 1) < (blsProfiles i).m * (blsProfiles i).A ∧
      (blsProfiles i).c < (blsProfiles i).W / 3 ∧
      ((profiles i).k - 1) * ((profiles i).v + 1) < (profiles i).m * (profiles i).A ∧
      (profiles i).c < (profiles i).W / 3 := by
  fin_cases i <;> decide

/-! ### The budget `2^118`: every prime `p ≥ 2^246`, rate `1/16` -/

/-- The capped order-three profile for the budget `2^118` at rate `1/16`. At this budget the other
three rates stay below the order-two floors of `SecondOrderSponsorLists`. -/
def profile246 : CapProfile := ⟨67108864,220292347,30,32,94,7,265504,285082750945737⟩

set_option maxRecDepth 100000 in
private theorem block246 : fastCapBlock 30 32 94 7 = 265504 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem source246 :
    fastCapSource (67108864-1) (30*220292347) 32 94 7 = 285082750945737 := by decide +kernel

private theorem top246 : sumTo (fun i => (94 - i) * (1 + 2*67108864*(94 - i - 1))^3) 7 =
    1126093984911042180140188313846397 := by decide +kernel

private theorem low246 : sumTo (fun j => j*(1+2*67108864*(j-1))^2) (94+1) =
    349084815830903821439345 := by decide +kernel

private theorem charge246 :
    tieredSum (2^30) 220292347 67108864 67108864 94 7 3 ≤ ((2^118:ℕ):ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, top246, low246]
  norm_num [dimensionSensitiveIncidenceProduct]

/-- The rate-`1/16` profile for `2^118` also truncates strictly and caps strictly. -/
theorem strict246 : (profile246.k - 1) * (profile246.v + 1) < profile246.m * profile246.A ∧
    profile246.c < profile246.W / 3 := by decide

/-- The rate-`1/16` capped profile certifies the budget `2^118`. -/
theorem sound246 : CapSound profile246 (2^118) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    (fastCapBlock_eq (by decide) (by decide) (by decide)).symm.trans block246,
    (fastCapSource_eq (by decide) (by decide)).symm.trans source246, by decide, charge246⟩

/-- At length `2^30` and rate `1/16`, every prime `p ≥ 2^246` gives the integer 128-bit list
budget `⌊p/2^128⌋` at the capped radius and all widths. -/
theorem production246 {p : ℕ} [Fact p.Prime] (hp : 2^246 ≤ p) (dom : Fin (2^30) ↪ ZMod p)
    (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom profile246.k : Set (Fin (2^30) → ZMod p))) (1-(profile246.A:ℝ)/2^30) ≤
      ((p/2^128:ℕ):ℕ∞) := by
  apply (sound246.all_width dom width).trans
  exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0<2^128)).mpr
    ((by decide : 2^118*2^128 ≤ 2^246).trans hp)

/-- The certified error count and message dimension of the rate-`1/16` profile for
`p ≥ 2^246`. -/
theorem errors246 : 2^30 - profile246.A = 853449477 ∧ profile246.k * 16 = 2^30 := by decide

end ProximityGap.ThirdOrderCappedLists

#print axioms ProximityGap.ThirdOrderCappedLists.card_capSlice3

#print axioms ProximityGap.ThirdOrderCappedLists.countBelow3_split

#print axioms ProximityGap.ThirdOrderCappedLists.countBelow3_eq_fastX

#print axioms ProximityGap.ThirdOrderCappedLists.capped_origin_rank

#print axioms ProximityGap.ThirdOrderCappedLists.capped_source_card_lower

#print axioms ProximityGap.ThirdOrderCappedLists.CapSound.scalar

#print axioms ProximityGap.ThirdOrderCappedLists.CapSound.all_width

#print axioms ProximityGap.ThirdOrderCappedLists.bls_sound

#print axioms ProximityGap.ThirdOrderCappedLists.bls_production

#print axioms ProximityGap.ThirdOrderCappedLists.bls_errors

#print axioms ProximityGap.ThirdOrderCappedLists.sound

#print axioms ProximityGap.ThirdOrderCappedLists.production_budget

#print axioms ProximityGap.ThirdOrderCappedLists.errors

#print axioms ProximityGap.ThirdOrderCappedLists.gain

#print axioms ProximityGap.ThirdOrderCappedLists.strict

#print axioms ProximityGap.ThirdOrderCappedLists.strict246

#print axioms ProximityGap.ThirdOrderCappedLists.sound246

#print axioms ProximityGap.ThirdOrderCappedLists.production246

#print axioms ProximityGap.ThirdOrderCappedLists.errors246
