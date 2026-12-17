/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PartitionOriginCertificate
import ArkLib.Research.ProximityGap.Frontier.SecondOrderBlockCounts

/-! # A three-derivative partition-support matrix counted by integral weight slices

This is the order-three analogue of `SecondOrderOriginBlocks`.

At the origin, a nonzero entry of the partition-support matrix joins a source
monomial `X^x Y₀^a Y₁^b₁ Y₂^b₂ Y₃^b₃` and a target monomial
`T^τ E^ε Y₁'^c₁ Y₂'^c₂ Y₃'^c₃` with equal jet degree `t` and equal complementary weight
(`HigherJetBigrading.nonzero_labels`). Equivalently

* `ε + c₁ + c₂ + c₃ = t = a + b₁ + b₂ + b₃`, and
* `(τ + 3ε) + (b₁ + 2b₂ + 3b₃) = x + t + (c₂ + 2c₃ + 3ε)`.

So the nonzero entries lie in blocks indexed by `t` and `z = x + W - (b₁ + 2b₂ + 3b₃)`.
The rows of block `(t,z)` inject into the triples `(c₂, c₃, ε)` of sum at most `t` whose
`(1,2,3)`-weight lies in `[W-(z+t), W+m-(z+t))`, and its columns inject into the triples
`(b₁, b₂, b₃)` of sum at most `t` whose `(1,2,3)`-weight lies in `[W-z, W]`.
`countBelow3 t l` counts the triples of sum at most `t` and weight below `l`.

## Main statements

* `card_slice3`: the triples of sum at most `t` and weight in `[lo, hi)` number
  `countBelow3 t hi - countBelow3 t lo`.
* `origin_rank`: over every field, the order-three origin matrix has rank at most
  `blockBudget m W v` whenever every eligible exponent has jet degree at most `v`.
* `source_card_lower`: the partition support has at least `sourceBudget D L W v` exponents.
* `jet_cap`: the coarse cutoff `L ≤ D (v+1)` bounds the jet degree by `v` (every order).
* `countBelow3_succ`: the recurrence `C₃(t+1,l) = countBelow (t+1) l + C₃(t,l-3)`.
-/
namespace ProximityGap.ThirdOrderOriginBlocks
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset
open PartitionOriginCertificate SecondOrderBlockCounts
noncomputable section

/-! ### Triples of derivative exponents in a weight interval -/

/-- The three exponents of weights `1, 2, 3` with sum at most `t` whose weight lies in the
half-open interval `[lo, hi)`. -/
abbrev Slice3 (t lo hi : ℕ) :=
  {q : ℕ × ℕ × ℕ // q.1 + q.2.1 + q.2.2 ≤ t ∧ lo ≤ q.1 + 2*q.2.1 + 3*q.2.2 ∧
    q.1 + 2*q.2.1 + 3*q.2.2 < hi}

/-- Split a triple slice by its exponent of weight three. -/
def slice3Equiv (t lo hi : ℕ) :
    Slice3 t lo hi ≃ Σ c : Fin (t+1), Slice (t-c.val) (lo-3*c.val) (hi-3*c.val) where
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

instance (t lo hi : ℕ) : Fintype (Slice3 t lo hi) :=
  Fintype.ofEquiv _ (slice3Equiv t lo hi).symm

/-- The number of triples of sum at most `t` and `(1,2,3)`-weight below `l`. -/
def countBelow3 (t l : ℕ) : ℕ :=
  ∑ c ∈ range (t+1), countBelow (t-c) (l-3*c)

theorem countBelow_mono (t : ℕ) {l l' : ℕ} (h : l ≤ l') : countBelow t l ≤ countBelow t l' := by
  rw [prefix_eq_sum, prefix_eq_sum]
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (by simp)

theorem countBelow_zero (t : ℕ) : countBelow t 0 = 0 := by
  simp [countBelow, triangle, unrestricted]

theorem countBelow3_mono (t : ℕ) {l l' : ℕ} (h : l ≤ l') :
    countBelow3 t l ≤ countBelow3 t l' :=
  sum_le_sum fun c _ => countBelow_mono _ (by omega)

theorem countBelow3_zero (t : ℕ) : countBelow3 t 0 = 0 := by
  simp [countBelow3, countBelow_zero]

theorem countBelow3_zero_left (l : ℕ) : countBelow3 0 l = countBelow 0 l := by
  simp [countBelow3]

/-- Removing the weight-three exponent once lowers the degree by one and the weight by three. -/
theorem countBelow3_succ (t l : ℕ) :
    countBelow3 (t+1) l = countBelow (t+1) l + countBelow3 t (l-3) := by
  unfold countBelow3
  rw [sum_range_succ', add_comm]
  congr 1
  apply sum_congr rfl
  intro c _
  congr 1 <;> omega

/-- Exact cardinality of a three-derivative weight slice. -/
theorem card_slice3 (t lo hi : ℕ) :
    Fintype.card (Slice3 t lo hi) = countBelow3 t hi - countBelow3 t lo := by
  rw [Fintype.card_congr (slice3Equiv t lo hi), Fintype.card_sigma]
  simp only [card_slice]
  rw [Fin.sum_univ_eq_sum_range
    (fun c => countBelow (t-c) (hi-3*c) - countBelow (t-c) (lo-3*c)) (t+1)]
  unfold countBelow3
  by_cases h : lo ≤ hi
  · exact sum_tsub_distrib _ fun c _ => countBelow_mono _ (by omega)
  · have hz : ∀ c ∈ range (t+1), countBelow (t-c) (hi-3*c) - countBelow (t-c) (lo-3*c) = 0 :=
      fun c _ => Nat.sub_eq_zero_of_le (countBelow_mono _ (by omega))
    rw [sum_eq_zero hz]
    exact (Nat.sub_eq_zero_of_le (sum_le_sum fun c _ => countBelow_mono _ (by omega))).symm

/-! ### The bigraded block cover -/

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

private theorem active {F : Type} [Field F] {D W m : ℕ} {L : ℝ} (hD : 0 < D)
    (i : LowContactIndex 3 m) (j : ↥(partitionSupportExponents D 3 W L hD))
    (nz : pointMatrix m hD (0 : F) 0 i j ≠ 0) :
    jet i.val = total j.val ∧
      localContactOrder 3 i.val + deriv j.val = j.val none + total j.val + response i.val := by
  let c := SourceColumn.ofExponent j.val
  have hn : (localConstraintAt m (0:F) 0 (sourceMonomial c.x c.y₀ c.higher)).coeff i.val ≠ 0 := by
    rw [← SourceColumn.polynomial_eq_sourceMonomial, localConstraintAt, LinearMap.comp_apply,
      coeff_projectLowContact, ite_eq_left i.property]
    exact nz
  obtain ⟨h₁,h₂⟩ := HigherJetBigrading.nonzero_labels (by decide : 0<3) _ _ _ _ hn
  simp only [Finsupp.weight_eq_sum,Fintype.sum_option,Fin.sum_univ_three] at h₁ h₂
  simp [c,SourceColumn.ofExponent, localJetDegreeWeight,HigherJetBigrading.targetWeight,
    jet,total,col0,col1,col2,col3,err,first,second,third,localE,localAux,localY,
    Nat.add_assoc] at h₁ h₂ ⊢
  rw [localContactOrder_eq]
  simp only [deriv,response,col1,col2,col3,second,third,err,localT,localE,localAux,localY]
  constructor <;> omega

private def rowSet (m W t z : ℕ) : Set (LowContactIndex 3 m) :=
  {i | jet i.val = t ∧ localContactOrder 3 i.val + W = z+t+response i.val}

private def columnSet {D W : ℕ} {L : ℝ} (hD : 0<D) (t z : ℕ) :
    Set ↥(partitionSupportExponents D 3 W L hD) :=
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

private def columnEncoding {D W : ℕ} {L : ℝ} (hD : 0<D) (t z : ℕ) :
    columnSet (W := W) (L := L) hD t z ↪ Slice3 t (W-z) (W+1) where
  toFun j :=
    ⟨(col1 j.val.val, col2 j.val.val, col3 j.val.val), by
      have ht := j.property.1
      have hz := j.property.2
      have hl := (mem_partitionSupportExponents.mp j.val.property).1
      rw [deriv_eq] at hl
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

/-- An explicit sum of minimum row and column counts for the order-three local matrix. -/
def blockBudget (m W v : ℕ) : ℕ :=
  ∑ t ∈ range (v+1), ∑ z ∈ range (W+m),
    min (countBelow3 t (W+m-(z+t)) - countBelow3 t (W-(z+t)))
      (countBelow3 t (W+1) - countBelow3 t (W-z))

/-- Every field and every order-three partition support of jet degree at most `v`
satisfies the explicit rank bound. -/
theorem origin_rank {F : Type} [Field F] {D W m v : ℕ} {L : ℝ} (hD : 0 < D)
    (hv : ∀ u, PartitionSupportEligible D 3 W L u → totalJetDegree u ≤ v) :
    (pointMatrix (d := 3) (W := W) (L := L) m hD (0:F) 0).rank ≤ blockBudget m W v := by
  let G := range (v+1) ×ˢ range (W+m)
  apply (encoded_cover _ G (fun k => rowSet m W k.1 k.2) (fun k => columnSet hD k.1 k.2)
    _ _ (fun k => rowEncoding m W k.1 k.2) (fun k => columnEncoding hD k.1 k.2) ?_).trans
  · simp [G,blockBudget,Finset.sum_product,card_slice3]
  · intro i j nz
    obtain ⟨ht,hz⟩ := active hD i j nz
    let t := total j.val
    let z := j.val none + W - deriv j.val
    have hel := mem_partitionSupportExponents.mp j.property
    have hj := hel.1
    rw [deriv_eq] at hj
    have ht' := hv j.val hel
    rw [total_eq] at ht'
    have hm := i.property
    refine ⟨(t,z), ?_, ?_, ?_⟩
    · simp only [G,mem_product,mem_range,t,z]; omega
    · change jet i.val = t ∧ _
      exact ⟨ht,by dsimp [z,t]; omega⟩
    · exact ⟨rfl,by dsimp [z]; omega⟩

/-! ### The source support -/

private def makeExponent (x a b c e : ℕ) : JT :=
  Finsupp.equivFunOnFinite.symm fun
  | none => x
  | some i => ![a,b,c,e] i

/-- Source columns counted by total degree and three-derivative partition. -/
def sourceBudget (D L W v : ℕ) : ℕ :=
  ∑ t ∈ range (v+1), countBelow3 t (W+1) * (L-D*t)

private abbrev SourceSlots (D L W v : ℕ) :=
  Σ t : Fin (v+1), Slice3 t.val 0 (W+1) × Fin (L-D*t.val)

private theorem sourceSlots_card (D L W v : ℕ) :
    Fintype.card (SourceSlots D L W v) = sourceBudget D L W v := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod,Fintype.card_fin,card_slice3,countBelow3_zero,Nat.sub_zero]
  exact Fin.sum_univ_eq_sum_range (fun t => countBelow3 t (W+1) * (L-D*t)) (v+1)

private def makeColumn {D L W v : ℕ} (hD : 0 < D) (s : SourceSlots D L W v) :
    ↥(partitionSupportExponents D 3 W (L:ℝ) hD) :=
  let t := s.1.val
  let q := s.2.1.val
  let x := s.2.2.val
  ⟨makeExponent x (t-q.1-q.2.1-q.2.2) q.1 q.2.1 q.2.2, by
    rw [mem_partitionSupportExponents]
    have hq := s.2.1.property
    have hx := s.2.2.isLt
    refine ⟨?_,?_⟩
    · rw [deriv_eq]
      change s.2.1.val.1 + 2*s.2.1.val.2.1 + 3*s.2.1.val.2.2 ≤ W
      omega
    · rw [total_eq]
      change ((x+D*(t-q.1-q.2.1-q.2.2+q.1+q.2.1+q.2.2) : ℕ) : ℝ) < L
      have hqt : q.1+q.2.1+q.2.2≤t := hq.1
      rw [show t-q.1-q.2.1-q.2.2+q.1+q.2.1+q.2.2=t by omega]
      exact_mod_cast (show x+D*t<L by dsimp [t,x]; omega)⟩

private theorem makeColumn_injective {D L W v : ℕ} (hD : 0<D) :
    Function.Injective (makeColumn (L := L) (W := W) (v := v) hD) := by
  rintro ⟨⟨t,ht⟩,⟨⟨a,b,c⟩,hq⟩,⟨x,hx⟩⟩ ⟨⟨t',ht'⟩,⟨⟨a',b',c'⟩,hq'⟩,⟨x',hx'⟩⟩ he
  have ex := congrArg (fun w => w.val none) he
  have e0 := congrArg (fun w => col0 w.val) he
  have e1 := congrArg (fun w => col1 w.val) he
  have e2 := congrArg (fun w => col2 w.val) he
  have e3 := congrArg (fun w => col3 w.val) he
  change x=x' at ex
  change t-a-b-c=t'-a'-b'-c' at e0
  change a=a' at e1
  change b=b' at e2
  change c=c' at e3
  change a+b+c ≤ t ∧ _ at hq
  change a'+b'+c' ≤ t' ∧ _ at hq'
  have et : t=t' := by omega
  subst t' a' b' c' x'
  rfl

/-- The enumerated columns inject into the canonical order-three source support. -/
theorem source_card_lower {D L W v : ℕ} (hD : 0 < D) :
    sourceBudget D L W v ≤ (partitionSupportExponents D 3 W (L:ℝ) hD).card := by
  rw [←sourceSlots_card,←Fintype.card_coe]
  exact Fintype.card_le_of_injective _ (makeColumn_injective hD)

/-- The coarse cutoff supplies a uniform jet degree bound by one division, at every order. -/
theorem jet_cap {d D L W v : ℕ} (h : L ≤ D*(v+1)) (u : JetVariable d →₀ ℕ)
    (hu : PartitionSupportEligible D d W (L:ℝ) u) : totalJetDegree u ≤ v := by
  have hcut : u none+D*totalJetDegree u < L := by exact_mod_cast hu.2
  by_contra ng
  have hh := Nat.mul_le_mul_left D (show v+1 ≤ totalJetDegree u by omega)
  omega

end
end ProximityGap.ThirdOrderOriginBlocks

#print axioms ProximityGap.ThirdOrderOriginBlocks.card_slice3

#print axioms ProximityGap.ThirdOrderOriginBlocks.origin_rank

#print axioms ProximityGap.ThirdOrderOriginBlocks.source_card_lower

#print axioms ProximityGap.ThirdOrderOriginBlocks.jet_cap
