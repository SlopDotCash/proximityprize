/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdOrderCappedLists
import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.Local.RemainderMap
import Mathlib.Algebra.MvPolynomial.Division

/-!
# Keeping the last derivative cap in the output of order-three interpolation

Replace the last local jet by Y₃ - T E after normalizing the error.
The error cancels in the translated value. Thus the only source of E is
the last jet, so its exponent is bounded by the original last-jet cap.
-/

namespace ProximityGap.LastJetOutput

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset
open PartitionOriginCertificate ThirdOrderOriginBlocks SecondOrderBlockCounts
open ThirdOrderAllWidthLists TieredSeparantLists CappedPartitionSupport ThirdOrderCappedLists

noncomputable section
variable {F : Type} [Field F]

private def shifted : JetVariable 3 → LocalPolynomial F 3
  | none => X (localT 3)
  | some j => ![localCorrection 3, X (localY 0), X (localY 1),
      X (localY 2) - X (localT 3) * X (localE 3)] j

private def restore : LocalPolynomial F 3 →ₐ[F] LocalPolynomial F 3 :=
  bind₁ fun i => if i = localY (2 : Fin 3) then
    X (localY 2) + X (localT 3) * X (localE 3) else X i

private theorem restore_T :
    restore (X (localT 3) : LocalPolynomial F 3) = X (localT 3) := by
  simp [restore,localT,localY]

private theorem restore_shifted :
    (restore (F := F)).comp (bind₁ shifted) = normalizedLocalSubstitution 3 0 0 := by
  apply MvPolynomial.algHom_ext
  rintro (_ | j)
  · simp [shifted,restore_T]
  refine Fin.cases ?_ (fun i => ?_) j
  · norm_num [shifted, restore, localCorrection, Fin.sum_univ_three, localY, localT,
      localE, localAux]
    ring
  · rw [normalizedLocalSubstitution_Y_succ]
    fin_cases i <;> norm_num [shifted, restore, localY, localT, localE, localAux]

private theorem restore_zero (m : ℕ) (P : LocalPolynomial F 3)
    (h : truncateLocalT m P = 0) : truncateLocalT m (restore P) = 0 := by
  have hd : X (localT 3)^m ∣ P := by
    conv_rhs => rw [P.as_sum]
    apply Finset.dvd_sum
    intro e he
    have ht : m ≤ e (localT 3) := by
      by_contra! lt
      have h' := congrArg (fun Q : LocalPolynomial F 3 => Q.coeff e) h
      simp [lt, mem_support_iff.mp he] at h'
    rw [ X_pow_eq_monomial, monomial_dvd_monomial]
    exact ⟨Or.inr (Finsupp.single_le_iff.mpr ht), one_dvd _⟩
  obtain ⟨Q, rfl⟩ := hd
  rw [map_mul, map_pow,restore_T,X_pow_eq_monomial]
  ext e
  simp only [coeff_truncateLocalT, coeff_monomial_mul',Finsupp.single_le_iff,AddMonoidAlgebra.coeff_zero]
  split_ifs <;> first | omega | rfl

private def src : JetVariable 3 → ℕ
  | none => 1
  | some j => 4-j.val

private def dst : LocalVariable 3 → ℕ
  | none => 1
  | some none => 0
  | some (some j) => 3-j.val

private theorem weight_shifted (v : JetVariable 3) :
    (shifted (F:=F) v).IsWeightedHomogeneous dst (src v) := by
  have h := isWeightedHomogeneous_X F dst
  rcases v with _|j
  · exact h (localT 3)
  fin_cases j
  · change (localCorrection (R:=F) 3).IsWeightedHomogeneous dst 4
    rw [← mem_weightedHomogeneousSubmodule]
    apply Submodule.sum_mem
    intro j _
    rw [mem_weightedHomogeneousSubmodule]
    have hc := isWeightedHomogeneous_C dst ((-1:F)^j.val)
    have hm := (hc.mul ((h (localT 3)).pow (j.val+1))).mul (h (localY j))
    fin_cases j <;> exact hm
  · exact h (localY (0:Fin 3))
  · exact h (localY (1:Fin 3))
  · exact (h (localY (2:Fin 3))).sub ((h (localT 3)).mul (h (localE 3)))

private theorem jet_shifted (v : JetVariable 3) :
    (shifted (F:=F) v).IsWeightedHomogeneous (localJetDegreeWeight 3) (jetDegreeWeight v) := by
  have h := isWeightedHomogeneous_X F (localJetDegreeWeight 3)
  rcases v with _|j
  · exact h (localT 3)
  fin_cases j
  · exact localCorrection_isWeightedHomogeneous 3
  · exact h (localY (0:Fin 3))
  · exact h (localY (1:Fin 3))
  · exact (h (localY (2:Fin 3))).sub ((h (localT 3)).mul (h (localE 3)))

private theorem error_cap (x b : ℕ) (q : Fin 3 → ℕ) :
    degreeOf (localE 3) ((bind₁ shifted) (sourceMonomial (R:=F) x b q)) ≤ q 2 := by
  let E := localE 3
  have ht : degreeOf E (X (localT 3) : LocalPolynomial F 3) = 0 :=
    degreeOf_X_of_ne (by decide)
  have hy (j : Fin 3) : degreeOf E (X (localY j) : LocalPolynomial F 3) = 0 :=
    degreeOf_X_of_ne (by simp [E,localAux,localY])
  have hc : degreeOf E (localCorrection (R:=F) 3) ≤ 0 := by
    apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro j _
    apply (degreeOf_mul_le _ _ _).trans
    rw [hy, add_zero]
    apply (degreeOf_mul_le _ _ _).trans
    rw [degreeOf_C, zero_add]
    exact (degreeOf_pow_le E (X (localT 3) : LocalPolynomial F 3) (j.val+1)).trans (by simp [ht])
  have hlast : degreeOf E (X (localY 2) - X (localT 3) * X E : LocalPolynomial F 3) ≤ 1 := by
    apply (degreeOf_sub_le _ _ _).trans
    rw [max_le_iff,hy]
    refine ⟨by decide, (degreeOf_mul_le _ _ _).trans ?_⟩
    simp [ht]
  rw [sourceMonomial, map_mul, map_mul, map_prod, Fin.prod_univ_three]
  simp only [map_pow, bind₁_X_right]
  change degreeOf E (X (localT 3)^x * localCorrection 3 ^ b *
    (X (localY 0)^q 0 * X (localY 1)^q 1 *
    (X (localY 2) - X (localT 3) * X E : LocalPolynomial F 3)^q 2)) ≤ q 2
  have h₀ (P : LocalPolynomial F 3) (hp : degreeOf E P ≤ 0) (n : ℕ) :
      degreeOf E (P^n) ≤ 0 := (degreeOf_pow_le _ _ _).trans (by simp [Nat.eq_zero_of_le_zero hp])
  have h₁ := (degreeOf_pow_le E (X (localY 2) - X (localT 3) * X E : LocalPolynomial F 3)
    (q 2)).trans (show _ ≤ q 2 by nlinarith)
  refine (degreeOf_mul_le _ _ _).trans ?_
  have h₂ := (degreeOf_mul_le _ _ _).trans (Nat.add_le_add (h₀ _ ht.le x) (h₀ _ hc b))
  have h₃ := (degreeOf_mul_le _ _ _).trans (Nat.add_le_add (h₀ _ (hy 0).le (q 0))
    (h₀ _ (hy 1).le (q 1)))
  exact (Nat.add_le_add h₂ ((degreeOf_mul_le _ _ _).trans (Nat.add_le_add h₃ h₁))).trans (by simp)

private def shiftedMap (m : ℕ) :
    DifferentialPolynomial F 3 →ₗ[F] ((LocalVariable 3 →₀ ℕ) → F) :=
  LinearMap.pi fun e => (lcoeff F e).comp
    ((truncateLocalT m).comp (bind₁ shifted).toLinearMap)

private theorem reduce_rank {D W c v m : ℕ} {L : ℝ} (hD : 0 < D) :
    (cappedMatrix (d := 3) (W := W) (L := L) m hD c v (0:F) 0).rank ≤
      (Matrix.of fun i (j : ↥(cappedExponents D 3 W L c v hD)) =>
        shiftedMap (F:=F) m (SourceColumn.ofExponent j.val).polynomial i).rank := by
  let S := cappedExponents D 3 W L c v hD
  let b := basisRestrictSupport (R := F) (S : Set (JetVariable 3 →₀ ℕ))
  let P := restrictSupport F (S : Set (JetVariable 3 →₀ ℕ))
  let _ : Module.Finite F P := Module.Finite.of_basis b
  let A := (localConstraintCoordinatesAt (d:=3) m (0:F) 0).domRestrict P
  let B := (shiftedMap (F:=F) m).domRestrict P
  have eb (j : ↥S) : (SourceColumn.ofExponent j.val).polynomial =
      (b j : DifferentialPolynomial F 3) := by
    simp only [SourceColumn.polynomial,SourceColumn.exponent_ofExponent]
    exact (coe_basisRestrictSupport_apply _ j).symm
  have eq : (cappedMatrix (d:=3) (W:=W) (L:=L) m hD c v (0:F) 0) =
      Matrix.of fun i j => A (b j) i := by
    ext i j
    change localConstraintCoordinatesAt m (0:F) 0 (SourceColumn.ofExponent j.val).polynomial i = _
    rw [eb j]
    rfl
  have eq' : (Matrix.of fun i (j : ↥(cappedExponents D 3 W L c v hD)) =>
        shiftedMap (F:=F) m (SourceColumn.ofExponent j.val).polynomial i) =
      Matrix.of fun i j => B (b j) i := by
    ext i j
    simp only [Matrix.of_apply]
    rw [eb j]
    rfl
  rw [eq,eq']
  have hA : (Matrix.of fun i j => A (b j) i).rank = Module.finrank F (LinearMap.range A) :=
    Matrix.rank_of_basis _ _
  have hB : (Matrix.of fun i j => B (b j) i).rank = Module.finrank F (LinearMap.range B) :=
    Matrix.rank_of_basis _ _
  rw [hA,hB]
  have ker : LinearMap.ker B ≤ LinearMap.ker A := by
    intro Q hQ
    change localConstraintCoordinatesAt m (0:F) 0 Q.val = 0
    rw [← LinearMap.mem_ker, ← normalizedLocalConstraintAt_ker_eq_coordinates,
      LinearMap.mem_ker]
    have hz : truncateLocalT m (bind₁ shifted Q.val) = 0 := by
      ext e
      rw [AddMonoidAlgebra.coeff_zero]
      exact congrFun (show B Q = 0 from hQ) e
    change truncateLocalT m (normalizedLocalSubstitution 3 (0:F) 0 Q.val) = 0
    rw [← restore_shifted]
    exact restore_zero m _ hz
  have := Submodule.finrank_mono ker
  have ha := A.finrank_range_add_finrank_ker
  have hb := B.finrank_range_add_finrank_ker
  omega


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
    · simpa [rows,Set.Finite.card_toFinset] using Fintype.card_le_of_injective _ (ri k).injective
    · simpa only [cols, Set.Finite.card_toFinset, Nat.card_eq_fintype_card] using Fintype.card_le_of_injective _ (ci k).injective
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

private theorem active {D W m c v : ℕ} {L : ℝ} (hD : 0 < D)
    (i : LT) (j : ↥(cappedExponents D 3 W L c v hD))
    (nz : shiftedMap (F:=F) m (SourceColumn.ofExponent j.val).polynomial i ≠ 0) :
    jet i = total j.val ∧
      i (localT 3) + deriv j.val = j.val none + total j.val + response i ∧
      i (localT 3) < m ∧ err i ≤ c := by
  let s := SourceColumn.ofExponent j.val
  let P := sourceMonomial (R:=F) s.x s.y₀ s.higher
  have he : (truncateLocalT m (bind₁ shifted P)).coeff i ≠ 0 := by
    unfold P
    rw [← SourceColumn.polynomial_eq_sourceMonomial]
    exact nz
  rw [coeff_truncateLocalT] at he
  split at he
  · rename_i hm
    have hc : err i ≤ c := by
      have h := (monomial_le_degreeOf (localE 3) (mem_support_iff.mpr he)).trans
        (error_cap s.x s.y₀ s.higher)
      exact h.trans (mem_cappedExponents.mp j.property).2.1
    have h₁ := ((sourceMonomial_isWeightedHomogeneous_jetDegreeWeight (R:=F) s.x s.y₀ s.higher).bind₁
      jet_shifted) he
    have h₂ := ((sourceMonomial_isWeightedHomogeneous (R:=F) src s.x s.y₀ s.higher).bind₁
      weight_shifted) he
    refine ⟨?_, ?_, hm, hc⟩ <;>
      simp only [Finsupp.weight_eq_sum,Fintype.sum_option,Fin.sum_univ_three] at h₁ h₂ <;>
      simp [s,SourceColumn.ofExponent, localJetDegreeWeight,src,dst,deriv,response,
        jet,total,col0,col1,col2,col3,err,first,second,third,localE,localAux,localY,
        localT,Nat.add_assoc] at h₁ h₂ ⊢ <;> omega
  · contradiction

private def rowSet (m W t z c : ℕ) : Set LT :=
  {i | jet i = t ∧ i (localT 3) + W = z+t+response i ∧ i (localT 3) < m ∧ err i ≤ c}

private def columnSet {D W c v : ℕ} {L : ℝ} (hD : 0<D) (t z : ℕ) :
    Set ↥(cappedExponents D 3 W L c v hD) :=
  {j | total j.val = t ∧ j.val none + W = z+deriv j.val}

private def rowEncoding (m W t z c : ℕ) :
    rowSet m W t z c ↪ CapSlice3 t (W-(z+t)) (W+m-(z+t)) c where
  toFun i :=
    ⟨(second i.val, third i.val, err i.val), by
      obtain ⟨ht,hz,hl,hc⟩ := i.property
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
    have it := i.property.1
    have jt := j.property.1
    have iz := i.property.2.1
    have jz := j.property.2.1
    dsimp [jet,response] at it jt iz jz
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

/-- The order-three block budget with the row and column sides capped by `b₃ ≤ c`, over the jet degrees
`t ≤ v`. -/
def outputBudget (m W v c : ℕ) : ℕ :=
  ∑ t ∈ range (v+1), ∑ z ∈ range (W+m),
    min (capBelow3 t (W+m-(z+t)) c - capBelow3 t (W-(z+t)) c)
      (capBelow3 t (W+1) c - capBelow3 t (W-z) c)

/-- Over every field, the capped origin matrix has rank at most `outputBudget m W v c`. -/
theorem output_rank {F : Type} [Field F] {D W m c v : ℕ} {L : ℝ} (hD : 0 < D) :
    (cappedMatrix (d := 3) (W := W) (L := L) m hD c v (0:F) 0).rank ≤
      outputBudget m W v c := by
  apply (reduce_rank hD).trans
  let G := range (v+1) ×ˢ range (W+m)
  apply (encoded_cover _ G (fun k => rowSet m W k.1 k.2 c) (fun k => columnSet hD k.1 k.2)
    _ _ (fun k => rowEncoding m W k.1 k.2 c) (fun k => columnEncoding hD k.1 k.2) ?_).trans
  · simp [G,outputBudget,Finset.sum_product,card_capSlice3]
  · intro i j nz
    obtain ⟨ht,hz,hm,hc⟩ := active hD i j nz
    let t := total j.val
    let z := j.val none + W - deriv j.val
    have hel := mem_cappedExponents.mp j.property
    have hj := hel.1.1
    rw [deriv_eq] at hj
    have ht' := hel.2.2
    rw [total_eq] at ht'
    refine ⟨(t,z), ?_, ?_, ?_⟩
    · simp only [G,mem_product,mem_range,t,z]; omega
    · change jet i = t ∧ _
      exact ⟨ht,by dsimp [z,t]; omega,hm,hc⟩
    · exact ⟨rfl,by dsimp [z]; omega⟩

#print axioms output_rank

/-- The capped block budget through `fastBelow3`, restricted to blocks with a nonempty row
range. -/
def fastOutput (m W v c : ℕ) : ℕ :=
  sumTo (fun t => sumTo (fun z =>
    min (fastCap3 t (W+m-(z+t)) c - fastCap3 t (W-(z+t)) c)
      (fastCap3 t (W+1) c - fastCap3 t (W-z) c)) (W+m-t)) (v+1)

theorem fastOutput_eq {m W v c : ℕ} (hv : v ≤ 320) (hW : W+m < 216) (hm : 1 ≤ m) :
    fastOutput m W v c = outputBudget m W v c := by
  rw [fastOutput, sumTo_eq, outputBudget]
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  rw [sumTo_eq, ← sum_subset (range_mono (Nat.sub_le (W+m) t)) ?_]
  · apply sum_congr rfl
    intro z hz
    rw [mem_range] at hz
    rw [capBelow3_eq_fast c (by omega) (by omega),
      capBelow3_eq_fast c (by omega) (by omega),
      capBelow3_eq_fast c (by omega) (by omega), capBelow3_eq_fast c (by omega) (by omega)]
  · intro z _ hz
    rw [mem_range, not_lt] at hz
    simp only [show W+m-(z+t) = 0 by omega, capBelow3_zero, Nat.zero_sub, Nat.zero_min]

/-- The arithmetic side conditions under which a capped profile certifies the list budget `B`.
No jet-cap condition is needed: the truncation bounds the jet degree by `v`. -/
structure OutputSound (p : CapProfile) (B : ℕ) : Prop where
  kA : p.k ≤ p.A
  An : p.A ≤ 2^30
  four : 4 ≤ p.k
  kn : p.k ≤ 2^30
  vn : p.v < 2^30
  block : outputBudget p.m p.W p.v p.c = p.r
  source : capSourceBudget (p.k-1) (p.m*p.A) p.W p.v p.c = p.N
  surplus : 2^30*p.r < p.N
  budget : tieredSum (2^30) p.A p.k p.k p.v p.c 3 ≤ (B:ℚ)

/-- Over characteristic zero or characteristic at least `2^30`, on every injective domain of
size `2^30`, every Reed–Solomon list at the closed profile radius has at most `B` members. -/
theorem OutputSound.scalar {p : CapProfile} {B : ℕ} (h : OutputSound p B) {F : Type} [Field F]
    (hchar : ringChar F = 0 ∨ 2^30 ≤ ringChar F) (dom : Fin (2^30) ↪ F) :
    Code.Lambda (code dom p.k : Set (Fin (2^30) → F)) (1-(p.A:ℝ)/2^30) ≤ (B:ℕ∞) := by
  classical
  let g : ℝ := ((p.A-p.k:ℕ):ℝ)/2^30
  have hD : 0<p.k-1 := by have := h.four; omega
  have rank := output_rank (F := F) (m := p.m) (W := p.W) (c := p.c) (v := p.v)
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
theorem OutputSound.all_width {p : CapProfile} {B : ℕ} (h : OutputSound p B) {q : ℕ}
    [Fact q.Prime] (dom : Fin (2^30) ↪ ZMod q) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom p.k : Set (Fin (2^30) → ZMod q))) (1-(p.A:ℝ)/2^30) ≤ (B:ℕ∞) := by
  let φ := algebraMap (ZMod q) (RatFunc (ZMod q))
  have hq : 2^30≤q := by simpa using Fintype.card_le_of_injective dom dom.injective
  have ch : ringChar (RatFunc (ZMod q))=q := ringChar.eq _ q
  exact (Lambda_interleaved_le_ratFunc dom _ width _).trans
    (h.scalar (Or.inr (hq.trans_eq ch.symm)) (dom.trans ⟨φ,φ.injective⟩))

#print axioms fastOutput_eq
#print axioms OutputSound.all_width

end
end ProximityGap.LastJetOutput
