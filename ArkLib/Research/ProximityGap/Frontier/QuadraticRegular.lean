/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ForwardExpand
import ArkLib.Research.ProximityGap.Frontier.GradedTop
import ArkLib.Research.ProximityGap.Frontier.ForwardSum
import ArkLib.Research.ProximityGap.Frontier.GradedSeparant
import ArkLib.Research.ProximityGap.Frontier.GradedTight

/-! # Regular quadratic interpolation from the original polynomial -/

noncomputable section
/-! ## Extracting the weight-eight coefficient family

Group the actual monomials by the four positive-slot exponents. Each
coefficient is a polynomial in the parameter and zeroth jet. If all
coefficients vanished at a parameter value, the corresponding linear
parameter factor would divide the original differential polynomial.
-/
set_option autoImplicit false
open Finset PolynomialDifferential MvPolynomial
namespace ProximityGap.GradedChart
open TraceBands TraceBands.Quadratic GradedQuotient TriangularContact

variable {K : Type} [Field K] (G : DifferentialPolynomial K 4)

private def slotKey (e : JetVariable 4 →₀ ℕ) : Key :=
  ⟨e (some 1),e (some 2),e (some 3),e (some 4)⟩

def blockExponent (f : Key) (a j : ℕ) : JetVariable 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun
  | none => a
  | some i => ![j,f.i,f.j,f.a,f.r] i

private theorem slot_block (f : Key) (a j : ℕ) :
    slotKey (blockExponent f a j) = f := by
  simp [slotKey,blockExponent]

private theorem block_slot (e : JetVariable 4 →₀ ℕ) :
    blockExponent (slotKey e) (e none) (e (some 0)) = e := by
  ext i
  cases i with
  | none => simp [blockExponent]
  | some i => fin_cases i <;> simp [blockExponent,slotKey]

def block (f : Key) : Polynomial (Polynomial K) :=
  ∑ e ∈ G.support, if slotKey e = f then
    Polynomial.monomial (e (some 0)) (Polynomial.monomial (e none) (G.coeff e)) else 0

theorem block_coeff (f : Key) (j a : ℕ) :
    ((block G f).coeff j).coeff a = G.coeff (blockExponent f a j) := by
  classical
  simp only [block, Polynomial.finsetSum_coeff]
  rw [sum_eq_single (blockExponent f a j)]
  · simp [blockExponent,slotKey]
  · intro e _ hne
    by_cases h : slotKey e = f
    · rw [ite_eq_left h, Polynomial.coeff_monomial, Finsupp.single_apply]
      split_ifs with hj
      · rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right]
        intro ha
        apply hne
        have he := block_slot e
        rw [h,ha,hj] at he
        exact he.symm
      · exact Polynomial.coeff_zero _
    · simp [h]
  · intro h
    have hz : G.coeff (blockExponent f a j) = 0 := by
      simpa only [MvPolynomial.mem_support_iff,not_not] using h
    simp [hz]

theorem block_top : block G top = topBlock G := by
  apply Polynomial.ext
  intro j
  apply Polynomial.ext
  intro a
  rw [block_coeff,top_coeff]
  rfl

private theorem part_single (f : Key) (j a : ℕ) (c : K) :
    part (Polynomial.monomial j (Polynomial.monomial a c)) f =
      monomial (blockExponent f a j) c := by
  simp only [part,embed,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial,
    C_mul_X_pow_eq_monomial,← monomial_add_single]
  apply congrArg (fun e : JetVariable 4 →₀ ℕ => monomial e c)
  ext i
  cases i with
  | none => simp [blockExponent]
  | some i => fin_cases i <;> simp [blockExponent]

private theorem part_block (f : Key) :
    part (block G f) f = ∑ e ∈ G.support,
      if slotKey e = f then monomial e (G.coeff e) else 0 := by
  unfold block
  rw [show ∀ s : Finset (JetVariable 4 →₀ ℕ),
      ∀ P : (JetVariable 4 →₀ ℕ) → Polynomial (Polynomial K),
      part (∑ i ∈ s, P i) f = ∑ i ∈ s, part (P i) f from
        fun s P => by simp only [part,embed,map_sum,Finset.sum_mul]]
  apply sum_congr rfl
  intro e _
  by_cases h : slotKey e = f
  · rw [ite_eq_left h,ite_eq_left h,part_single,← h,block_slot]
  · simp [h,part,embed]

theorem sum_parts (hw : weightedTotalDegree orderWt G ≤ 8) :
    G = ∑ f ∈ board, part (block G f) f := by
  simp only [part_block]
  rw [Finset.sum_comm]
  refine G.as_sum.trans ?_
  apply sum_congr rfl
  intro e he
  have h : e.weight orderWt ≤ 8 := (Finset.le_sup (f := Finsupp.weight orderWt) he).trans hw
  rw [order_eq] at h
  have hb : slotKey e ∈ board := (mem_board _).mpr h
  simp [hb]

theorem block_degree (hd : weightedTotalDegree jetDegreeWeight G ≤ 16)
    (f : Key) (hf : block G f ≠ 0) :
    (block G f).natDegree + len f ≤ 16 := by
  let j := (block G f).natDegree
  let a := ((block G f).coeff j).natDegree
  have hj : (block G f).coeff j ≠ 0 := by
    rw [show j = (block G f).natDegree from rfl, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf
  have he : blockExponent f a j ∈ G.support := by
    rw [MvPolynomial.mem_support_iff,← block_coeff]
    exact (show ((block G f).coeff j).coeff a ≠ 0 from by
      unfold a
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hj)
  have h := (Finset.le_sup (f := Finsupp.weight jetDegreeWeight) he).trans hd
  rw [total_eq] at h
  exact h

private theorem embed_dvd (P : Polynomial (Polynomial K)) (a : K)
    (h : P.map (Polynomial.evalRingHom a) = 0) :
    X none - C a ∣ embed P := by
  let φ : Polynomial K →+* DifferentialPolynomial K 4 := Polynomial.eval₂RingHom C (X none)
  change X none - C a ∣ P.eval₂ φ (X (some 0))
  rw [Polynomial.eval₂_eq_sum,Polynomial.sum_def]
  apply Finset.dvd_sum
  intro j _
  have hz := congrArg (fun Q : Polynomial K => Q.coeff j) h
  have hd : Polynomial.X - Polynomial.C a ∣ P.coeff j := by
    apply Polynomial.dvd_iff_isRoot.mpr
    simpa [Polynomial.IsRoot,Polynomial.coeff_map] using hz
  apply dvd_mul_of_dvd_left
  have ht : φ (Polynomial.X - Polynomial.C a) = X none - C a := by
    rw [map_sub]
    simp [φ]
  rw [← ht]
  exact map_dvd φ hd

theorem primitive_block (hw : weightedTotalDegree orderWt G ≤ 8)
    (hd : weightedTotalDegree jetDegreeWeight G ≤ 16) (a : K) (hp : ¬ X none - C a ∣ G) :
    ∃ f : Key, wt f ≤ 8 ∧ (block G f).natDegree + len f ≤ 16 ∧
      (block G f).map (Polynomial.evalRingHom a) ≠ 0 := by
  by_contra he
  apply hp
  rw [sum_parts G hw]
  apply Finset.dvd_sum
  intro f hf
  have hz : (block G f).map (Polynomial.evalRingHom a) = 0 := by
    by_contra h
    exact he ⟨f,(mem_board f).mp hf,block_degree G hd f (by intro e; simp [e] at h),h⟩
  unfold part
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (embed_dvd _ a hz) _) _) _) _

#print axioms block_top
#print axioms sum_parts
#print axioms block_degree
#print axioms primitive_block
end ProximityGap.GradedChart
end

noncomputable section
/-! ## The forward contact equations from the original differential polynomial

The translated bivariate blocks are read directly from the original
polynomial. Every summand has all four binomial factors. Cancellation
takes place after summing over the positive-slot support.
-/
set_option autoImplicit false
open Finset MvPolynomial PolynomialDifferential ReedSolomon ReedSolomon.HiddenDerivative
open Polynomial (taylor)
namespace ProximityGap.GradedChart
open TraceBands TraceBands.Quadratic GradedQuotient

variable {K : Type} [Field K]

set_option maxHeartbeats 900000 in
theorem read_part (x y : K) (B : Key → Polynomial (Polynomial K))
    (f k : Key) (q d : ℕ) :
    (forward x y (part (B f) f)).coeff (index (q,d,k.i,k.j,k.a,k.r)) =
      (Forward.ways k f : K) *
        if len f ≤ d + len k ∧ d + len k + wt k ≤ q + wt f then
          Forward.translated B x y f (q + wt f - (d + len k + wt k)) (d + len k - len f)
        else 0 := by
  let P := taylor (Polynomial.C y) (B f)
  let U := fun j => (taylor x (P.coeff j)).support
  have hc (u j : ℕ) (hne : Forward.translated B x y f u j ≠ 0) :
      j ∈ P.support ∧ u ∈ U j := by
    change (taylor x (P.coeff j)).coeff u ≠ 0 at hne
    refine ⟨Polynomial.mem_support_iff.mpr ?_, Polynomial.mem_support_iff.mpr hne⟩
    intro hz
    simp [hz] at hne
  rw [expand_part,← select_term f k q d P.support U (Forward.translated B x y f) hc]
  simp only [coeff_sum,coeff_monomial,index_inj.eq_iff,choices,sum_product,readTerm,
    U,P,Forward.translated]

theorem read_block (G : DifferentialPolynomial K 4) (hw : weightedTotalDegree orderWt G ≤ 8)
    (x y : K) (q d : ℕ) (k : Key) :
    (forward x y G).coeff (index (q,d,k.i,k.j,k.a,k.r)) =
      quadraticOutput (block G) x y q d k := by
  conv_lhs => rw [sum_parts G hw,map_sum,coeff_sum]
  exact sum_congr rfl fun f _ => read_part x y (block G) f k q d

theorem contact_block (G : DifferentialPolynomial K 4) (hw : weightedTotalDegree orderWt G ≤ 8)
    (x y : K) (g : ℕ) (hc : SatisfiesLocalConstraints g x y G) :
    QuadraticContact (block G) x y g := by
  intro q d k hq
  rw [← read_block G hw]
  exact vanish x y G g hc _ hq

#print axioms read_part
#print axioms contact_block
end ProximityGap.GradedChart
end

noncomputable section
/-! ## Interpolating tight regular messages from the original equation

Primitivity bounds local contact by 24, so the greatest admissible
order through 24 is the exact order. Individual witnesses of tightness
may use different orders on the same point. The greatest order dominates
all such witnesses, and regularity supplies its upper budget. A positive
three-moment margin is still required.
-/
set_option autoImplicit false
open Finset ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial
namespace ProximityGap.GradedQuotient
open GradedCurvature GradedChart TraceBands TraceBands.Quadratic

variable {K : Type} [Field K] (G : DifferentialPolynomial K 4)

open Classical in
def siteOrder (a y : K) : ℕ :=
  Nat.findGreatest (fun n => SatisfiesLocalConstraints n a y G) 24

theorem siteOrder_contact (a y : K) :
    SatisfiesLocalConstraints (siteOrder G a y) a y G := by
  classical
  apply Nat.findGreatest_spec (P := fun n => SatisfiesLocalConstraints n a y G) (Nat.zero_le 24)
  rw [contact_iff,pow_zero]
  exact one_dvd _

theorem le_siteOrder (hw : MvPolynomial.weightedTotalDegree orderWt G ≤ 8)
    (hd : MvPolynomial.weightedTotalDegree jetDegreeWeight G ≤ 16)
    (a y : K) (hp : ¬ MvPolynomial.X none - MvPolynomial.C a ∣ G) (n : ℕ)
    (hc : SatisfiesLocalConstraints n a y G) :
    n ≤ siteOrder G a y := by
  classical
  obtain ⟨e,he,hdeg,hne⟩ := primitive_block G hw hd a hp
  have hn := primitive_cap (contact_block G hw a y n hc) he hdeg hne
  exact Nat.le_findGreatest (P := fun m => SatisfiesLocalConstraints m a y G) hn hc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1800000 in
theorem interpolate_regular
    (x : ι ↪ K) (z : K → K) (hn : Fintype.card ι = 1073741824)
    (hchar : ∀ d : ℕ, 0 < d → d ≤ 14 → (d : K) ≠ 0)
    {h V t : ℝ} {T : ℕ} (hb : Band h T V t) (hv : 0 < V) (hv' : V ≤ 1/1000)
    (hd : MvPolynomial.weightedTotalDegree jetDegreeWeight G ≤ 16)
    (hw : MvPolynomial.weightedTotalDegree orderWt G ≤ 8)
    (hq : 2 ≤ MvPolynomial.weightedTotalDegree lastWt G)
    {lo : ℕ} (hl : lo ≤ (topBlock G).natDegree) (hh : ((topBlock G).natDegree : ℝ) ≤ h)
    (hp : ∀ i, ¬ MvPolynomial.X none - MvPolynomial.C (x i) ∣ G)
    (L : Finset K[X]) (H : K[X] → Finset ι)
    (hsize : ∀ f ∈ L, (H f).card = 723145000)
    (hmsg : ∀ f ∈ L, f.natDegree ≤ 536870911 ∧ ∀ i ∈ H f, f.eval (x i) = z (x i))
    (hreg : ∀ f ∈ L, differentialSpecialization (separant G 4) f ≠ 0)
    (htight : ∀ f ∈ L, ∃ g : ι → ℕ,
      (∀ i ∈ H f, SatisfiesLocalConstraints (g i) (x i) (z (x i)) G) ∧
      differentialWeightedDegree 536870911 G + 186274093 ≤ (∑ i ∈ H f, g i) + T)
    (D : Finset Tuple) (hD : ∀ d : Tuple, d.wt ≤ 69216 → d.r ≤ 9216 → d ∈ D)
    (hm : Margin (adaptiveWindow V) ⟨lo+2,8,2,3*lo+10⟩ (adaptivePrice D V)) :
    L.card ≤ (topBlock G).natDegree ∨
    ∃ E : Finset K[X], E ⊆ L ∧ E.card ≤ (topBlock G).natDegree ∧
      ∃ i < 9217, ∃ Q ∈ windowSpace (adaptiveWindow V) G i 0,
        ¬ G ∣ Q ∧ ∀ f ∈ L, f ∉ E → differentialSpecialization Q f = 0 := by
  let g := fun a => siteOrder G a (z a)
  have hc (a : K) : SatisfiesLocalConstraints (g a) a (z a) G := siteOrder_contact G a (z a)
  have hmax (i : ι) : ¬ SatisfiesLocalConstraints (g (x i)+1) (x i) (z (x i)) G := by
    intro he
    exact (Nat.lt_succ_self (g (x i))).not_ge (le_siteOrder G hw hd _ _ (hp i) _ he)
  have ht (f : K[X]) (hf : f ∈ L) : differentialWeightedDegree 536870911 G + 186274093 ≤
      (∑ i ∈ H f, g (x i)) + T := by
    obtain ⟨u,hu,hb'⟩ := htight f hf
    exact hb'.trans (Nat.add_le_add_right (sum_le_sum fun i hi =>
      le_siteOrder G hw hd (x i) (z (x i)) (hp i) (u i) (hu i hi)) _)
  have hpay (f : K[X]) (hf : f ∈ L) : (∑ i ∈ H f, g (x i)) ≤
      differentialWeightedDegree 536870911 G + 186274093 := by
    have h := regular_payment G f (H f) x (fun i => z (x i)) (fun i => g (x i)) x.injective
      (hmsg f hf).1 (hmsg f hf).2 (fun i _ => hc (x i)) (hreg f hf)
    rw [hsize f hf] at h
    omega
  refine interpolate_tight x z g hn hchar hb hv hv' G hd hw hq hl hh (block_top G)
    (fun a _ => contact_block G hw a (z a) (g a) (hc a)) ?_ (fun i => hc (x i))
    hmax L H hsize hmsg ht hpay D hD hm
  intro a ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
  exact primitive_block G hw hd (x i) (hp i)

#print axioms siteOrder_contact
#print axioms le_siteOrder
#print axioms interpolate_regular
end ProximityGap.GradedQuotient
end

noncomputable section
/-! ## The four tight quadratic bands at half rate

The remaining numerical comparison is a closed proposition on four
fixed cells. Each uses precisely the positive tuples of weight at most
69216 with fourth exponent at most 9216. No evaluation of these large
moment and rank sums is claimed here.
-/
set_option autoImplicit false
open Finset ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial
namespace ProximityGap.GradedQuotient
open GradedCurvature

open Classical in
def tupleWindow (W C : ℕ) : Finset Tuple :=
  let s := range (W+1)
  ((s ×ˢ s ×ˢ s ×ˢ range (C+1)).image fun p =>
    (⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩ : Tuple)).filter fun d => d.wt ≤ W

theorem mem_tupleWindow (W C : ℕ) (d : Tuple) :
    d ∈ tupleWindow W C ↔ d.wt ≤ W ∧ d.r ≤ C := by
  classical
  simp only [tupleWindow,mem_filter]
  constructor
  · rintro ⟨hm,hw⟩
    obtain ⟨⟨i,j,a,r⟩,ht,rfl⟩ := mem_image.mp hm
    simp only [mem_product,mem_range] at ht
    exact ⟨hw,Nat.le_of_lt_succ ht.2.2.2⟩
  · rintro ⟨hw,hr⟩
    refine ⟨mem_image.mpr ⟨(d.i,d.j,d.a,d.r),?_,rfl⟩,hw⟩
    simp only [mem_product,mem_range]
    unfold Tuple.wt at hw
    omega

@[irreducible] def adaptiveTuples : Finset Tuple := tupleWindow 69216 9216

theorem mem_adaptiveTuples (d : Tuple) :
    d ∈ adaptiveTuples ↔ d.wt ≤ 69216 ∧ d.r ≤ 9216 := by
  unfold adaptiveTuples
  exact mem_tupleWindow _ _ d

structure Schedule where
  lo : ℕ
  gap : ℕ
  V : ℝ

def band11 : Schedule := ⟨10,17800000,61/100000⟩
def band12 : Schedule := ⟨12,14000000,47/100000⟩
def band13 : Schedule := ⟨13,11000000,38/100000⟩
def band14 : Schedule := ⟨14,8000000,31/100000⟩

def chooseBand (d : ℕ) : Schedule :=
  if d ≤ 11 then band11 else if d ≤ 12 then band12 else if d ≤ 13 then band13 else band14

def Schedule.surplus (s : Schedule) : Prop :=
  Margin (adaptiveWindow s.V) ⟨s.lo+2,8,2,3*s.lo+10⟩ (adaptivePrice adaptiveTuples s.V)

def FourMargins : Prop :=
  band11.surplus ∧ band12.surplus ∧ band13.surplus ∧ band14.surplus

theorem select_band {d : ℕ} (hl : 10 ≤ d) (hu : d ≤ 14) (hm : FourMargins) :
    let s := chooseBand d
    s.surplus ∧ s.lo ≤ d ∧ 0 < s.V ∧ s.V ≤ 1/1000 ∧
      ∃ t : ℝ, Band (max 11 (d : ℝ)) s.gap s.V t := by
  obtain ⟨m₁,m₂,m₃,m₄⟩ := hm
  obtain ⟨b₁,b₂,b₃,b₄⟩ := GradedCurvature.bands
  by_cases hd : d ≤ 11
  · have hx : (d : ℝ) ≤ 11 := by exact_mod_cast hd
    simp only [chooseBand,ite_eq_left hd,max_eq_left hx]
    refine ⟨m₁,hl,?_,?_,7147/1000000,?_⟩
    · norm_num [band11]
    · norm_num [band11]
    · simpa only [band11,Nat.cast_ofNat] using b₁
  by_cases hd' : d ≤ 12
  · have : d = 12 := by omega
    subst d
    refine ⟨m₂,le_rfl,?_,?_,5610/1000000,?_⟩
    · norm_num [chooseBand,band12]
    · norm_num [chooseBand,band12]
    · simpa only [show chooseBand 12 = band12 by rfl,band12,Nat.cast_ofNat,
        max_eq_right (by norm_num : (11:ℝ) ≤ 12)] using b₂
  by_cases hd'' : d ≤ 13
  · have : d = 13 := by omega
    subst d
    refine ⟨m₃,le_rfl,?_,?_,4665/1000000,?_⟩
    · norm_num [chooseBand,band13]
    · norm_num [chooseBand,band13]
    · simpa only [show chooseBand 13 = band13 by rfl,band13,Nat.cast_ofNat,
        max_eq_right (by norm_num : (11:ℝ) ≤ 13)] using b₃
  have : d = 14 := by omega
  subst d
  refine ⟨m₄,le_rfl,?_,?_,3917/1000000,?_⟩
  · norm_num [chooseBand,band14]
  · norm_num [chooseBand,band14]
  · simpa only [show chooseBand 14 = band14 by rfl,band14,Nat.cast_ofNat,
      max_eq_right (by norm_num : (11:ℝ) ≤ 14)] using b₄

variable {K : Type} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1800000 in
theorem interpolate_four_bands (hm : FourMargins) (G : DifferentialPolynomial K 4)
    (x : ι ↪ K) (z : K → K) (hn : Fintype.card ι = 1073741824)
    (hchar : ∀ d : ℕ, 0 < d → d ≤ 14 → (d : K) ≠ 0)
    (hd : MvPolynomial.weightedTotalDegree jetDegreeWeight G ≤ 16)
    (hw : MvPolynomial.weightedTotalDegree orderWt G ≤ 8)
    (hq : 2 ≤ MvPolynomial.weightedTotalDegree lastWt G)
    (hl : 10 ≤ (topBlock G).natDegree)
    (hp : ∀ i, ¬ MvPolynomial.X none - MvPolynomial.C (x i) ∣ G)
    (L : Finset K[X]) (H : K[X] → Finset ι)
    (hsize : ∀ f ∈ L, (H f).card = 723145000)
    (hmsg : ∀ f ∈ L, f.natDegree ≤ 536870911 ∧ ∀ i ∈ H f, f.eval (x i) = z (x i))
    (hreg : ∀ f ∈ L, differentialSpecialization (separant G 4) f ≠ 0)
    (htight : ∀ f ∈ L, ∃ g : ι → ℕ,
      (∀ i ∈ H f, SatisfiesLocalConstraints (g i) (x i) (z (x i)) G) ∧
      differentialWeightedDegree 536870911 G + 186274093 ≤
        (∑ i ∈ H f, g i) + (chooseBand (topBlock G).natDegree).gap) :
    L.card ≤ (topBlock G).natDegree ∨
    ∃ E : Finset K[X], E ⊆ L ∧ E.card ≤ (topBlock G).natDegree ∧
      ∃ i < 9217, ∃ Q ∈ windowSpace (adaptiveWindow (chooseBand (topBlock G).natDegree).V) G i 0,
        ¬ G ∣ Q ∧ ∀ f ∈ L, f ∉ E → differentialSpecialization Q f = 0 := by
  obtain ⟨hs,hlo,hv,hv',t,hb⟩ := select_band hl (top_degree G hd) hm
  exact interpolate_regular G x z hn hchar hb hv hv' hd hw hq hlo (le_max_right _ _) hp
    L H hsize hmsg hreg htight adaptiveTuples (fun d hw hr => (mem_adaptiveTuples d).mpr ⟨hw,hr⟩) hs

#print axioms mem_adaptiveTuples
#print axioms select_band
#print axioms interpolate_four_bands
end ProximityGap.GradedQuotient
end
