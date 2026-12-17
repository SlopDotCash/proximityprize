/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertComap
import ArkLib.ToMathlib.RingTheory.MvPolynomial.MonomialMap
import ArkLib.Data.MvPolynomial.WeightAtMost

/-! # The index-capped monomial region in joint second-order coordinates

Coordinates `Z = none` and `Y₀, Y₁, Y₂ = some 0, some 1, some 2`. The region
`region a B c` consists of the exponents with challenge degree at most `a`, total jet degree at
most `B` and index `b₁ + 2 b₂` at most `c`. This is the affine monomial embedding of step 1b of
`sponsor-mca-interpolation-progress.md` (§2), specialised to what the pinned incidence count
uses: no projective Bézout, only

* `exists_lift`: with an even index cap `2g ≤ B`, every exponent of `region (l a) (l B) (2 l g)`
  is a sum of `l` exponents of `region a B (2g)` (integer decomposition), so a polynomial
  supported there is the image of a polynomial of total degree at most `l`;
* `ncard_region`: `|region a B (2G)| = (a+1)(G+1)²(B+1-G)` for `2G ≤ B`;
* `affineDegree_comap_region_le`: a nonzero `p` supported in `region h t (2w)` pulls back along
  the monomial map of `region α β (2g)` to an ideal of affine degree at most
  `regionDegree α β g h t w = 6 (h g² (β-g) + α g (2wβ + tg - 3wg))`, the leading term of the
  exact lattice-count difference, and the same bound holds for the sum over its minimal primes
  (`sum_affineDegree_minimalPrimes_comap_region_le`).

No threshold is claimed here.
-/

set_option autoImplicit false

namespace ProximityGap.S16L30Region

open MvPolynomial Finset Filter
open scoped Pointwise

noncomputable section

/-- The index-capped region. -/
def region (a B c : ℕ) : Set (Option (Fin 3) →₀ ℕ) :=
  {m | m none ≤ a ∧ m (some 0) + m (some 1) + m (some 2) ≤ B ∧ m (some 1) + 2 * m (some 2) ≤ c}

theorem mem_region {a B c : ℕ} {m : Option (Fin 3) →₀ ℕ} :
    m ∈ region a B c ↔ m none ≤ a ∧ m (some 0) + m (some 1) + m (some 2) ≤ B ∧
      m (some 1) + 2 * m (some 2) ≤ c := Iff.rfl

theorem zero_mem_region (a B c : ℕ) : (0 : Option (Fin 3) →₀ ℕ) ∈ region a B c := by
  simp [region]

theorem single_mem_region {a B c : ℕ} (ha : 0 < a) (hB : 0 < B) (hc : 2 ≤ c)
    (v : Option (Fin 3)) : Finsupp.single v 1 ∈ region a B c := by
  rcases v with _ | i
  · simp [region]
    omega
  · fin_cases i <;> simp [region] <;> omega

theorem region_add_subset (a B c a' B' c' : ℕ) :
    region a B c + region a' B' c' ⊆ region (a + a') (B + B') (c + c') := by
  rintro _ ⟨m, hm, m', hm', rfl⟩
  simp only [region, Set.mem_ofPred_eq, Finsupp.coe_add, Pi.add_apply] at *
  omega

theorem nsmul_region_subset (a B c N : ℕ) :
    N • region a B c ⊆ region (a * N) (B * N) (c * N) := by
  induction N with
  | zero =>
    rw [zero_smul, Set.zero_subset]
    exact zero_mem_region _ _ _
  | succ N ih =>
    rw [succ_nsmul, Nat.mul_succ, Nat.mul_succ, Nat.mul_succ]
    exact (Set.add_subset_add ih subset_rfl).trans (region_add_subset _ _ _ _ _ _)

theorem degree_eq (m : Option (Fin 3) →₀ ℕ) :
    m.degree = m none + m (some 0) + m (some 1) + m (some 2) := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_option, Fin.sum_univ_three]
  ring

theorem region_subset_degree (a B c : ℕ) : region a B c ⊆ {m | m.degree ≤ a + B} := by
  intro m hm
  simp only [Set.mem_ofPred_eq, degree_eq]
  obtain ⟨h1, h2, _⟩ := hm
  omega

instance region.finite (a B c : ℕ) : Finite (region a B c) :=
  ((Finsupp.finite_of_degree_le (a + B)).subset (region_subset_degree a B c)).to_subtype

/-! ### Coordinates -/

/-- The exponent with the four given coordinates. -/
def mk4 (c b₀ b₁ b₂ : ℕ) : Option (Fin 3) →₀ ℕ :=
  Finsupp.single none c + Finsupp.single (some 0) b₀ + Finsupp.single (some 1) b₁ +
    Finsupp.single (some 2) b₂

@[simp] theorem mk4_none (c b₀ b₁ b₂ : ℕ) : mk4 c b₀ b₁ b₂ none = c := by simp [mk4]
@[simp] theorem mk4_zero (c b₀ b₁ b₂ : ℕ) : mk4 c b₀ b₁ b₂ (some 0) = b₀ := by
  simp [mk4]
@[simp] theorem mk4_one (c b₀ b₁ b₂ : ℕ) : mk4 c b₀ b₁ b₂ (some 1) = b₁ := by
  simp [mk4]
@[simp] theorem mk4_two (c b₀ b₁ b₂ : ℕ) : mk4 c b₀ b₁ b₂ (some 2) = b₂ := by
  simp [mk4]

theorem eq_mk4 (m : Option (Fin 3) →₀ ℕ) :
    m = mk4 (m none) (m (some 0)) (m (some 1)) (m (some 2)) := by
  ext v
  rcases v with _ | i
  · simp
  · fin_cases i <;> simp

/-! ### Integer decomposition -/

/-- An exponent of the `(l+1)`-fold region splits off one exponent of the region. -/
theorem split_exponent {a B g l : ℕ} (hg : 2 * g ≤ B) {m : Option (Fin 3) →₀ ℕ}
    (h : m ∈ region ((l + 1) * a) ((l + 1) * B) ((l + 1) * (2 * g))) :
    ∃ m₁ ∈ region a B (2 * g), ∃ m₂ ∈ region (l * a) (l * B) (l * (2 * g)), m = m₁ + m₂ := by
  obtain ⟨h0, h1, h2⟩ := h
  simp only [add_mul, one_mul] at h0 h1 h2
  have hlB : l * (2 * g) ≤ l * B := Nat.mul_le_mul_left _ hg
  obtain ⟨pz, hpz⟩ : ∃ x, x = min (m none) a := ⟨_, rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ x, x = min (m (some 2)) g := ⟨_, rfl⟩
  obtain ⟨p₁, hp₁⟩ : ∃ x, x = min (m (some 1)) (2 * g - 2 * p₂) := ⟨_, rfl⟩
  obtain ⟨p₀, hp₀⟩ : ∃ x, x = min (m (some 0)) (B - p₁ - p₂) := ⟨_, rfl⟩
  refine ⟨mk4 pz p₀ p₁ p₂, ?_, mk4 (m none - pz) (m (some 0) - p₀) (m (some 1) - p₁)
    (m (some 2) - p₂), ?_, ?_⟩
  · simp only [mem_region, mk4_none, mk4_zero, mk4_one, mk4_two]
    omega
  · simp only [mem_region, mk4_none, mk4_zero, mk4_one, mk4_two]
    omega
  · rw [eq_mk4 m]
    ext v
    rcases v with _ | i
    · simp only [Finsupp.coe_add, Pi.add_apply, mk4_none]
      omega
    · fin_cases i
      · simp only [Finsupp.coe_add, Pi.add_apply, Fin.zero_eta, mk4_zero]; omega
      · simp only [Finsupp.coe_add, Pi.add_apply, Fin.mk_one, mk4_one]; omega
      · simp only [Finsupp.coe_add, Pi.add_apply, Fin.reduceFinMk, mk4_two]; omega

variable {R : Type*} [CommSemiring R] [Nontrivial R]

/-- Every monomial of the `l`-fold region is the image of a product of `l` embedding variables. -/
theorem exists_monomial_lift (a B g : ℕ) (hg : 2 * g ≤ B) :
    ∀ (l : ℕ) (m : Option (Fin 3) →₀ ℕ), m ∈ region (l * a) (l * B) (l * (2 * g)) →
      ∃ q : MvPolynomial (region a B (2 * g)) R, q.totalDegree ≤ l ∧
        monomialMap R (region a B (2 * g)) q = monomial m 1
  | 0, m, h => by
    refine ⟨1, by simp, ?_⟩
    have hm : m = 0 := by
      obtain ⟨h0, h1, _⟩ := h
      rw [eq_mk4 m]
      simp only [zero_mul] at h0 h1
      have e0 : m none = 0 := by omega
      have e1 : m (some 0) = 0 := by omega
      have e2 : m (some 1) = 0 := by omega
      have e3 : m (some 2) = 0 := by omega
      rw [e0, e1, e2, e3]
      simp [mk4]
    rw [hm, map_one, ← C_apply, map_one]
  | l + 1, m, h => by
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := split_exponent hg h
    obtain ⟨q, hq, hmap⟩ := exists_monomial_lift a B g hg l m₂ hm₂
    refine ⟨X ⟨m₁, hm₁⟩ * q, ?_, ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      omega
    · rw [map_mul, monomialMap_X, hmap, monomial_mul_monomial, one_mul]

/-- A polynomial supported in the `l`-fold region has a preimage of total degree at most `l`. -/
theorem exists_lift (a B g l : ℕ) (hg : 2 * g ≤ B) (P : MvPolynomial (Option (Fin 3)) R)
    (hP : P ∈ restrictSupport R (region (l * a) (l * B) (l * (2 * g)))) :
    ∃ P' : MvPolynomial (region a B (2 * g)) R, P'.totalDegree ≤ l ∧
      monomialMap R (region a B (2 * g)) P' = P := by
  classical
  choose q hq hmap using fun m : P.support => exists_monomial_lift (R := R) a B g hg l m.1
    (hP m.2)
  refine ⟨∑ m : P.support, C (P.coeff m) * q m, ?_, ?_⟩
  · refine totalDegree_finsetSum_le fun m _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact hq m
  · simp only [map_sum, map_mul, hmap]
    have hC (c : R) : monomialMap R (region a B (2 * g)) (C c) = C c := by
      simp [monomialMap]
    simp only [hC, C_mul_monomial, mul_one]
    rw [Finset.sum_coe_sort P.support fun m => monomial m (P.coeff m)]
    exact P.support_sum_monomial_coeff

/-! ### Counting -/

private theorem two_mul_sum_range_sub_add_one (b c : ℕ) (hcb : c ≤ b) :
    2 * ∑ v ∈ Finset.range (c + 1), (b - v + 1) = (c + 1) * (2 * b + 2 - c) := by
  induction c with
  | zero => simp; ring
  | succ c ih =>
    rw [Finset.sum_range_succ, mul_add, ih (by omega)]
    have h1 : c ≤ 2 * b + 2 := by omega
    have h2 : c + 1 ≤ b := hcb
    have h3 : c + 1 ≤ 2 * b + 2 := by omega
    zify [h1, h2, h3]
    ring

private theorem sum_odd (G : ℕ) :
    ∑ b ∈ Finset.range (G + 1), (2 * (G - b) + 1) = (G + 1) ^ 2 := by
  induction G with
  | zero => simp
  | succ G ih =>
    rw [Finset.sum_range_succ']
    have : ∀ b ∈ Finset.range (G + 1), 2 * (G + 1 - (b + 1)) + 1 = 2 * (G - b) + 1 := by
      intro b _
      rw [show G + 1 - (b + 1) = G - b by omega]
    rw [Finset.sum_congr rfl this, ih, Nat.sub_zero]
    ring

private theorem inner_sum (B G b : ℕ) (hG : 2 * G ≤ B) (hb : b ≤ G) :
    ∑ v ∈ Finset.range (2 * (G - b) + 1), (B - b - v + 1) = (2 * (G - b) + 1) * (B + 1 - G) := by
  have h := two_mul_sum_range_sub_add_one (B - b) (2 * (G - b)) (by omega)
  have h' : (2 * (G - b) + 1) * (2 * (B - b) + 2 - 2 * (G - b)) =
      2 * ((2 * (G - b) + 1) * (B + 1 - G)) := by
    have : 2 * (B - b) + 2 - 2 * (G - b) = 2 * (B + 1 - G) := by omega
    rw [this]
    ring
  rw [h'] at h
  omega

/-- The parametrising finset of `region a B (2G)`. -/
private def param (a B G : ℕ) : Finset (ℕ × Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  Finset.range (a + 1) ×ˢ (Finset.range (G + 1)).sigma fun b₂ =>
    (Finset.range (2 * (G - b₂) + 1)).sigma fun b₁ => Finset.range (B - b₂ - b₁ + 1)

private def toExp (x : ℕ × Σ _ : ℕ, Σ _ : ℕ, ℕ) : Option (Fin 3) →₀ ℕ :=
  mk4 x.1 x.2.2.2 x.2.2.1 x.2.1

private theorem card_param (a B G : ℕ) (hG : 2 * G ≤ B) :
    (param a B G).card = (a + 1) * ((G + 1) ^ 2 * (B + 1 - G)) := by
  rw [param, card_product, card_range, card_sigma]
  congr 1
  simp only [card_sigma, card_range]
  rw [Finset.sum_congr rfl fun b hb => inner_sum B G b hG (by simp at hb; omega), ← sum_mul,
    sum_odd]

private theorem region_eq_image (a B G : ℕ) (hG : 2 * G ≤ B) :
    region a B (2 * G) = toExp '' (param a B G : Set _) := by
  ext m
  constructor
  · intro hm
    obtain ⟨h0, h1, h2⟩ := hm
    refine ⟨(m none, ⟨m (some 2), ⟨m (some 1), m (some 0)⟩⟩), ?_, ?_⟩
    · simp only [param, coe_product, coe_sigma, coe_range, Set.mem_prod, Set.mem_Iio,
        Set.mem_sigma_iff]
      omega
    · exact (eq_mk4 m).symm
  · rintro ⟨⟨c, b₂, b₁, b₀⟩, hx, rfl⟩
    simp only [param, coe_product, coe_sigma, coe_range, Set.mem_prod, Set.mem_Iio,
      Set.mem_sigma_iff] at hx
    simp only [toExp, mem_region, mk4_none, mk4_zero, mk4_one, mk4_two]
    omega

private theorem toExp_injective : Function.Injective toExp := by
  rintro ⟨c, b₂, b₁, b₀⟩ ⟨c', b₂', b₁', b₀'⟩ h
  have e0 := congrArg (fun m => m none) h
  have e1 := congrArg (fun m => m (some 0)) h
  have e2 := congrArg (fun m => m (some 1)) h
  have e3 := congrArg (fun m => m (some 2)) h
  simp only [toExp, mk4_none, mk4_zero, mk4_one, mk4_two] at e0 e1 e2 e3
  subst e0 e1 e2 e3
  rfl

/-- The lattice-point count of the region with an even index cap. -/
theorem ncard_region (a B G : ℕ) (hG : 2 * G ≤ B) :
    (region a B (2 * G)).ncard = (a + 1) * ((G + 1) ^ 2 * (B + 1 - G)) := by
  rw [region_eq_image a B G hG, Set.ncard_image_of_injective _ toExp_injective,
    Set.ncard_coe_finset, card_param a B G hG]

/-! ### Affine Hilbert function and degree -/

variable {k : Type*} [Field k]

instance (a B c : ℕ) : Module.Finite k (restrictSupport k (region a B c)) :=
  restrictSupport_finite (Set.toFinite _)

theorem finrank_restrictSupport_region (a B c : ℕ) :
    Module.finrank k (restrictSupport k (region a B c)) = (region a B c).ncard := by
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport k _), Nat.card_coe_set_eq]

/-- The count bound on the affine Hilbert function of a pulled-back hypersurface. -/
theorem affineHilbertFunction_comap_region_add_le {α β g h t w N : ℕ}
    {p : MvPolynomial (Option (Fin 3)) k} (hp0 : p ≠ 0)
    (hp : p ∈ restrictSupport k (region h t (2 * w)))
    (hh : h ≤ α * N) (ht : t ≤ β * N) (hw : 2 * w ≤ 2 * g * N) :
    affineHilbertFunction ((Ideal.span {p}).comap (monomialMap k (region α β (2 * g)))) N +
      (region (α * N - h) (β * N - t) (2 * g * N - 2 * w)).ncard ≤
        (region (α * N) (β * N) (2 * g * N)).ncard := by
  have hH := affineHilbertFunction_comap_span_singleton_add_finrank_le
    (monomialMap k (region α β (2 * g))) hp0
    (M := restrictSupport k (region (α * N) (β * N) (2 * g * N)))
    (M' := restrictSupport k (region (α * N - h) (β * N - t) (2 * g * N - 2 * w)))
    (fun _ hP => restrictSupport_mono k (nsmul_region_subset α β (2 * g) N)
      (monomialMap_mem_restrictSupport_nsmul (zero_mem_region _ _ _) hP))
    (fun q hq => by
      have hm : p * q ∈ restrictSupport k
          (region h t (2 * w) + region (α * N - h) (β * N - t) (2 * g * N - 2 * w)) := by
        rw [restrictSupport_add]
        exact Submodule.mul_mem_mul hp hq
      refine restrictSupport_mono k ?_ hm
      refine (region_add_subset _ _ _ _ _ _).trans ?_
      intro m hm'
      simp only [mem_region] at hm' ⊢
      omega)
  rwa [finrank_restrictSupport_region, finrank_restrictSupport_region] at hH

/-- The degree bound of a hypersurface in the region embedding. -/
def regionDegree (α β g h t w : ℕ) : ℕ :=
  6 * (h * g ^ 2 * (β - g) + α * g * (2 * w * β + t * g - 3 * w * g))

theorem surjective {α β g : ℕ} (hα : 0 < α) (hg : 0 < g) (hgβ : 2 * g ≤ β) :
    Function.Surjective (monomialMap k (region α β (2 * g))) :=
  monomialMap_surjective fun v => single_mem_region hα (by omega) (by omega) v

theorem natDegree_affineHilbertPolynomial_comap_region {α β g : ℕ} (hα : 0 < α) (hg : 0 < g)
    (hgβ : 2 * g ≤ β) {p : MvPolynomial (Option (Fin 3)) k} (hp0 : p ≠ 0)
    (hproper : Ideal.span {p} ≠ ⊤) :
    (affineHilbertPolynomial
      ((Ideal.span {p}).comap (monomialMap k (region α β (2 * g))))).natDegree = 3 := by
  have h := natDegree_affineHilbertPolynomial_comap_span_singleton_add_one_of_surjective
    (monomialMap k (region α β (2 * g))) (surjective hα hg hgβ) hp0 hproper
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at h
  omega

/-- A nonzero `p` supported in `region h t (2w)` pulls back along the region embedding
`region α β (2g)` to an ideal of affine degree at most `regionDegree α β g h t w`. -/
theorem affineDegree_comap_region_le {α β g h t w : ℕ} (hα : 0 < α) (hg : 0 < g)
    (hgβ : 2 * g ≤ β) (hcase : 2 * g < β ∨ t ≤ 2 * w)
    {p : MvPolynomial (Option (Fin 3)) k} (hp0 : p ≠ 0)
    (hp : p ∈ restrictSupport k (region h t (2 * w))) :
    affineDegree ((Ideal.span {p}).comap (monomialMap k (region α β (2 * g)))) ≤
      (regionDegree α β g h t w : ℚ) := by
  by_cases hproper : Ideal.span {p} = ⊤
  · rw [hproper, Ideal.comap_top, affineDegree_top]
    exact Nat.cast_nonneg _
  have hdim := natDegree_affineHilbertPolynomial_comap_region hα hg hgβ hp0 hproper
  set a : ℚ := (α : ℚ)
  set b : ℚ := (β : ℚ)
  set g' : ℚ := (g : ℚ)
  set h' : ℚ := (h : ℚ)
  set t' : ℚ := (t : ℚ)
  set w' : ℚ := (w : ℚ)
  let c3 : ℚ := 2*a*b*g'*w' + a*g'^2*t' - 3*a*g'^2*w' + b*g'^2*h' - g'^3*h'
  let c2 : ℚ := -a*b*w'^2 + 2*a*b*w' - 2*a*g'*t'*w' + 2*a*g'*t' + 3*a*g'*w'^2 - 2*a*g'*w' -
    2*b*g'*h'*w' + 2*b*g'*h' + 2*b*g'*w' - g'^2*h'*t' + 3*g'^2*h'*w' - g'^2*h' + g'^2*t' -
    3*g'^2*w'
  let c1 : ℚ := a*t'*w'^2 - 2*a*t'*w' + a*t' - a*w'^3 + a*w'^2 + a*w' + b*h'*w'^2 -
    2*b*h'*w' + b*h' - b*w'^2 + 2*b*w' + 2*g'*h'*t'*w' - 2*g'*h'*t' - 3*g'*h'*w'^2 +
    2*g'*h'*w' + g'*h' - 2*g'*t'*w' + 2*g'*t' + 3*g'*w'^2 - 2*g'*w'
  let c0 : ℚ := -h'*t'*w'^2 + 2*h'*t'*w' - h'*t' + h'*w'^3 - h'*w'^2 - h'*w' + h' + t'*w'^2 -
    2*t'*w' + t' - w'^3 + w'^2 + w'
  let R : Polynomial ℚ := Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c2 * Polynomial.X ^ 2 +
    Polynomial.C c1 * Polynomial.X + Polynomial.C c0
  have hR : R.natDegree ≤ 3 := Polynomial.natDegree_cubic_le
  refine (affineDegree_le_of_eventually_affineHilbertFunction_le hdim hR ?_).trans_eq ?_
  · filter_upwards [eventually_ge_atTop (h + t + w + 1)] with N hN
    have hαN : N ≤ α * N := Nat.le_mul_of_pos_left N hα
    have hgN : N ≤ g * N := Nat.le_mul_of_pos_left N hg
    have hβN : 2 * (g * N) ≤ β * N := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right N hgβ
    have hsmall : 2 * (g * N - w) ≤ β * N - t := by
      rcases hcase with hlt | hle
      · have : (2 * g + 1) * N ≤ β * N := Nat.mul_le_mul_right N hlt
        rw [Nat.succ_mul, Nat.mul_assoc] at this
        omega
      · omega
    have hbound := affineHilbertFunction_comap_region_add_le (α := α) (β := β) (g := g)
      (N := N) hp0 hp (by omega) (by omega) (by rw [Nat.mul_assoc]; omega)
    have e1 : 2 * g * N = 2 * (g * N) := Nat.mul_assoc _ _ _
    have e2 : 2 * g * N - 2 * w = 2 * (g * N - w) := by rw [e1, Nat.mul_sub]
    rw [e2, ncard_region _ _ _ hsmall, e1, ncard_region _ _ _ hβN] at hbound
    have hq : ((_ : ℕ) : ℚ) ≤ ((_ : ℕ) : ℚ) := Nat.cast_le.mpr hbound
    have hhN : h ≤ α * N := by omega
    have hwN : w ≤ g * N := by omega
    have htN : t ≤ β * N := by
      have : N ≤ β * N := by
        have : 2 * N ≤ 2 * (g * N) := by omega
        omega
      omega
    have hgβN : g * N ≤ β * N + 1 := by omega
    have hsN : g * N - w ≤ β * N - t + 1 := by omega
    push_cast [Nat.cast_sub hhN, Nat.cast_sub hwN, Nat.cast_sub htN, Nat.cast_sub hgβN,
      Nat.cast_sub hsN] at hq
    have hev : R.eval (N : ℚ) = (a * N + 1) * ((g' * N + 1) ^ 2 * (b * N + 1 - g' * N)) -
        (a * N - h' + 1) * ((g' * N - w' + 1) ^ 2 * (b * N - t' + 1 - (g' * N - w'))) := by
      simp only [R, c3, c2, c1, c0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      ring
    rw [hev]
    linarith
  · have hc : R.coeff 3 = c3 := by
      simp [R, Polynomial.coeff_X_pow]
    rw [hc]
    have hgb : g ≤ β := by omega
    have h3 : 3 * w * g ≤ 2 * w * β + t * g := by
      have : 3 * w * g ≤ 2 * w * β := by
        have : 3 * g ≤ 2 * β := by omega
        calc 3 * w * g = w * (3 * g) := by ring
          _ ≤ w * (2 * β) := Nat.mul_le_mul_left _ this
          _ = 2 * w * β := by ring
      omega
    simp only [regionDegree]
    push_cast [Nat.cast_sub hgb, Nat.cast_sub h3]
    simp only [c3, Nat.factorial]
    ring

/-- The affine degrees of the minimal primes of the pullback sum to at most the same bound. -/
theorem sum_affineDegree_minimalPrimes_comap_region_le {α β g h t w : ℕ} (hα : 0 < α)
    (hg : 0 < g) (hgβ : 2 * g ≤ β) (hcase : 2 * g < β ∨ t ≤ 2 * w)
    {p : MvPolynomial (Option (Fin 3)) k} (hp0 : p ≠ 0)
    (hp : p ∈ restrictSupport k (region h t (2 * w))) :
    ∑ Q ∈ ((Ideal.span {p}).comap (monomialMap k (region α β (2 * g)))).minimalPrimesFinset,
        affineDegree Q ≤ (regionDegree α β g h t w : ℚ) :=
  (sum_affineDegree_minimalPrimes_comap_span_singleton_le_of_surjective _
    (surjective hα hg hgβ) p).trans (affineDegree_comap_region_le hα hg hgβ hcase hp0 hp)

end

end ProximityGap.S16L30Region

#print axioms ProximityGap.S16L30Region.exists_lift
#print axioms ProximityGap.S16L30Region.ncard_region
#print axioms ProximityGap.S16L30Region.affineDegree_comap_region_le
#print axioms ProximityGap.S16L30Region.sum_affineDegree_minimalPrimes_comap_region_le
