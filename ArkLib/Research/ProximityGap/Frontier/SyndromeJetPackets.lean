/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.CodingTheory.ProximityGap.HasseMultiplicityBridge
import ArkLib.ToMathlib.Polynomial.RootMultiplicity
import ArkLib.Research.ProximityGap.Frontier.SyndromeList

/-! # Recovering syndrome lifts from partially corrupted jet packets

Following the channel budget in §6 of OpenAI, *The abc conjecture*
(December 11, 2026, openai/math revision 0a7d702ba75db81ba09de7600adeefcd637588c1),
we allow a different unknown set of damaged channels for each possible lift.
Here the tests are univariate Hasse coefficients of a polynomial whose
coefficients form a basis of the common syndrome space. Every surviving
prefix counts, including prefixes of partially damaged packets.

This is a finite-field interpolation argument. It uses no arithmetic
conjecture, Witt-vector transfer or tensor decoder. The damaged packets
are observations of a lift, distinct from the errors on the RS domain.
-/

namespace ProximityGap.SyndromeDepth

open Module Polynomial Finset

variable {K V A I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup A] [Module K A] {d L m r : ℕ}

/-- The order-`j` Hasse coefficient at `a` of the polynomial with vector
coefficients `b 0, ..., b (d-1)`. These tests do not depend on a lift. -/
noncomputable def jetProbe (b : Basis (Fin d) K V) (a : K) (j : ℕ) : V :=
  ∑ i : Fin d, ((hasseDeriv j (X ^ i.val : K[X])).eval a) • b i

/-- Agreement on any collection of initial jet segments of total length
at least the dimension forces equality of two linear maps. -/
theorem eq_of_jetProbe (b : Basis (Fin d) K V) (S : Finset K) (depth : K → ℕ)
    (hsize : d ≤ ∑ a ∈ S, depth a) {E F : V →ₗ[K] A}
    (h : ∀ a ∈ S, ∀ j < depth a, E (jetProbe b a j) = F (jetProbe b a j)) :
    E = F := by
  classical
  by_contra hne
  have hlt : LinearMap.ker (E - F) < ⊤ :=
    lt_top_iff_ne_top.mpr fun ht => hne (sub_eq_zero.mp (LinearMap.ker_eq_top.mp ht))
  obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  let P : K[X] := ∑ i : Fin d, C (φ (b i)) * X ^ i.val
  have hp : P ≠ 0 := by
    intro hz
    apply hφ
    apply b.ext
    intro i
    have hcoeff : P.coeff i.val = φ (b i) := by
      simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, ← Fin.ext_iff]
      simp
    rw [hz, coeff_zero] at hcoeff
    exact hcoeff.symm
  have hdeg : P.natDegree < d := by
    have hd : P.degree < d := degree_sum_fin_lt (fun i => φ (b i))
    rw [degree_eq_natDegree hp] at hd
    exact WithBot.coe_lt_coe.mp hd
  have hmult (a : K) (ha : a ∈ S) : depth a ≤ P.rootMultiplicity a := by
    apply ArkLib.CodingTheory.HasseMultiplicityBridge.rootMultiplicity_ge_of_hasseDeriv_vanish hp
    intro j hj
    have hz : φ (jetProbe b a j) = 0 := LinearMap.mem_ker.mp
      (hker (LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h a ha j hj))))
    simp only [P, C_mul', map_sum, map_smul, eval_finsetSum, eval_smul]
    simpa only [jetProbe, map_sum, map_smul, smul_eq_mul, mul_comm] using hz
  exact hdeg.not_ge (hsize.trans ((sum_le_sum hmult).trans
    (Polynomial.sum_rootMultiplicity_le_natDegree S)))

/-- A possible reading of a corrupted packet family. At `a` only the
first `depth a - loss a` values must be right. Losing the whole channel
costs `depth a`. The positions and lengths of losses are hidden. -/
def FitsJets (b : Basis (Fin d) K V) (S : Finset K) (depth : K → ℕ)
    (r : ℕ) (y : K → ℕ → A) (E : V →ₗ[K] A) : Prop :=
  ∃ loss : K → ℕ, (∑ a ∈ S, loss a) ≤ r ∧
    ∀ a ∈ S, ∀ j < depth a - loss a, E (jetProbe b a j) = y a j

/-- Errors and erasures can be charged separately for the two candidate
lifts. Their unknown damage patterns need not coincide. -/
theorem FitsJets.unique {b : Basis (Fin d) K V} {S : Finset K} {depth : K → ℕ}
    {y : K → ℕ → A} {E F : V →ₗ[K] A} {s : ℕ}
    (hE : FitsJets b S depth r y E) (hF : FitsJets b S depth s y F)
    (hsize : d + r + s ≤ ∑ a ∈ S, depth a) : E = F := by
  obtain ⟨p, hp, he⟩ := hE
  obtain ⟨q, hq, hf⟩ := hF
  let good := fun a => depth a - max (p a) (q a)
  have ht : (∑ a ∈ S, depth a) ≤ ∑ a ∈ S, (good a + p a + q a) :=
    sum_le_sum fun a _ => by dsimp [good]; omega
  rw [sum_add_distrib, sum_add_distrib] at ht
  apply eq_of_jetProbe b S good (by omega)
  intro a ha j hj
  dsimp [good] at hj
  exact (he a ha j (by omega)).trans (hf a ha j (by omega)).symm

/-- In particular `u` completely arbitrary packets of a uniform depth
`w` cost at most `u * w`, regardless of their locations. -/
theorem fitsJets_of_exceptions {b : Basis (Fin d) K V} {S J : Finset K}
    {y : K → ℕ → A} {E : V →ₗ[K] A} {u w : ℕ} (hJ : J.card ≤ u)
    (h : ∀ a ∈ S, a ∉ J → ∀ j < w, E (jetProbe b a j) = y a j) :
    FitsJets b S (fun _ => w) (u * w) y E := by
  classical
  refine ⟨fun a => if a ∈ J then w else 0, ?_, ?_⟩
  · rw [← sum_filter, sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_card (fun _ ha => (mem_filter.mp ha).2)).trans hJ)
  · intro a ha j hj
    by_cases hbad : a ∈ J
    · simp [hbad] at hj
    · exact h a ha hbad j (by simpa [hbad] using hj)

/-- A single decoder handles every position of the exceptional channels.
This is a uniqueness-based decoder. No efficiency or linearity is claimed. -/
theorem exists_jet_decoder (b : Basis (Fin d) K V) (S : Finset K) (depth : K → ℕ)
    (hsize : d + 2 * r ≤ ∑ a ∈ S, depth a) :
    ∃ decode : (K → ℕ → A) → (V →ₗ[K] A),
      ∀ y E, FitsJets b S depth r y E → decode y = E := by
  classical
  refine ⟨fun y => if h : ∃ E, FitsJets b S depth r y E then h.choose else 0, ?_⟩
  intro y E h
  have hex : ∃ E, FitsJets b S depth r y E := ⟨E, h⟩
  simp only [dite_eq_left hex]
  exact hex.choose_spec.unique h (by omega)

/-- The width of an interleaving limits the dimension of the syndrome space
needed to witness its list. Conversely, one packet of length `m` at zero
reads every lift on any space of dimension at most `m`. -/
theorem realized_iff_rank [FiniteDimensional K V] [Finite I]
    (U : I → Submodule K V) (E : I → V →ₗ[K] A) :
    Realized U E L m ↔
      ∃ W : Submodule K V, finrank K W ≤ m ∧ L ≤ liftCount U E W := by
  classical
  constructor
  · rintro ⟨z, t, hz, hne⟩
    let W := Submodule.span K (Set.range z)
    have hdim : finrank K W ≤ m := by
      exact (finrank_range_le_card (R := K) z).trans_eq (Fintype.card_fin m)
    refine ⟨W, hdim, (le_liftCount_iff U E W L).mpr ⟨t, ?_, ?_⟩⟩
    · intro i
      exact Submodule.span_le.mpr (Set.range_subset_iff.mpr (hz i))
    · intro i j hij
      obtain ⟨b, hb⟩ := hne i j hij
      exact ⟨z b, Submodule.subset_span (Set.mem_range_self b), hb⟩
  · rintro ⟨W, hdim, hcount⟩
    obtain ⟨t, ht, hne⟩ := (le_liftCount_iff U E W L).mp hcount
    let b := finBasis K W
    let z := fun j : Fin m => jetProbe b 0 j.val
    refine ⟨fun j => z j, t, fun i j => ht i (z j).property, ?_⟩
    intro i j hij
    obtain ⟨x, hx, hdiff⟩ := hne i j hij
    by_contra! h
    have heq : (E (t i)).comp W.subtype = (E (t j)).comp W.subtype := by
      apply eq_of_jetProbe b {0} (fun _ => m) (by simpa using hdim)
      intro a ha k hk
      rw [mem_singleton.mp ha]
      exact h ⟨k, hk⟩
    exact hdiff (DFunLike.congr_fun heq ⟨x, hx⟩)

open Code ReedSolomon

/-- Exact list overflow at the specified width, including fields too small
for a simultaneous scalar projection. The search ranges over subspaces of
dimension at most the width, with no bound on the number of supports. -/
theorem lambda_exceeds_iff_minimal_rank {K I : Type} [Field K] [Finite K]
    [Fintype I] [DecidableEq I] {k e B : ℕ} (α : I ↪ K) (hk : k ≤ Fintype.card I)
    (he : e < Fintype.card I - k) :
    (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin m) (code α k : Set (I → K)))
      (1 - ((Fintype.card I - e : ℕ) : ℝ) / Fintype.card I) ↔
    ∃ W : Submodule K ((I → K) ⧸ code α k),
      finrank K W ≤ m ∧ B + 1 ≤ (minimalSupports α e W).ncard := by
  rw [lambda_exceeds_iff_realized α hk he, realized_iff_rank]
  simp only [liftCount_eq_minimal α hk he.le]

/-- Once there are two distinct lifts, the rank also costs redundancy.
This bound concerns the entire common space, including syndromes that
were never among the received rows. -/
theorem liftCount_rank_cap {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    {k e : ℕ} (α : I ↪ K) (hk : k ≤ Fintype.card I) (he : e ≤ Fintype.card I - k)
    (W : Submodule K ((I → K) ⧸ code α k))
    (hc : 2 ≤ liftCount (columns α k) (liftOn α k) W (I := Mask I e)) :
    finrank K W + (Fintype.card I - k) ≤ 2 * e := by
  obtain ⟨t, ht, hne⟩ := (le_liftCount_iff _ _ _ _).mp hc
  obtain ⟨z, hz, hdiff⟩ := hne 0 1 (by decide)
  have hsum := columns_span α hk he _ _ z (ht 0 hz) (ht 1 hz) hdiff
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (columns α k (t 0)) (columns α k (t 1))
  rw [hsum, finrank_top, syndrome_finrank α hk] at hd
  have hsmall := Submodule.finrank_mono (le_inf (ht 0) (ht 1))
  have h0 := columns_le α k (t 0)
  have h1 := columns_le α k (t 1)
  omega

section FiniteField

variable {K I : Type} [Field K] [Finite K] [Fintype I] [DecidableEq I]
  {k e B : ℕ} (α : I ↪ K)

/-- At all widths at least twice the error count minus the redundancy,
the same width-independent decision test works over every finite field. -/
theorem lambda_exceeds_iff_minimal_of_width (hk : k ≤ Fintype.card I)
    (he : e < Fintype.card I - k) (hB : 0 < B)
    (hm : 2 * e ≤ m + (Fintype.card I - k)) :
    (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin m) (code α k : Set (I → K)))
      (1 - ((Fintype.card I - e : ℕ) : ℝ) / Fintype.card I) ↔
    ∃ W : Submodule K ((I → K) ⧸ code α k),
      B + 1 ≤ (minimalSupports α e W).ncard := by
  rw [lambda_exceeds_iff_minimal_rank α hk he]
  constructor
  · rintro ⟨W, _, hc⟩
    exact ⟨W, hc⟩
  · rintro ⟨W, hc⟩
    refine ⟨W, ?_, hc⟩
    rw [← liftCount_eq_minimal α hk he.le] at hc
    have hcap := liftCount_rank_cap α hk he.le W (le_trans (by omega : 2 ≤ B + 1) hc)
    omega

/-- At the same widths, the short intersection criterion needs neither a
lower bound on the field order nor a bound on the list budget in terms
of that order. The number of cuts still credits the final dimension. -/
theorem lambda_exceeds_iff_short_of_width (hk : k ≤ Fintype.card I)
    (he : e < Fintype.card I - k) (hB : 0 < B)
    (hm : 2 * e ≤ m + (Fintype.card I - k)) :
    (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin m) (code α k : Set (I → K)))
      (1 - ((Fintype.card I - e : ℕ) : ℝ) / Fintype.card I) ↔
    ∃ (s : List (Mask I e)) (W : Submodule K ((I → K) ⧸ code α k)),
      cut (columns α k) ⊤ s = W ∧ W ≠ ⊥ ∧
      s.length + finrank K W + (Fintype.card I - k) ≤ 2 * e + 2 ∧
      B + 1 ≤ (minimalSupports α e W).ncard := by
  constructor
  · intro h
    have hr := (lambda_exceeds_iff_realized α hk he).mp h
    have hw := hr.witness (by omega) (columns_le α k) (columns_span α hk he.le)
    rw [witness_iff_count, syndrome_finrank α hk] at hw
    simpa only [liftCount_eq_minimal α hk he.le] using hw
  · rintro ⟨_, W, _, _, _, hc⟩
    exact (lambda_exceeds_iff_minimal_of_width α hk he hB hm).mpr ⟨W, hc⟩

/-- Every overflowing RS list admits a common family of syndrome probes
whose noisy lift values identify the chosen label. The decoder is shared
by all labels and all damage patterns. A channel can lose its whole
packet or just a suffix. The capacity condition uses the smaller of the
interleaving width and the two-lift redundancy bound. -/
theorem lambda_exceeds_iff_jet_decoder (hk : k ≤ Fintype.card I)
    (he : e < Fintype.card I - k) (hB : 0 < B)
    (S : Finset K) (depth : K → ℕ)
    (hsize : min m (2 * e - (Fintype.card I - k)) + 2 * r ≤ ∑ a ∈ S, depth a) :
    (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin m) (code α k : Set (I → K)))
      (1 - ((Fintype.card I - e : ℕ) : ℝ) / Fintype.card I) ↔
    ∃ (W : Submodule K ((I → K) ⧸ code α k)) (t : Fin (B + 1) → Mask I e),
      finrank K W ≤ m ∧ (∀ i, W ≤ columns α k (t i)) ∧
      ∃ decode : (K → ℕ → I → K) → Fin (B + 1),
        ∀ i y, FitsJets (finBasis K W) S depth r y ((liftOn α k (t i)).comp W.subtype) →
          decode y = i := by
  classical
  rw [lambda_exceeds_iff_realized α hk he, realized_iff_rank]
  constructor
  · rintro ⟨W, hm, hc⟩
    have hd := liftCount_rank_cap α hk he.le W (le_trans (by omega : 2 ≤ B + 1) hc)
    obtain ⟨t, ht, hne⟩ := (le_liftCount_iff _ _ _ _).mp hc
    let lift := fun i => (liftOn α k (t i)).comp W.subtype
    have hinj : Function.Injective lift := by
      intro i j hij
      by_contra h
      obtain ⟨x, hx, hdiff⟩ := hne i j h
      exact hdiff (DFunLike.congr_fun hij ⟨x, hx⟩)
    obtain ⟨D, hD⟩ := exists_jet_decoder (A := I → K) (r := r) (finBasis K W) S depth
      (by omega)
    refine ⟨W, t, hm, ht, fun y => Function.invFun lift (D y), ?_⟩
    intro i y hy
    exact (congrArg (Function.invFun lift) (hD y (lift i) hy)).trans
      (Function.leftInverse_invFun hinj i)
  · rintro ⟨W, t, hm, ht, D, hD⟩
    refine ⟨W, hm, (le_liftCount_iff _ _ _ _).mpr ⟨t, ht, ?_⟩⟩
    intro i j hij
    by_contra! h
    let y := fun a l => liftOn α k (t j) (jetProbe (finBasis K W) a l).val
    have hi : D y = i := hD i y ⟨fun _ => 0, by simp, fun a _ l _ =>
      h _ (jetProbe (finBasis K W) a l).property⟩
    have hj : D y = j := hD j y ⟨fun _ => 0, by simp, fun _ _ _ _ => rfl⟩
    exact hij (hi.symm.trans hj)

end FiniteField

#print axioms liftCount_rank_cap
#print axioms lambda_exceeds_iff_minimal_of_width
#print axioms lambda_exceeds_iff_short_of_width
#print axioms lambda_exceeds_iff_jet_decoder
#print axioms eq_of_jetProbe
#print axioms FitsJets.unique
#print axioms fitsJets_of_exceptions
#print axioms exists_jet_decoder
#print axioms realized_iff_rank
#print axioms lambda_exceeds_iff_minimal_rank

end ProximityGap.SyndromeDepth
