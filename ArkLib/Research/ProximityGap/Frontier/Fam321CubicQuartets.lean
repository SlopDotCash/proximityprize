import ArkLib.Research.ProximityGap.Frontier.UnifiedCubicQuartets

/-!
# `(3,2,1)` Parametric Cubic Quartets (`Fam321_A`, `Fam321_B`, `Fam321_C`) and Separation

Formalizes the three `(3,2,1)` families of saturated degree-`3` planar quartets over fields `F`
with `(2 : F) ≠ 0`, reusing shared helpers and `U_{3,2,1}` from `UnifiedCubicQuartets`:

1. **`u321_specializes_to_fam321B`:** exact `GL_2(F)` map `U_{3,2,1}(t, i / t^2) ≅ Fam321_B(i, t)`
   with `det = 2 * t^10` (no `ζ_8` required).
2. **Universal saturated quartets:** `fam321A_universal`, `fam321B_universal` (derived directly
   from `u321_universal`), and `fam321C_universal`.
3. **Partner-`j` loci on the `j = 27 / 4` slice:** `fam321A_partner_j_poly`,
   `fam321B_partner_j_poly`, and `fam321C_partner_j_pred`.
4. **Pairwise `PGL_2(F) × V_4` non-equivalence:** `fam321_A_not_pgl2_equiv_B`,
   `fam321_A_not_pgl2_equiv_C`, and `fam321_B_not_pgl2_equiv_C` outside explicit nonzero integer
   resultants (automatic under `[CharZero F]`).
-/

namespace ProximityGap.Fam321CubicQuartets

open Polynomial ProximityGap.ParametricCubicQuartets ProximityGap.Mu32SporadicAndRawMaps
  ProximityGap.UnifiedCubicQuartets

section Defs

variable {F : Type*} [CommRing F]

/-- Edge locators of `Fam321_A(i, t)` (`(3,2,1)` profile). -/
noncomputable def fam321AQ (i t : F) : Fin 4 → Fin 4 → F[X]
  | 0, 1 | 1, 0 => (X - 1) * (X - C i) * (X - C t)
  | 0, 2 | 2, 0 => X ^ 2 + C t
  | 0, 3 | 3, 0 => X + C (i * t)
  | 1, 2 | 2, 1 => X - C (i * t)
  | 1, 3 | 3, 1 => X ^ 2 + C (i * t)
  | 2, 3 | 3, 2 => (X + 1) * (X + C i) * (X + C t)
  | _, _ => 1

/-- `Fam321_A(i, t)` first coordinate (`ℤ[i, t][X]`, deg `≤ 3`). -/
noncomputable def fam321AF (i t : F) : Fin 4 → F[X]
  | 0 => 0
  | 1 => C (t * (1 - i)) * (C t - X) * (X - 1) * (X - C i)
  | 2 => C (-2 * i * t * (t + i)) * (X ^ 2 + C t)
  | 3 => C (t * (1 - i)) * (C t - C i * X) * (C (-i) * X ^ 2 + C (t * (1 - i) + 1))

/-- `Fam321_A(i, t)` second coordinate (`ℤ[i, t][X]`, deg `≤ 3`). -/
noncomputable def fam321AG (i t : F) : Fin 4 → F[X]
  | 0 => 0
  | 1 => 0
  | 2 => C (-i * (t + i)) * (C i * X + C t) * (X ^ 2 + C t)
  | 3 => C (-i * (t + 1)) * (C t - C i * X) * (C (-i) * X ^ 2 + C t)

/-- Edge locators of `Fam321_B(i, v)` (`(3,2,1)` profile). -/
noncomputable def fam321BQ (i v : F) : Fin 4 → Fin 4 → F[X]
  | 0, 1 | 1, 0 => (X ^ 2 - C (v ^ 2)) * (X - C (i * v ^ 2))
  | 0, 2 | 2, 0 => X ^ 2 - C (i * v ^ 2)
  | 0, 3 | 3, 0 => X + C (i * v ^ 2)
  | 1, 2 | 2, 1 => X - 1
  | 1, 3 | 3, 1 => (X + C (v ^ 2)) * (X - C i)
  | 2, 3 | 3, 2 => (X ^ 2 + C (v ^ 2)) * (X + 1)
  | _, _ => 1

/-- `Fam321_B(i, v)` first coordinate (`ℤ[i, v][X]`, deg `≤ 3`). -/
noncomputable def fam321BF (i v : F) : Fin 4 → F[X]
  | 0 => 0
  | 1 => C (i * v ^ 2 + 1) * fam321BQ i v 0 1
  | 2 => C (-(v ^ 2 - 1) * (i * v ^ 2 + 1)) * fam321BQ i v 0 2
  | 3 => C (-1 + i) * fam321BQ i v 0 3 * fam321BQ i v 1 3 -
      C (v ^ 2 - 1) * fam321BQ i v 0 3 * fam321BQ i v 0 2

/-- `Fam321_B(i, v)` second coordinate (`ℤ[i, v][X]`, deg `≤ 3`). -/
noncomputable def fam321BG (i v : F) : Fin 4 → F[X]
  | 0 => 0
  | 1 => 0
  | 2 => C (v ^ 2 - 1) * (X - 1) * fam321BQ i v 0 2
  | 3 => C (-1 + i) * fam321BQ i v 0 3 * fam321BQ i v 1 3

/-- Edge locators of `Fam321_C(i, v)` (`(3,2,1)` profile). -/
noncomputable def fam321CQ (i v : F) : Fin 4 → Fin 4 → F[X]
  | 0, 1 | 1, 0 => (X ^ 2 - C (v ^ 2)) * (X - 1)
  | 0, 2 | 2, 0 => X ^ 2 - C (i * v ^ 2)
  | 0, 3 | 3, 0 => X + 1
  | 1, 2 | 2, 1 => X - C i
  | 1, 3 | 3, 1 => (X + C (v ^ 2)) * (X - C (i * v ^ 2))
  | 2, 3 | 3, 2 => (X ^ 2 + C (v ^ 2)) * (X + C i)
  | _, _ => 1

/-- `Fam321_C(i, v)` first coordinate (`ℤ[i, v][X]`, deg `≤ 3`). -/
noncomputable def fam321CF (i v : F) : Fin 4 → F[X]
  | 0 => 0
  | 1 => C (-(v ^ 2 - i)) * fam321CQ i v 0 1
  | 2 => C (-(1 + i) * (v ^ 2 + 1)) * fam321CQ i v 0 2
  | 3 => C (1 - i) * fam321CQ i v 0 3 * fam321CQ i v 1 3 -
      C (v ^ 2 + 1) * fam321CQ i v 0 3 * fam321CQ i v 0 2

/-- `Fam321_C(i, v)` second coordinate (`ℤ[i, v][X]`, deg `≤ 3`). -/
noncomputable def fam321CG (i v : F) : Fin 4 → F[X]
  | 0 => 0
  | 1 => 0
  | 2 => C (v ^ 2 + 1) * (X - C i) * fam321CQ i v 0 2
  | 3 => C (1 - i) * fam321CQ i v 0 3 * fam321CQ i v 1 3

/-- Partner `j`-invariant quadratic for `Fam321_A` when the other invariant equals `27 / 4`. -/
def polyPA (y : F) : F := 5345344 * y ^ 2 - 27496816 * y + 38272753
/-- Partner `j`-invariant quadratic for `Fam321_B` when `u_2 = 0`. -/
def polyPB0 (y : F) : F := 16 * y ^ 2 + 356 * y + 2197
/-- Partner `j`-invariant quadratic for `Fam321_B` when `u_2 = 9`. -/
def polyPB9 (y : F) : F := 16 * y ^ 2 - 52504 * y + 389017
/-- Partner `j`-invariant quadratic for `Fam321_B` when `u_1 = 9`. -/
def polyPB1 (y : F) : F := 16131032064 * y ^ 2 - 260852083776 * y + 1054045415233
/-- Partner `j`-invariant predicate for `Fam321_C` when the other invariant equals `27 / 4`. -/
def predPC (y : F) : Prop := 8 * y = 729 ∨ 2 * y = 27 ∨ 3136 * y = 185193

end Defs

/-- Exact `V_4 × PGL_2(F)` root-pair matching for two `(3,2,1)` quartets. -/
def Mobius321Match {F : Type*} [Field F] [DecidableEq F]
    (a b c d r1 r2 r3 r4 r5 r6 r1' r2' r3' r4' r5' r6' : F) : Prop :=
  let m : F → F := fun r => (a * r + b) / (c * r + d)
  a * d - b * c ≠ 0 ∧ c * r1 + d ≠ 0 ∧ c * r2 + d ≠ 0 ∧ c * r3 + d ≠ 0 ∧
  c * r4 + d ≠ 0 ∧ c * r5 + d ≠ 0 ∧ c * r6 + d ≠ 0 ∧
  ({m r1, m r2} : Finset F) = {r1', r2'} ∧
  ((({m r3, m r4} : Finset F) = {r3', r4'} ∧ ({m r5, m r6} : Finset F) = {r5', r6'}) ∨
   (({m r3, m r4} : Finset F) = {r5', r6'} ∧ ({m r5, m r6} : Finset F) = {r3', r4'}))

section MobiusHelpers

variable {F : Type*} [Field F]

lemma j_pair_of_match [DecidableEq F] {a b c d r1 r2 r3 r4 r5 r6 r1' r2' r3' r4' r5'
    r6' : F}
    (hm : Mobius321Match a b c d r1 r2 r3 r4 r5 r6 r1' r2' r3' r4' r5' r6')
    (h12' : r1' ≠ r2') (h34' : r3' ≠ r4') (h56' : r5' ≠ r6')
    (hd1 : jDenSP (r1 + r2) (r1 * r2) (r3 + r4) (r3 * r4) ≠ 0)
    (hd2 : jDenSP (r1 + r2) (r1 * r2) (r5 + r6) (r5 * r6) ≠ 0)
    (hd1' : jDenSP (r1' + r2') (r1' * r2') (r3' + r4') (r3' * r4') ≠ 0)
    (hd2' : jDenSP (r1' + r2') (r1' * r2') (r5' + r6') (r5' * r6') ≠ 0) :
    let j := fun u v w t => jNumSP (u + v) (u * v) (w + t) (w * t) /
      jDenSP (u + v) (u * v) (w + t) (w * t)
    (j r1 r2 r3 r4 = j r1' r2' r3' r4' ∧ j r1 r2 r5 r6 = j r1' r2' r5' r6') ∨
    (j r1 r2 r3 r4 = j r1' r2' r5' r6' ∧ j r1 r2 r5 r6 = j r1' r2' r3' r4') := by
  intro j
  obtain ⟨hdet, hc1, hc2, hc3, hc4, hc5, hc6, hA, hBC⟩ := hm
  obtain ⟨hs12, hp12⟩ := sp_of_finset _ _ _ _ hA h12'
  have hstep : ∀ x y x' y' : F, c * x + d ≠ 0 → c * y + d ≠ 0 →
      (a * x + b) / (c * x + d) + (a * y + b) / (c * y + d) = x' + y' →
      (a * x + b) / (c * x + d) * ((a * y + b) / (c * y + d)) = x' * y' →
      jDenSP (r1 + r2) (r1 * r2) (x + y) (x * y) ≠ 0 →
      jDenSP (r1' + r2') (r1' * r2') (x' + y') (x' * y') ≠ 0 →
      j r1 r2 x y = j r1' r2' x' y' := fun x y x' y' hcx hcy hsx hpx hdx hdx' => by
    have hmob := (jSP_mobius_eq a b c d r1 r2 x y hdet hc1 hc2 hcx hcy).1
    dsimp only at hmob; rw [hs12, hp12, hsx, hpx] at hmob
    exact (div_eq_div_iff hdx hdx').mpr hmob.symm
  rcases hBC with ⟨hB, hC⟩ | ⟨hB, hC⟩
  · obtain ⟨hsB, hpB⟩ := sp_of_finset _ _ _ _ hB h34'
    obtain ⟨hsC, hpC⟩ := sp_of_finset _ _ _ _ hC h56'
    exact Or.inl ⟨hstep _ _ _ _ hc3 hc4 hsB hpB hd1 hd1', hstep _ _ _ _ hc5 hc6 hsC hpC hd2 hd2'⟩
  · obtain ⟨hsB, hpB⟩ := sp_of_finset _ _ _ _ hB h56'
    obtain ⟨hsC, hpC⟩ := sp_of_finset _ _ _ _ hC h34'
    exact Or.inr ⟨hstep _ _ _ _ hc3 hc4 hsB hpB hd1 hd2', hstep _ _ _ _ hc5 hc6 hsC hpC hd2 hd1'⟩

lemma pair_ne_of_disj {j1 j2 j1' j2' : F} {P Q : F → Prop}
    (hp1 : (4 * j1 = 27 → P j2) ∧ (4 * j2 = 27 → P j1))
    (hp2 : (4 * j1' = 27 → Q j2') ∧ (4 * j2' = 27 → Q j1'))
    (h27 : 4 * j1 = 27 ∨ 4 * j2 = 27) (hdisj : ∀ y, P y → Q y → False) :
    ¬ ((j1 = j1' ∧ j2 = j2') ∨ (j1 = j2' ∧ j2 = j1')) := by
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases h27 with h | h
  · exact hdisj _ (hp1.1 h) (hp2.1 h)
  · exact hdisj _ (hp1.2 h) (hp2.2 h)
  · exact hdisj _ (hp1.1 h) (hp2.2 h)
  · exact hdisj _ (hp1.2 h) (hp2.1 h)

end MobiusHelpers

section U321Specialization

variable {F : Type*} [Field F]

/-- **Exact `GL_2(F)` map `U_{3,2,1}(t, i / t ^ 2) ≅ Fam321_B(i, t)`** (`det = 2 * t ^ 10`,
no `ζ_8` required; shift by `-W_1`, `perm = (1, 0, 3, 2)`). -/
theorem u321_specializes_to_fam321B {i t : F} (hi : i ^ 2 = -1) (ht : t ≠ 0) :
    let s := i / t ^ 2; let p : Fin 4 → Fin 4 | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
    let srcF : Fin 4 → F[X] := fun k => C (t ^ 8) * (u321F t s (p k) - u321F t s 1)
    let srcG : Fin 4 → F[X] := fun k => C (t ^ 8) * (u321G t s (p k) - u321G t s 1)
    let a := -(1 + i) * t ^ 4; let b := (i - 1) * t ^ 6 + (1 + i) * t ^ 4
    let d := (i - 1) * t ^ 6
    a * d = 2 * t ^ 10 ∧
    ∀ k : Fin 4, srcF k = C a * fam321BF i t k + C b * fam321BG i t k ∧
      srcG k = C d * fam321BG i t k := by
  intro s p srcF srcG a b d
  obtain ⟨hi3, hi4, hc2, hc3, hc4⟩ := ci_pows hi
  obtain ⟨hc5, hc6, hc7⟩ := ci_hi_pows hi
  have hs1 : (C t : F[X]) ^ 2 * C s = C i := by
    rw [← map_pow, ← map_mul]; simp only [s, mul_div_cancel₀ _ (pow_ne_zero 2 ht)]
  have hs2 : (C t : F[X]) ^ 4 * (C s : F[X]) ^ 2 = -1 := by
    calc (C t : F[X]) ^ 4 * (C s : F[X]) ^ 2 = ((C t : F[X]) ^ 2 * C s) ^ 2 := by ring
      _ = -1 := by rw [hs1, hc2]
  have hs3 : (C t : F[X]) ^ 4 * C s = C i * (C t : F[X]) ^ 2 := by
    calc (C t : F[X]) ^ 4 * C s = ((C t : F[X]) ^ 2 * C s) * (C t : F[X]) ^ 2 := by ring
      _ = C i * (C t : F[X]) ^ 2 := by rw [hs1]
  have hs4 : (C t : F[X]) ^ 6 * (C s : F[X]) ^ 2 = -(C t : F[X]) ^ 2 := by
    calc (C t : F[X]) ^ 6 * (C s : F[X]) ^ 2 =
          ((C t : F[X]) ^ 4 * (C s : F[X]) ^ 2) * (C t : F[X]) ^ 2 := by ring
      _ = -(C t : F[X]) ^ 2 := by rw [hs2]; ring
  have hs5 : (C t : F[X]) ^ 8 * (C s : F[X]) ^ 2 = -(C t : F[X]) ^ 4 := by
    calc (C t : F[X]) ^ 8 * (C s : F[X]) ^ 2 =
          ((C t : F[X]) ^ 4 * (C s : F[X]) ^ 2) * (C t : F[X]) ^ 4 := by ring
      _ = -(C t : F[X]) ^ 4 := by rw [hs2]; ring
  have hs6 : (C t : F[X]) ^ 8 * (C s : F[X]) ^ 3 = -C i * (C t : F[X]) ^ 2 := by
    calc (C t : F[X]) ^ 8 * (C s : F[X]) ^ 3 =
          ((C t : F[X]) ^ 4 * (C s : F[X]) ^ 2) * ((C t : F[X]) ^ 2 * C s) *
          (C t : F[X]) ^ 2 := by ring
      _ = -C i * (C t : F[X]) ^ 2 := by rw [hs2, hs1]; ring
  have hs7 : (C t : F[X]) ^ 8 * (C s : F[X]) ^ 4 = 1 := by
    calc (C t : F[X]) ^ 8 * (C s : F[X]) ^ 4 = ((C t : F[X]) ^ 4 * (C s : F[X]) ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hs2]; ring
  refine ⟨by simp only [a, d]; ring_nf; simp only [hi]; ring, fun k => ?_⟩
  have hts : ∀ (n m : ℕ), 2 * m ≤ n →
      (C t : F[X]) ^ n * (C s : F[X]) ^ m = C i ^ m * (C t : F[X]) ^ (n - 2 * m) := by
    intro n m hmn
    calc (C t : F[X]) ^ n * (C s : F[X]) ^ m
        = (C t : F[X]) ^ (n - 2 * m) * ((C t : F[X]) ^ 2 * C s) ^ m := by
          rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, show n - 2 * m + 2 * m = n by omega]
      _ = C i ^ m * (C t : F[X]) ^ (n - 2 * m) := by rw [hs1, mul_comm]
  have hts1 : ∀ (n : ℕ), 2 ≤ n → (C t : F[X]) ^ n * C s = C i * (C t : F[X]) ^ (n - 2) :=
    fun n hn => by simpa using hts n 1 (by omega)
  have hcs1 := hts1 2 (by decide); have hcs2 := hts1 4 (by decide)
  have hcs3 := hts1 6 (by decide); have hcs4 := hts1 8 (by decide)
  have hcs5 := hts1 10 (by decide); have hcs6 := hts1 12 (by decide)
  have hcs7 := hts1 14 (by decide)
  have hd2_4 := hts 4 2 (by decide); have hd2_6 := hts 6 2 (by decide)
  have hd2_8 := hts 8 2 (by decide); have hd2_10 := hts 10 2 (by decide)
  have hd2_12 := hts 12 2 (by decide); have hd2_14 := hts 14 2 (by decide)
  have hd3_6 := hts 6 3 (by decide); have hd3_8 := hts 8 3 (by decide)
  have hd3_10 := hts 10 3 (by decide); have hd3_12 := hts 12 3 (by decide)
  have hd3_14 := hts 14 3 (by decide); have hd3_16 := hts 16 3 (by decide)
  have hd4_8 := hts 8 4 (by decide); have hd4_10 := hts 10 4 (by decide)
  have hd4_12 := hts 12 4 (by decide); have hd4_14 := hts 14 4 (by decide)
  have hd4_16 := hts 16 4 (by decide)
  fin_cases k
  · exact ⟨by simp [srcF, fam321BF, fam321BG, p], by simp [srcG, fam321BG, p]⟩
  · exact ⟨by
      simp only [srcF, p, u321F, u321Q, fam321BF, fam321BG, fam321BQ, a, b,
        map_add, map_sub, map_mul, map_neg, map_pow, map_one]
      ring_nf
      simp only [hcs4, hcs5, hd2_8, hd2_10, hd2_12, hd2_14,
        hd3_10, hd3_12, hd3_14, hd3_16, hd4_14, hd4_16, hc2, hc3, hc4]
      ring, by simp [srcG, u321G, fam321BG, p]⟩
  all_goals constructor <;>
    (simp only [srcF, srcG, p, u321F, u321G, u321Q, fam321BF, fam321BG, fam321BQ, a, b, d,
       map_add, map_sub, map_mul, map_neg, map_pow, map_one]
     ring_nf
     simp only [hcs4, hcs5, hcs6, hd2_8, hd2_10, hd2_12, hd2_14,
       hd3_10, hd3_12, hd3_14, hd3_16, hd4_14, hd4_16, hc2, hc3, hc4]
     ring)

end U321Specialization

section Fam321Section

variable {F : Type*} [Field F]

lemma fam321A_natDegree_le (i t : F) (k : Fin 4) :
    (fam321AF i t k).natDegree ≤ 3 ∧ (fam321AG i t k).natDegree ≤ 3 := by
  fin_cases k <;> simp only [fam321AF, fam321AG] <;> constructor <;> compute_degree!

lemma fam321B_natDegree_le (i v : F) (k : Fin 4) :
    (fam321BF i v k).natDegree ≤ 3 ∧ (fam321BG i v k).natDegree ≤ 3 := by
  fin_cases k <;> simp only [fam321BF, fam321BG, fam321BQ] <;> constructor <;> compute_degree!

lemma fam321C_natDegree_le (i v : F) (k : Fin 4) :
    (fam321CF i v k).natDegree ≤ 3 ∧ (fam321CG i v k).natDegree ≤ 3 := by
  fin_cases k <;> simp only [fam321CF, fam321CG, fam321CQ] <;> constructor <;> compute_degree!

/-- **Universal Saturated `(3,2,1)` Quartet Theorem for `Fam321_A(i, t)`.** -/
theorem fam321A_universal {i t : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0) (ht : t *
  (t ^ 4 - 1) ≠ 0) :
    let q := fam321AQ i t; let f := fam321AF i t; let g := fam321AG i t
    ((triDet f g 0 1 2).coeff 6 ≠ 0 ∧ (triDet f g 0 1 3).coeff 6 ≠ 0 ∧
     (triDet f g 0 2 3).coeff 6 ≠ 0 ∧ (triDet f g 1 2 3).coeff 6 ≠ 0) ∧
    (∀ a b : Fin 4, a < b → ∀ x : F,
      ((f a).eval x = (f b).eval x ∧ (g a).eval x = (g b).eval x) ↔ (q a b).eval x = 0) ∧
    (∀ a b c d : Fin 4, a < b → c < d → (a, b) ≠ (c, d) →
      ∀ x : F, ¬ ((q a b).eval x = 0 ∧ (q c d).eval x = 0)) := by
  intro q f g
  obtain ⟨ht0, htm1, htp1, htmi, htpi, _, _⟩ := t4_ne hi ht
  obtain ⟨hi3, hi4, _, _, _⟩ := ci_pows hi
  obtain ⟨hi0, h1pi, h1mi⟩ := one_pm_i_ne hi h2
  have h1mi_n : -1 + i ≠ 0 := by rw [show -1 + i = -(1 - i) by ring]; exact neg_ne_zero.mpr h1mi
  obtain ⟨hi3, hi4, hc2, hc3, hc4⟩ := ci_pows hi
  have hf1 : (f 1).coeff 3 = -t * (1 - i) := by
    have : f 1 = C (-t * (1 - i)) * X ^ 3 + C (t * (1 - i) * (t + 1 + i)) * X ^ 2 +
        C (t * (1 - i) * (-(t * (1 + i) + i))) * X + C (t * (1 - i) * t * i) := by
      simp only [f, fam321AF, map_add, map_sub, map_mul, map_neg, map_one]; ring
    rw [this]; exact coeff3_of_cubic _ _ _ _
  have hg1 : (g 1).coeff 3 = 0 := by simp [g, fam321AG]
  have hf2 : (f 2).coeff 3 = 0 := by
    simp only [f, fam321AF]; exact coeff_eq_zero_of_natDegree_lt (by compute_degree!)
  have hg2 : (g 2).coeff 3 = t + i := by
    have : g 2 = C (t + i) * X ^ 3 + C (-i * t * (t + i)) * X ^ 2 +
        C (t * (t + i)) * X + C (-i * t ^ 2 * (t + i)) := by
      simp only [g, fam321AG, map_add, map_mul, map_neg, map_pow]
      ring_nf; simp only [hc2, hc3]; ring
    rw [this]; exact coeff3_of_cubic _ _ _ _
  have hf3 : (f 3).coeff 3 = -t * (1 - i) := by
    have : f 3 = C (-t * (1 - i)) * X ^ 3 + C (t ^ 2 * (1 - i) * (-i)) * X ^ 2 +
        C (t * (1 - i) * (-i) * (t * (1 - i) + 1)) * X +
        C (t ^ 2 * (1 - i) * (t * (1 - i) + 1)) := by
      simp only [f, fam321AF, map_add, map_sub, map_mul, map_neg, map_pow, map_one]
      ring_nf
      simp only [hc2, hc3]
      ring
    rw [this]; exact coeff3_of_cubic _ _ _ _
  have hg3 : (g 3).coeff 3 = i * (t + 1) := by
    have : g 3 = C (i * (t + 1)) * X ^ 3 + C (-t * (t + 1)) * X ^ 2 +
        C (-t * (t + 1)) * X + C (-i * t ^ 2 * (t + 1)) := by
      simp only [g, fam321AG, map_add, map_mul, map_neg, map_pow, map_one]
      ring_nf; simp only [hc2, hc3]; ring
    rw [this]; exact coeff3_of_cubic _ _ _ _
  have hc012 : (triDet f g 0 1 2).coeff 6 = t * (-1 + i) * (t + i) := by
    have hd : triDet f g 0 1 2 = f 1 * g 2 -
      g 1 * f 2 := by simp [triDet, f, g, fam321AF, fam321AG]
    rw [hd, coeff_sub, coeff_mul_33 (fam321A_natDegree_le i t 1).1 (fam321A_natDegree_le i t 2).2,
      coeff_mul_33 (fam321A_natDegree_le i t 1).2 (fam321A_natDegree_le i t 2).1,
      hf1, hf2, hg1, hg2]; ring
  have hc013 : (triDet f g 0 1 3).coeff 6 = -(1 + i) * t * (t + 1) := by
    have hd : triDet f g 0 1 3 = f 1 * g 3 - g 1 * f 3 := by
      simp [triDet, f, g, fam321AF, fam321AG]
    rw [hd, coeff_sub, coeff_mul_33 (fam321A_natDegree_le i t 1).1 (fam321A_natDegree_le i t 3).2,
      coeff_mul_33 (fam321A_natDegree_le i t 1).2 (fam321A_natDegree_le i t 3).1,
      hf1, hf3, hg1, hg3]
    linear_combination (t + t ^ 2) * hi
  have hc023 : (triDet f g 0 2 3).coeff 6 = t * (1 - i) * (t + i) := by
    have hd : triDet f g 0 2 3 = f 2 * g 3 -
      g 2 * f 3 := by simp [triDet, f, g, fam321AF, fam321AG]
    rw [hd, coeff_sub, coeff_mul_33 (fam321A_natDegree_le i t 2).1 (fam321A_natDegree_le i t 3).2,
      coeff_mul_33 (fam321A_natDegree_le i t 2).2 (fam321A_natDegree_le i t 3).1,
      hf2, hf3, hg2, hg3]; ring
  have hc123 : (triDet f g 1 2 3).coeff 6 = (1 + i) * t * (t + 1) := by
    have hfour : triDet f g 1 2 3 = triDet f g 0 2 3 - triDet f g 0 1 3 + triDet f g 0 1 2 := by
      unfold triDet; ring
    rw [hfour, coeff_add, coeff_sub, hc023, hc013, hc012]
    ring_nf
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hc012]; exact mul_ne_zero (mul_ne_zero ht0 h1mi_n) htpi
  · rw [hc013]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h1pi) ht0) htp1
  · rw [hc023]; exact mul_ne_zero (mul_ne_zero ht0 h1mi) htpi
  · rw [hc123]; exact mul_ne_zero (mul_ne_zero h1pi ht0) htp1
  · intro a b hab x
    rcases edge_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun ⟨hf, _⟩ => (mul_eq_zero.mp (show -(t * (1 - i)) * (q 0 1).eval x = 0 by
            have h0 : (f 1).eval x = 0 := hf.symm
            simp only [f, fam321AF, q, fam321AQ, eval_mul, eval_sub, eval_C, eval_X,
              eval_one] at h0 ⊢
            linear_combination h0)).resolve_left (neg_ne_zero.mpr (mul_ne_zero ht0 h1mi)),
        fun hq0 => by
          simp only [q, fam321AQ, eval_mul, eval_sub, eval_C, eval_X, eval_one] at hq0
          have hq1 : (x - 1) * (x - i) * (x - t) = 0 := hq0
          exact ⟨by simp only [f, fam321AF, eval_mul, eval_sub, eval_C, eval_X, eval_one,
                      eval_zero]; linear_combination t * (1 - i) * hq1,
            by simp [g, fam321AG]⟩⟩
    · exact ⟨fun ⟨hf, _⟩ => (mul_eq_zero.mp (by simpa [f, fam321AF, q,
      fam321AQ] using hf.symm)).resolve_left
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) hi0) ht0) htpi),
        fun hq0 => by constructor <;>
          simp [f, g, fam321AF, fam321AG, show x ^ 2 + t = 0 by simpa [q, fam321AQ] using hq0]⟩
    · refine iff_of_quad f g (q 0 3) 0 3 (-t + i * t) 0 (-t - 2 * t ^ 2 - i * t)
        (i + i * t) 0 (-t - t ^ 2)
        (fun y => by simp only [f, fam321AF, q, fam321AQ, eval_sub, eval_mul, eval_add,
          eval_pow, eval_C, eval_X, eval_zero]; ring_nf; simp only [hi, hi3]; ring)
        (fun y => by simp only [g, fam321AG, q, fam321AQ, eval_sub, eval_mul, eval_add,
          eval_pow, eval_C, eval_X, eval_zero]; ring_nf; simp only [hi, hi3]; ring) ?_ x
      refine nz_of_eq (by ring_nf; simp only [hi, hi3, hi4]; ring : _ = -2 * i * t ^ 2 * (t +
    1) ^ 2 * (t +
        i) ^ 2) ?_
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) hi0)
        (pow_ne_zero 2 ht0)) (pow_ne_zero 2 htp1)) (pow_ne_zero 2 htpi)
    · refine iff_of_quad f g (q 1 2) 1 2 (t - i * t) 0 (t + 2 * t ^ 2 + i * t)
        (t + i) 0 (t ^ 2 + i * t)
        (fun y => by simp only [f, fam321AF, q, fam321AQ, eval_sub, eval_mul, eval_add,
          eval_pow, eval_C, eval_X, eval_one]; ring_nf; simp only [hi]; ring)
        (fun y => by simp only [g, fam321AG, q, fam321AQ, eval_sub, eval_mul, eval_add,
          eval_pow, eval_C, eval_X, eval_zero]; ring_nf; simp only [hi, hi3]; ring) ?_ x
      refine nz_of_eq (by ring_nf; simp only [hi, hi3, hi4]; ring : _ = -2 * i * t ^ 2 * (t +
    1) ^ 2 * (t +
        i) ^ 2) ?_
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) hi0)
        (pow_ne_zero 2 ht0)) (pow_ne_zero 2 htp1)) (pow_ne_zero 2 htpi)
    · refine iff_of_lin f g (q 1 3) 1 3 0 (-2 * t - 2 * t ^ 2) (i + i * t) (-t
    - t ^ 2)
        (fun y => by simp only [f, fam321AF, q, fam321AQ, eval_sub, eval_mul, eval_add,
          eval_pow, eval_C, eval_X, eval_one]; ring_nf; simp only [hi, hi3]; ring)
        (fun y => by simp only [g, fam321AG, q, fam321AQ, eval_sub, eval_mul, eval_add,
          eval_pow, eval_C, eval_X, eval_zero]; ring_nf; simp only [hi, hi3]; ring) ?_ x
      exact nz_of_eq (y := 2 * i * t * (t + 1) ^ 2) (by ring)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hi0) ht0) (pow_ne_zero 2 htp1))
    · refine ⟨fun ⟨hf, _⟩ => (mul_eq_zero.mp (by
          have h1 : (f 3).eval x - (f 2).eval x = (q 2 3).eval x * (-t + i * t) := by
            simp only [f, fam321AF, q, fam321AQ, eval_sub, eval_mul, eval_add,
              eval_pow, eval_C, eval_X, eval_one]; ring_nf; simp only [hi, hi3]; ring
          rw [← h1, hf.symm, sub_self])).resolve_right (by
          rw [show -t + i * t = -t * (1 - i) by ring]
          rw [neg_mul]; exact neg_ne_zero.mpr (mul_ne_zero ht0 h1mi)),
        fun hq0 => ⟨(sub_eq_zero.mp (by
            have h1 : (f 3).eval x - (f 2).eval x = (q 2 3).eval x * (-t + i * t) := by
              simp only [f, fam321AF, q, fam321AQ, eval_sub, eval_mul, eval_add,
                eval_pow, eval_C, eval_X, eval_one]; ring_nf; simp only [hi, hi3]; ring
            rw [h1, hq0, zero_mul])).symm,
          (sub_eq_zero.mp (by
            have h2' : (g 3).eval x - (g 2).eval x = (q 2 3).eval x * (-t + i * t) := by
              simp only [g, fam321AG, q, fam321AQ, eval_sub, eval_mul, eval_add,
                eval_pow, eval_C, eval_X, eval_one]; ring_nf; simp only [hi, hi3]; ring
            rw [h2', hq0, zero_mul])).symm⟩⟩
  · refine disj_of_lt (fun a b c d hab hcd hlt x ⟨h1,
              h2'⟩ => ?_)
    rcases pair_lt_cases a b c d hab hcd hlt with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    all_goals simp only [q, fam321AQ, eval_mul, eval_add, eval_sub, eval_pow,
      eval_C, eval_X, eval_one] at h1 h2'
    · rcases mul_eq_zero.mp h1 with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rw [sub_eq_zero.mp h] at h2'; exact htp1 (by linear_combination h2')
        · rw [sub_eq_zero.mp h] at h2'; exact htm1 (by linear_combination h2' - hi)
      · rw [sub_eq_zero.mp h] at h2'; exact mul_ne_zero ht0 htp1 (by linear_combination h2')
    · rw [eq_neg_of_add_eq_zero_left h2'] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact htmi (by linear_combination i * h + t * hi)
        · exact htp1 (by linear_combination i * h + (t + 1) * hi)
      · exact mul_ne_zero h1pi ht0 (by linear_combination -h)
    · rw [sub_eq_zero.mp h2'] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact htpi (by linear_combination -i * h + t * hi)
        · exact htm1 (by linear_combination -i * h + (t - 1) * hi)
      · exact mul_ne_zero h1mi ht0 (by linear_combination -h)
    · rcases mul_eq_zero.mp h1 with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rw [sub_eq_zero.mp h] at h2'; exact htmi (by linear_combination -i * h2' + t * hi)
        · rw [sub_eq_zero.mp h] at h2'; exact htpi (by linear_combination -i * h2' + i * hi +
          t * hi)
      · rw [sub_eq_zero.mp h] at h2'; exact mul_ne_zero ht0 htpi (by linear_combination h2')
    · rcases mul_eq_zero.mp h1 with h | h <;> rcases mul_eq_zero.mp h2' with h' | h'
      · rcases mul_eq_zero.mp h with h | h <;> rcases mul_eq_zero.mp h' with h' | h'
        · exact h2 (by linear_combination h' - h)
        · exact h1pi (by linear_combination h' - h)
        · exact h1pi (by linear_combination h' - h)
        · exact mul_ne_zero h2 hi0 (by linear_combination h' - h)
      · rcases mul_eq_zero.mp h with h | h
        · exact htp1 (by linear_combination h' - h)
        · exact htpi (by linear_combination h' - h)
      · rcases mul_eq_zero.mp h' with h' | h'
        · exact htp1 (by linear_combination h' - h)
        · exact htpi (by linear_combination h' - h)
      · exact mul_ne_zero h2 ht0 (by linear_combination h' - h)
    · rw [eq_neg_of_add_eq_zero_left h2'] at h1
      exact mul_ne_zero ht0 htm1 (by linear_combination -h1 + t ^ 2 * hi)
    · rw [sub_eq_zero.mp h2'] at h1
      exact mul_ne_zero ht0 htm1 (by linear_combination -h1 + t ^ 2 * hi)
    · exact mul_ne_zero ht0 h1mi (by linear_combination h1 - h2')
    · rcases mul_eq_zero.mp h2' with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rw [eq_neg_of_add_eq_zero_left h] at h1; exact htp1 (by linear_combination h1)
        · rw [eq_neg_of_add_eq_zero_left h] at h1; exact htm1 (by linear_combination h1 - hi)
      · rw [eq_neg_of_add_eq_zero_left h] at h1
        exact mul_ne_zero ht0 htp1 (by linear_combination h1)
    · exact mul_ne_zero (mul_ne_zero h2 hi0) ht0 (by linear_combination h1 - h2')
    · rw [eq_neg_of_add_eq_zero_left h1] at h2'
      exact mul_ne_zero ht0 htmi (by linear_combination -h2' + t ^ 2 * hi)
    · rw [eq_neg_of_add_eq_zero_left h1] at h2'
      rcases mul_eq_zero.mp h2' with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact htpi (by linear_combination i * h + t * hi)
        · exact htm1 (by linear_combination i * h + (t - 1) * hi)
      · exact mul_ne_zero h1mi ht0 (by linear_combination h)
    · rw [sub_eq_zero.mp h1] at h2'
      exact mul_ne_zero ht0 htmi (by linear_combination -h2' + t ^ 2 * hi)
    · rw [sub_eq_zero.mp h1] at h2'
      rcases mul_eq_zero.mp h2' with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact htmi (by linear_combination -i * h + t * hi)
        · exact htp1 (by linear_combination -i * h + (t + 1) * hi)
      · exact mul_ne_zero h1pi ht0 (by linear_combination h)
    · rcases mul_eq_zero.mp h2' with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rw [eq_neg_of_add_eq_zero_left h] at h1; exact htmi (by linear_combination -i * h1 +
          t * hi)
        · rw [eq_neg_of_add_eq_zero_left h] at h1; exact htpi (by linear_combination -i * h1 +
          i * hi + t * hi)
      · rw [eq_neg_of_add_eq_zero_left h] at h1
        exact mul_ne_zero ht0 htpi (by linear_combination h1)

/-- **Universal Saturated `(3,2,1)` Quartet Theorem for `Fam321_B(i, v)`**
(derived directly from `u321_universal` + `u321_specializes_to_fam321B`). -/
theorem fam321B_universal {i v : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0) (hv : v *
  (v ^ 8 - 1) ≠ 0) :
    let q := fam321BQ i v; let f := fam321BF i v; let g := fam321BG i v
    ((triDet f g 0 1 2).coeff 6 ≠ 0 ∧ (triDet f g 0 1 3).coeff 6 ≠ 0 ∧
     (triDet f g 0 2 3).coeff 6 ≠ 0 ∧ (triDet f g 1 2 3).coeff 6 ≠ 0) ∧
    (∀ a b : Fin 4, a < b → ∀ x : F,
      ((f a).eval x = (f b).eval x ∧ (g a).eval x = (g b).eval x) ↔ (q a b).eval x = 0) ∧
    (∀ a b c d : Fin 4, a < b → c < d → (a, b) ≠ (c, d) →
      ∀ x : F, ¬ ((q a b).eval x = 0 ∧ (q c d).eval x = 0)) := by
  intro q f g
  obtain ⟨hv0, hv2, hv2m, hv2p, hv2mi, hv2pi, hv4p, _, _, _, _⟩ := v8_ne hi hv
  obtain ⟨hi0, h1pi, h1mi⟩ := one_pm_i_ne hi h2
  have hs_valid : U321Valid v (i / v ^ 2) := by
    have hs0 : i / v ^ 2 ≠ 0 := div_ne_zero hi0 hv2
    have hsm : i / v ^ 2 - 1 ≠ 0 := fun h => hv2mi (by
      have := congrArg (· * v ^ 2) h; field_simp [hv2] at this; linear_combination -this)
    have hsp : i / v ^ 2 + 1 ≠ 0 := fun h => hv2pi (by
      have := congrArg (· * v ^ 2) h; field_simp [hv2] at this; linear_combination this)
    have hu2sm : v ^ 2 * (i / v ^ 2) - 1 ≠ 0 := by
      rw [mul_div_cancel₀ _ hv2]; exact fun h => h1mi (by linear_combination -h)
    have hu2sp : v ^ 2 * (i / v ^ 2) + 1 ≠ 0 := by
      rw [mul_div_cancel₀ _ hv2]; exact fun h => h1pi (by linear_combination h)
    have hu2s2m : v ^ 2 * (i / v ^ 2) ^ 2 - 1 ≠ 0 := fun h => hv2p (by
      have := congrArg (· * v ^ 2) h; field_simp [hv2] at this; linear_combination -this + hi)
    have hu2s2p : v ^ 2 * (i / v ^ 2) ^ 2 + 1 ≠ 0 := fun h => hv2m (by
      have := congrArg (· * v ^ 2) h; field_simp [hv2] at this; linear_combination this - hi)
    have hu4sm : v ^ 4 * (i / v ^ 2) - 1 ≠ 0 := fun h => hv4p (by
      have heq : i * v ^ 2 = 1 := by field_simp [hv2] at h; linear_combination h
      linear_combination -(i * v ^ 2 + 1) * heq + v ^ 4 * hi)
    have hu4s3m : v ^ 4 * (i / v ^ 2) ^ 3 - 1 ≠ 0 := fun h => hv2pi (by
      have := congrArg (· * v ^ 2) h; field_simp [hv2] at this; linear_combination -this + i * hi)
    have hu6s4m : v ^ 6 * (i / v ^ 2) ^ 4 - 1 ≠ 0 := fun h => hv2m (by
      have := congrArg (· * v ^ 2) h; field_simp [hv2] at this
      linear_combination -this + (i ^ 2 - 1) * hi)
    have hu6s2m : v ^ 6 * (i / v ^ 2) ^ 2 - 1 ≠ 0 := fun h => hv2p (by
      have := congrArg (· * v ^ 2) h; field_simp [hv2] at this; linear_combination -this +
        v ^ 2 * hi)
    have hu6s2p : v ^ 6 * (i / v ^ 2) ^ 2 + 1 ≠ 0 := fun h => hv2m (by
      have := congrArg (· * v ^ 2) h; field_simp [hv2] at this
      linear_combination -this + v ^ 2 * hi)
    exact ⟨hv0, hs0, hv2m, hv2p, hsm, hsp, hu2sm, hu2sp, hu2s2m, hu2s2p,
      hu4sm, hu4s3m, hu6s4m, hu6s2m, hu6s2p⟩
  obtain ⟨huc, huedge, hudisj⟩ := u321_universal h2 hs_valid
  obtain ⟨hdet, hmap⟩ := u321_specializes_to_fam321B hi hv0
  let p : Fin 4 → Fin 4 | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
  let srcF : Fin 4 → F[X] := fun k => C (v ^ 8) * (u321F v (i / v ^ 2) (p k) -
    u321F v (i / v ^ 2) 1)
  let srcG : Fin 4 → F[X] := fun k => C (v ^ 8) * (u321G v (i / v ^ 2) (p k) -
    u321G v (i / v ^ 2) 1)
  have hdet_ne : (-(1 + i) * v ^ 4) * ((i - 1) * v ^ 6) ≠ 0 := by
    rw [hdet]; exact mul_ne_zero h2 (pow_ne_zero 10 hv0)
  have hv8 : v ^ 8 ≠ 0 := pow_ne_zero 8 hv0
  have htri_rel : ∀ a b c : Fin 4,
      C (v ^ 16) * triDet (u321F v (i / v ^ 2)) (u321G v (i / v ^ 2)) (p a) (p b) (p c) =
      C ((-(1 + i) * v ^ 4) * ((i - 1) * v ^ 6)) * triDet f g a b c := by
    intro a b c
    have h1 : C (v ^ 16) * triDet (u321F v (i / v ^ 2)) (u321G v (i / v ^ 2)) (p a) (p b) (p c) =
        triDet srcF srcG a b c := by
      unfold triDet; dsimp only [srcF, srcG]
      rw [show (v ^ 16 : F) = v ^ 8 * v ^ 8 by ring, map_mul]; ring
    rw [h1]
    obtain ⟨ha1, ha2⟩ := hmap a; obtain ⟨hb1, hb2⟩ := hmap b; obtain ⟨hc1, hc2⟩ := hmap c
    unfold triDet; dsimp only [srcF, srcG, f, g] at ha1 ha2 hb1 hb2 hc1 hc2 ⊢
    rw [ha1, ha2, hb1, hb2, hc1, hc2]; simp only [map_mul]; ring
  have hcq : ∀ a b c : Fin 4,
      (triDet (u321F v (i / v ^ 2)) (u321G v (i / v ^ 2)) (p a) (p b) (p c)).coeff 6 ≠ 0 →
      (triDet f g a b c).coeff 6 ≠ 0 := fun a b c hne h0 => by
    have hs := congrArg (fun r : F[X] => r.coeff 6) (htri_rel a b c)
    simp only [coeff_C_mul, h0, mul_zero] at hs
    exact mul_ne_zero (pow_ne_zero 16 hv0) hne hs
  have hq_rel : ∀ a b : Fin 4, a < b → ∀ x : F,
      (u321Q v (i / v ^ 2) (min (p a) (p b)) (max (p a) (p b))).eval x = 0 ↔
        (q a b).eval x = 0 := by
    intro a b hab x
    rcases edge_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals simp only [p, min_def, max_def, Fin.reduceLE, ↓reduceIte, u321Q, q, fam321BQ,
      eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_one]
    · rw [show v ^ 4 * (i / v ^ 2) = i * v ^ 2 by field_simp [hv2]]
    · rw [show v ^ 4 * (i / v ^ 2) = i * v ^ 2 by field_simp [hv2]]
    · constructor <;> intro h
      · have := congrArg (· * v ^ 2) h; field_simp [hv2] at this
        linear_combination -i * this + x * hi
      · field_simp [hv2]; linear_combination i * h - v ^ 2 * hi
    · rw [show v ^ 2 * (i / v ^ 2) = i by field_simp [hv2]]
    · rw [show v ^ 4 * (i / v ^ 2) ^ 2 = -1 by field_simp [hv2]; exact hi]; ring_nf
  have hfg_iff : ∀ a b : Fin 4, a < b → ∀ x : F,
      ((f a).eval x = (f b).eval x ∧ (g a).eval x = (g b).eval x) ↔
      ((u321F v (i / v ^ 2) (min (p a) (p b))).eval x = (u321F v (i / v ^ 2) (max (p a) (p
        b))).eval x ∧
       (u321G v (i / v ^ 2) (min (p a) (p b))).eval x = (u321G v (i / v ^ 2) (max (p a) (p
         b))).eval x) := by
    intro a b _ x
    obtain ⟨ha1, ha2⟩ := hmap a; obtain ⟨hb1, hb2⟩ := hmap b
    have hdet_d : (-(1 + i) * v ^ 4) ≠ 0 ∧ ((i - 1) * v ^ 6) ≠ 0 :=
      ⟨left_ne_zero_of_mul hdet_ne, right_ne_zero_of_mul hdet_ne⟩
    have hs_iff : ((f a).eval x = (f b).eval x ∧ (g a).eval x = (g b).eval x) ↔
        ((srcF a).eval x = (srcF b).eval x ∧ (srcG a).eval x = (srcG b).eval x) := by
      have ea1 := congrArg (eval x) ha1; have ea2 := congrArg (eval x) ha2
      have eb1 := congrArg (eval x) hb1; have eb2 := congrArg (eval x) hb2
      dsimp only [srcF, srcG, f, g] at ea1 ea2 eb1 eb2 ⊢
      simp only [eval_add, eval_mul, eval_C] at ea1 ea2 eb1 eb2
      refine ⟨fun ⟨hf, hg⟩ => ⟨by rw [eval_mul, eval_C, eval_mul, eval_C, ea1, eb1, hf, hg],
          by rw [eval_mul, eval_C, eval_mul, eval_C, ea2, eb2, hg]⟩,
        fun ⟨hsf, hsg⟩ => ?_⟩
      simp only [eval_mul, eval_C] at hsf hsg
      have hg : (fam321BG i v a).eval x = (fam321BG i v b).eval x := mul_left_cancel₀ hdet_d.2
        (by rw [← ea2, ← eb2, hsg])
      exact ⟨mul_left_cancel₀ hdet_d.1 (by
        linear_combination -ea1 + eb1 + hsf - ((i - 1) * v ^ 6 + (1 + i) * v ^ 4) * hg), hg⟩
    rw [hs_iff]; dsimp only [srcF, srcG]
    simp only [eval_mul, eval_sub, eval_C]
    constructor
    · rintro ⟨hf, hg⟩
      have h1 : (u321F v (i / v ^ 2) (p a)).eval x = (u321F v (i / v ^ 2) (p b)).eval x :=
        sub_left_inj.mp (mul_left_cancel₀ hv8 hf)
      have h2' : (u321G v (i / v ^ 2) (p a)).eval x = (u321G v (i / v ^ 2) (p b)).eval x :=
        sub_left_inj.mp (mul_left_cancel₀ hv8 hg)
      by_cases hle : p a ≤ p b
      · rw [min_eq_left hle, max_eq_right hle]; exact ⟨h1, h2'⟩
      · rw [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle)]; exact ⟨h1.symm,
        h2'.symm⟩
    · intro h
      have ⟨h1, h2'⟩ : (u321F v (i / v ^ 2) (p a)).eval x = (u321F v (i / v ^ 2) (p b)).eval x ∧
          (u321G v (i / v ^ 2) (p a)).eval x = (u321G v (i / v ^ 2) (p b)).eval x := by
        by_cases hle : p a ≤ p b
        · rw [min_eq_left hle, max_eq_right hle] at h; exact h
        · rw [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle)] at h
          exact ⟨h.1.symm, h.2.symm⟩
      exact ⟨by rw [h1], by rw [h2']⟩
  have hp_lt : ∀ a b : Fin 4, a < b → min (p a) (p b) < max (p a) (p b) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp only [Fin.lt_def] at hab <;> try omega
    all_goals decide
  refine ⟨⟨hcq 0 1 2 ?_, hcq 0 1 3 ?_, hcq 0 2 3 ?_, hcq 1 2 3 ?_⟩,
    fun a b hab x => (hfg_iff a b hab x).trans
      ((huedge _ _ (hp_lt a b hab) x).trans (hq_rel a b hab x)),
    fun a b c d hab hcd hne x ⟨h1, h2'⟩ => ?_⟩
  · have : triDet (u321F v (i / v ^ 2)) (u321G v (i / v ^ 2)) 1 0 3 =
        -triDet (u321F v (i / v ^ 2)) (u321G v (i / v ^ 2)) 0 1 3 := by unfold triDet; ring
    simp only [p, this, coeff_neg]; exact neg_ne_zero.mpr huc.2.1
  · have : triDet (u321F v (i / v ^ 2)) (u321G v (i / v ^ 2)) 1 0 2 =
        -triDet (u321F v (i / v ^ 2)) (u321G v (i / v ^ 2)) 0 1 2 := by unfold triDet; ring
    simp only [p, this, coeff_neg]; exact neg_ne_zero.mpr huc.1
  · have : triDet (u321F v (i / v ^ 2)) (u321G v (i / v ^ 2)) 1 3 2 =
        -triDet (u321F v (i / v ^ 2)) (u321G v (i / v ^ 2)) 1 2 3 := by unfold triDet; ring
    simp only [p, this, coeff_neg]; exact neg_ne_zero.mpr huc.2.2.2
  · have : triDet (u321F v (i / v ^ 2)) (u321G v (i / v ^ 2)) 0 3 2 =
        -triDet (u321F v (i / v ^ 2)) (u321G v (i / v ^ 2)) 0 2 3 := by unfold triDet; ring
    simp only [p, this, coeff_neg]; exact neg_ne_zero.mpr huc.2.2.1
  · have hpair_ne : (min (p a) (p b), max (p a) (p b)) ≠
        (min (p c) (p d), max (p c) (p d)) := by
      intro heq; apply hne
      rcases edge_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases edge_cases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | (exfalso; revert heq; decide)
    exact hudisj _ _ _ _ (hp_lt a b hab) (hp_lt c d hcd) hpair_ne x
      ⟨(hq_rel a b hab x).mpr h1, (hq_rel c d hcd x).mpr h2'⟩

/-- **Universal Saturated `(3,2,1)` Quartet Theorem for `Fam321_C(i, v)`.** -/
theorem fam321C_universal {i v : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0) (hv : v *
  (v ^ 8 - 1) ≠ 0) :
    let q := fam321CQ i v; let f := fam321CF i v; let g := fam321CG i v
    ((triDet f g 0 1 2).coeff 6 ≠ 0 ∧ (triDet f g 0 1 3).coeff 6 ≠ 0 ∧
     (triDet f g 0 2 3).coeff 6 ≠ 0 ∧ (triDet f g 1 2 3).coeff 6 ≠ 0) ∧
    (∀ a b : Fin 4, a < b → ∀ x : F,
      ((f a).eval x = (f b).eval x ∧ (g a).eval x = (g b).eval x) ↔ (q a b).eval x = 0) ∧
    (∀ a b c d : Fin 4, a < b → c < d → (a, b) ≠ (c, d) →
      ∀ x : F, ¬ ((q a b).eval x = 0 ∧ (q c d).eval x = 0)) := by
  intro q f g
  obtain ⟨hv0, hv2, hv2m, hv2p, hv2mi, hv2pi, hv4p, hvm1, hvp1, hvmi, hvpi⟩ := v8_ne hi hv
  obtain ⟨hi0, h1pi, h1mi⟩ := one_pm_i_ne hi h2
  obtain ⟨hi3, hi4, hc2, hc3, hc4⟩ := ci_pows hi
  have hf1 : (f 1).coeff 3 = -(v ^ 2 - i) := by
    have : f 1 = C (-(v ^ 2 - i)) * X ^ 3 + C (v ^ 2 - i) * X ^ 2 +
        C ((v ^ 2 - i) * v ^ 2) * X + C (-(v ^ 2 - i) * v ^ 2) := by
      simp only [f, fam321CF, fam321CQ, map_sub, map_mul, map_neg, map_pow]; ring
    rw [this]; exact coeff3_of_cubic _ _ _ _
  have hg1 : (g 1).coeff 3 = 0 := by simp [g, fam321CG]
  have hf2 : (f 2).coeff 3 = 0 := by
    simp only [f, fam321CF, fam321CQ]; exact coeff_eq_zero_of_natDegree_lt (by compute_degree!)
  have hg2 : (g 2).coeff 3 = v ^ 2 + 1 := by
    have : g 2 = C (v ^ 2 + 1) * X ^ 3 + C (-i * (v ^ 2 + 1)) * X ^ 2 +
        C (-i * v ^ 2 * (v ^ 2 + 1)) * X + C (-v ^ 2 * (v ^ 2 + 1)) := by
      simp only [g, fam321CG, fam321CQ, map_add, map_mul, map_neg, map_pow, map_one]
      ring_nf
      simp only [hc2]
      ring
    rw [this]; exact coeff3_of_cubic _ _ _ _
  have hf3 : (f 3).coeff 3 = -(v ^ 2 + i) := by
    have : f 3 = C (-(v ^ 2 + i)) * X ^ 3 +
        C ((1 - i) * (1 + v ^ 2 - i * v ^ 2) - (v ^ 2 + 1)) * X ^ 2 +
        C ((1 - i) * (v ^ 2 - i * v ^ 2 - i * v ^ 4) + (v ^ 2 + 1) * i * v ^ 2) * X +
        C ((1 - i) * (-i * v ^ 4) + (v ^ 2 + 1) * i * v ^ 2) := by
      simp only [f, fam321CF, fam321CQ, map_add, map_sub, map_mul, map_neg, map_pow, map_one]
      ring_nf
    rw [this]; exact coeff3_of_cubic _ _ _ _
  have hg3 : (g 3).coeff 3 = 1 - i := by
    have : g 3 = C (1 - i) * X ^ 3 + C ((1 - i) * (1 + v ^ 2 - i * v ^ 2)) * X ^ 2 +
        C ((1 - i) * (v ^ 2 - i * v ^ 2 - i * v ^ 4)) * X + C ((1 - i) * (-i * v ^ 4)) := by
      simp only [g, fam321CG, fam321CQ, map_add, map_sub, map_mul, map_neg, map_pow, map_one]
      ring_nf
    rw [this]; exact coeff3_of_cubic _ _ _ _
  have hc012 : (triDet f g 0 1 2).coeff 6 = -(v ^ 2 + 1) * (v ^ 2 - i) := by
    have hd : triDet f g 0 1 2 = f 1 * g 2 -
      g 1 * f 2 := by simp [triDet, f, g, fam321CF, fam321CG]
    rw [hd, coeff_sub, coeff_mul_33 (fam321C_natDegree_le i v 1).1 (fam321C_natDegree_le i v 2).2,
      coeff_mul_33 (fam321C_natDegree_le i v 1).2 (fam321C_natDegree_le i v 2).1,
      hf1, hf2, hg1, hg2]; ring
  have hc013 : (triDet f g 0 1 3).coeff 6 = (-1 + i) * (v ^ 2 - i) := by
    have hd : triDet f g 0 1 3 = f 1 * g 3 -
      g 1 * f 3 := by simp [triDet, f, g, fam321CF, fam321CG]
    rw [hd, coeff_sub, coeff_mul_33 (fam321C_natDegree_le i v 1).1 (fam321C_natDegree_le i v 3).2,
      coeff_mul_33 (fam321C_natDegree_le i v 1).2 (fam321C_natDegree_le i v 3).1,
      hf1, hf3, hg1, hg3]; ring
  have hc023 : (triDet f g 0 2 3).coeff 6 = (v ^ 2 + 1) * (v ^ 2 + i) := by
    have hd : triDet f g 0 2 3 = f 2 * g 3 -
      g 2 * f 3 := by simp [triDet, f, g, fam321CF, fam321CG]
    rw [hd, coeff_sub, coeff_mul_33 (fam321C_natDegree_le i v 2).1 (fam321C_natDegree_le i v 3).2,
      coeff_mul_33 (fam321C_natDegree_le i v 2).2 (fam321C_natDegree_le i v 3).1,
      hf2, hf3, hg2, hg3]; ring
  have hc123 : (triDet f g 1 2 3).coeff 6 = (1 + i) * (v ^ 2 + i) := by
    have hfour : triDet f g 1 2 3 = triDet f g 0 2 3 - triDet f g 0 1 3 + triDet f g 0 1 2 := by
      unfold triDet; ring
    rw [hfour, coeff_add, coeff_sub, hc023, hc013, hc012]
    ring_nf
  have h1mi_n : -1 + i ≠ 0 := by rw [show -1 + i = -(1 - i) by ring]; exact neg_ne_zero.mpr h1mi
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hc012]; exact mul_ne_zero (neg_ne_zero.mpr hv2p) hv2mi
  · rw [hc013]; exact mul_ne_zero h1mi_n hv2mi
  · rw [hc023]; exact mul_ne_zero hv2p hv2pi
  · rw [hc123]; exact mul_ne_zero h1pi hv2pi
  · intro a b hab x
    rcases edge_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun ⟨hf, _⟩ => (mul_eq_zero.mp (by simpa [f, fam321CF, q] using hf.symm)).resolve_left
          (neg_ne_zero.mpr hv2mi),
        fun hq0 => by constructor <;>
          simp [f, g, fam321CF, fam321CG, show (fam321CQ i v 0 1).eval x = 0 from hq0]⟩
    · exact ⟨fun ⟨hf, _⟩ => (mul_eq_zero.mp (by simpa [f, fam321CF, q] using hf.symm)).resolve_left
          (mul_ne_zero (neg_ne_zero.mpr h1pi) hv2p),
        fun hq0 => by constructor <;>
          simp [f, g, fam321CF, fam321CG, show (fam321CQ i v 0 2).eval x = 0 from hq0]⟩
    · refine iff_of_quad f g (q 0 3) 0 3 (-v ^ 2 - i) (-2 * i * v ^ 2) (-v ^ 4 + i * v ^ 2)
        (1 - i) (-2 * i * v ^ 2) (-v ^ 4 - i * v ^ 4)
        (fun y => by simp only [f, fam321CF, q, fam321CQ, eval_sub, eval_mul, eval_add,
          eval_pow, eval_C, eval_X, eval_one, eval_zero]; ring_nf; simp only [hi]; ring)
        (fun y => by simp only [g, fam321CG, q, fam321CQ, eval_sub, eval_mul, eval_add,
          eval_C, eval_X, eval_one, eval_zero]; ring_nf; simp only [hi]; ring) ?_ x
      refine nz_of_eq (y := -2 * i * v ^ 4 * (v ^ 2 + 1) ^ 2 * (v ^ 4 + 1))
        (by ring_nf; simp only [hi, hi3, hi4]; ring) ?_
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) hi0)
        (pow_ne_zero 4 hv0)) (pow_ne_zero 2 hv2p)) hv4p
    · refine iff_of_quad f g (q 1 2) 1 2 (v ^ 2 - i) (-2 * v ^ 2) (-v ^ 4 - i * v ^ 2)
        (1 + v ^ 2) 0 (-i * v ^ 2 - i * v ^ 4)
        (fun y => by simp only [f, fam321CF, q, fam321CQ, eval_sub, eval_mul,
          eval_pow, eval_C, eval_X, eval_one]; ring_nf; simp only [hi]; ring)
        (fun y => by simp only [g, fam321CG, q, fam321CQ, eval_sub, eval_mul,
          eval_pow, eval_C, eval_X, eval_zero]; ring) ?_ x
      refine nz_of_eq (y := 2 * i * v ^ 4 * (v ^ 2 + 1) ^ 2 * (v ^ 4 + 1))
        (by ring_nf; simp only [hi, hi3, hi4]; ring) ?_
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hi0)
        (pow_ne_zero 4 hv0)) (pow_ne_zero 2 hv2p)) hv4p
    · refine iff_of_lin f g (q 1 3) 1 3 (-2 * i) 0 (1 - i) (1 - i)
        (fun y => by simp only [f, fam321CF, q, fam321CQ, eval_sub, eval_mul, eval_add,
          eval_pow, eval_C, eval_X, eval_one]; ring_nf; simp only [hi]; ring)
        (fun y => by simp only [g, fam321CG, q, fam321CQ, eval_sub, eval_mul, eval_add,
          eval_C, eval_X, eval_one, eval_zero]; ring) ?_ x
      refine nz_of_eq (by ring_nf; simp only [hi]; ring : _ = -2 * (1 + i)) ?_
      exact mul_ne_zero (neg_ne_zero.mpr h2) h1pi
    · exact ⟨fun ⟨hf, _⟩ => (mul_eq_zero.mp (by
          have h1 : (f 3).eval x - (f 2).eval x = (q 2 3).eval x * (-v ^ 2 - i) := by
            simp only [f, fam321CF, q, fam321CQ, eval_sub, eval_mul, eval_add,
              eval_pow, eval_C, eval_X, eval_one]; ring_nf; simp only [hi]; ring
          rw [← h1, hf.symm, sub_self])).resolve_right (by
          rw [show -v ^ 2 - i = -(v ^ 2 + i) by ring]; exact neg_ne_zero.mpr hv2pi),
        fun hq0 => ⟨(sub_eq_zero.mp (by
            have h1 : (f 3).eval x - (f 2).eval x = (q 2 3).eval x * (-v ^ 2 - i) := by
              simp only [f, fam321CF, q, fam321CQ, eval_sub, eval_mul, eval_add,
                eval_pow, eval_C, eval_X, eval_one]; ring_nf; simp only [hi]; ring
            rw [h1, hq0, zero_mul])).symm,
          (sub_eq_zero.mp (by
            have h2' : (g 3).eval x - (g 2).eval x = (q 2 3).eval x * (-v ^ 2 - i) := by
              simp only [g, fam321CG, q, fam321CQ, eval_sub, eval_mul, eval_add,
                eval_pow, eval_C, eval_X, eval_one]; ring_nf; simp only [hi]; ring
            rw [h2', hq0, zero_mul])).symm⟩⟩
  · refine disj_of_lt (fun a b c d hab hcd hlt x ⟨h1,
              h2'⟩ => ?_)
    rcases pair_lt_cases a b c d hab hcd hlt with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    all_goals simp only [q, fam321CQ, eval_mul, eval_add, eval_sub, eval_pow,
      eval_C, eval_X, eval_one] at h1 h2'
    -- 0: (01,02): (x^2-v^2)(x-1)=0, x^2-iv^2=0
    · rcases mul_eq_zero.mp h1 with h | h
      · exact mul_ne_zero hv2 h1mi (by linear_combination h2' - h)
      · rw [sub_eq_zero.mp h] at h2'; exact hv2pi (by linear_combination i * h2' + v ^ 2 * hi)
    -- 1: (01,03): (x^2-v^2)(x-1)=0, x+1=0
    · rw [eq_neg_of_add_eq_zero_left h2'] at h1
      exact mul_ne_zero h2 hv2m (by linear_combination h1)
    -- 2: (01,12): (x^2-v^2)(x-1)=0, x-i=0
    · rw [sub_eq_zero.mp h2'] at h1
      exact mul_ne_zero hv2p h1mi (by linear_combination h1 - (i - 1) * hi)
    -- 3: (01,13): (x^2-v^2)(x-1)=0, (x+v^2)(x-iv^2)=0
    · rcases mul_eq_zero.mp h1 with h | h <;> rcases mul_eq_zero.mp h2' with h' | h'
      · rw [eq_neg_of_add_eq_zero_left h'] at h
        exact mul_ne_zero hv2 hv2m (by linear_combination h)
      · rw [sub_eq_zero.mp h'] at h
        exact mul_ne_zero hv2 hv2p (by linear_combination -h + v ^ 4 * hi)
      · rw [sub_eq_zero.mp h] at h'; exact hv2p (by linear_combination h')
      · rw [sub_eq_zero.mp h] at h'
        exact hv4p (by linear_combination (1 + i * v ^ 2) * h' + v ^ 4 * hi)
    -- 4: (01,23): (x^2-v^2)(x-1)=0, (x^2+v^2)(x+i)=0
    · rcases mul_eq_zero.mp h1 with h | h <;> rcases mul_eq_zero.mp h2' with h' | h'
      · exact mul_ne_zero h2 hv2 (by linear_combination h' - h)
      · rw [eq_neg_of_add_eq_zero_left h'] at h
        exact hv2p (by linear_combination -h + hi)
      · rw [sub_eq_zero.mp h] at h'; exact hv2p (by linear_combination h')
      · exact h1pi (by linear_combination h' - h)
    -- 5: (02,03): x^2-iv^2=0, x+1=0
    · rw [eq_neg_of_add_eq_zero_left h2'] at h1
      exact hv2pi (by linear_combination i * h1 + v ^ 2 * hi)
    -- 6: (02,12): x^2-iv^2=0, x-i=0
    · rw [sub_eq_zero.mp h2'] at h1
      exact hv2mi (by linear_combination i * h1 + v ^ 2 * hi - i * hi)
    -- 7: (02,13): x^2-iv^2=0, (x+v^2)(x-iv^2)=0
    · rcases mul_eq_zero.mp h2' with h | h
      · rw [eq_neg_of_add_eq_zero_left h] at h1
        exact mul_ne_zero hv2 hv2mi (by linear_combination h1)
      · rw [sub_eq_zero.mp h] at h1
        exact mul_ne_zero hv2 hv2pi (by linear_combination -h1 + v ^ 4 * hi)
    -- 8: (02,23): x^2-iv^2=0, (x^2+v^2)(x+i)=0
    · rcases mul_eq_zero.mp h2' with h | h
      · exact mul_ne_zero hv2 h1pi (by linear_combination h - h1)
      · rw [eq_neg_of_add_eq_zero_left h] at h1
        exact hv2mi (by linear_combination i * h1 + v ^ 2 * hi - i * hi)
    -- 9: (03,12): x+1=0, x-i=0
    · exact h1pi (by linear_combination h1 - h2')
    -- 10: (03,13): x+1=0, (x+v^2)(x-iv^2)=0
    · rw [eq_neg_of_add_eq_zero_left h1] at h2'
      rcases mul_eq_zero.mp h2' with h | h
      · exact hv2m (by linear_combination h)
      · exact hv2mi (by linear_combination i * h + v ^ 2 * hi)
    -- 11: (03,23): x+1=0, (x^2+v^2)(x+i)=0
    · rw [eq_neg_of_add_eq_zero_left h1] at h2'
      rcases mul_eq_zero.mp h2' with h | h
      · exact hv2p (by linear_combination h)
      · exact h1mi (by linear_combination -h)
    -- 12: (12,13): x-i=0, (x+v^2)(x-iv^2)=0
    · rw [sub_eq_zero.mp h1] at h2'
      rcases mul_eq_zero.mp h2' with h | h
      · exact hv2pi (by linear_combination h)
      · exact hv2m (by linear_combination i * h - (1 - v ^ 2) * hi)
    -- 13: (12,23): x-i=0, (x^2+v^2)(x+i)=0
    · rw [sub_eq_zero.mp h1] at h2'
      rcases mul_eq_zero.mp h2' with h | h
      · exact hv2m (by linear_combination h - hi)
      · exact mul_ne_zero h2 hi0 (by linear_combination h)
    -- 14: (13,23): (x+v^2)(x-iv^2)=0, (x^2+v^2)(x+i)=0
    · rcases mul_eq_zero.mp h1 with h | h <;> rcases mul_eq_zero.mp h2' with h' | h'
      · rw [eq_neg_of_add_eq_zero_left h] at h'
        exact mul_ne_zero hv2 hv2p (by linear_combination h')
      · rw [eq_neg_of_add_eq_zero_left h] at h'; exact hv2mi (by linear_combination -h')
      · rw [sub_eq_zero.mp h] at h'
        exact mul_ne_zero hv2 hv2m (by linear_combination -h' + v ^ 4 * hi)
      · rw [sub_eq_zero.mp h] at h'; exact hv2p (by
          have : i * (v ^ 2 + 1) = 0 := by linear_combination h'
          exact (mul_eq_zero.mp this).resolve_left hi0)

end Fam321Section

section Fam321Separation

variable {F : Type*} [Field F]

private lemma res_quad_lin (a b c A B x : F) (hq : a * x ^ 2 + b * x + c = 0)
    (hl : A * x + B = 0) : a * B ^ 2 - b * A * B + c * A ^ 2 = 0 := by
  linear_combination (a * B - a * A * x - b * A) * hl + A ^ 2 * hq

private lemma polyPA_of_quad_u (_ : (2 : F) ≠ 0) (u j : F)
    (hq : (4) * u ^ 2 + (-4) * u + (289) = 0)
    (hj : j * (4 * (u - 1) ^ 2) = (u + 3) ^ 3) : polyPA j = 0 := by
  have hnum : (4 : F) * (u + 3) ^ 3 = (-141 : F) * u + (-2782 : F) := by
    linear_combination (10 + u) * hq
  have hden : (4 : F) * (4 * (u - 1) ^ 2) = (-16 : F) * u + (-1140 : F) := by
    linear_combination (4) * hq
  have hl : ((-16 : F) * j - (-141 : F)) * u + ((-1140 : F) * j - (-2782 : F)) = 0 := by
    linear_combination (4 : F) * hj - j * hden + hnum
  have hr := res_quad_lin (4) (-4) (289)
    ((-16 : F) * j - (-141 : F)) ((-1140 : F) * j - (-2782 : F)) u hq hl
  have hfac : (1 : F) * polyPA j = 0 := by unfold polyPA; linear_combination hr
  have hfnz : (1 : F) ≠ 0 := one_ne_zero
  exact (mul_eq_zero.mp hfac).resolve_left hfnz

private lemma polyPB0_of_quad_u (_ : (2 : F) ≠ 0) (u j : F)
    (hq : (1) * u ^ 2 + (-1) * u + (1) = 0)
    (hj : j * (4 * (u - 1) ^ 2) = (u + 3) ^ 3) : polyPB0 j = 0 := by
  have hnum : (1 : F) * (u + 3) ^ 3 = (36 : F) * u + (17 : F) := by
    linear_combination (10 + u) * hq
  have hden : (1 : F) * (4 * (u - 1) ^ 2) = (-4 : F) * u + (0 : F) := by
    linear_combination (4) * hq
  have hl : ((-4 : F) * j - (36 : F)) * u + ((0 : F) * j - (17 : F)) = 0 := by
    linear_combination (1 : F) * hj - j * hden + hnum
  have hr := res_quad_lin (1) (-1) (1)
    ((-4 : F) * j - (36 : F)) ((0 : F) * j - (17 : F)) u hq hl
  have hfac : (1 : F) * polyPB0 j = 0 := by unfold polyPB0; linear_combination hr
  have hfnz : (1 : F) ≠ 0 := one_ne_zero
  exact (mul_eq_zero.mp hfac).resolve_left hfnz

private lemma polyPB9_of_quad_u (_ : (2 : F) ≠ 0) (u j : F)
    (hq : (1) * u ^ 2 + (-16) * u + (16) = 0)
    (hj : j * (4 * (u - 1) ^ 2) = (u + 3) ^ 3) : polyPB9 j = 0 := by
  have hnum : (1 : F) * (u + 3) ^ 3 = (411 : F) * u + (-373 : F) := by
    linear_combination (25 + u) * hq
  have hden : (1 : F) * (4 * (u - 1) ^ 2) = (56 : F) * u + (-60 : F) := by
    linear_combination (4) * hq
  have hl : ((56 : F) * j - (411 : F)) * u + ((-60 : F) * j - (-373 : F)) = 0 := by
    linear_combination (1 : F) * hj - j * hden + hnum
  have hr := res_quad_lin (1) (-16) (16)
    ((56 : F) * j - (411 : F)) ((-60 : F) * j - (-373 : F)) u hq hl
  have hfac : (1 : F) * polyPB9 j = 0 := by unfold polyPB9; linear_combination hr
  have hfnz : (1 : F) ≠ 0 := one_ne_zero
  exact (mul_eq_zero.mp hfac).resolve_left hfnz

private lemma polyPB1_of_quad_u (h2 : (2 : F) ≠ 0) (u j : F)
    (hq : (64) * u ^ 2 + (-1424) * u + (5329) = 0)
    (hj : j * (4 * (u - 1) ^ 2) = (u + 3) ^ 3) : polyPB1 j = 0 := by
  have hnum : (256 : F) * (u + 3) ^ 3 = (163596 : F) * u + (-659213 : F) := by
    linear_combination (125 + 4 * u) * hq
  have hden : (256 : F) * (4 * (u - 1) ^ 2) = (20736 : F) * u + (-84240 : F) := by
    linear_combination (16) * hq
  have hl : ((20736 : F) * j - (163596 : F)) * u + ((-84240 : F) * j - (-659213 : F)) = 0 := by
    linear_combination (256 : F) * hj - j * hden + hnum
  have hr := res_quad_lin (64) (-1424) (5329)
    ((20736 : F) * j - (163596 : F)) ((-84240 : F) * j - (-659213 : F)) u hq hl
  have hfac : (16 : F) * polyPB1 j = 0 := by unfold polyPB1; linear_combination hr
  have hfnz : (16 : F) ≠ 0 := by rw [show (16 : F) = 2 ^ 4 by norm_num]; exact pow_ne_zero 4 h2
  exact (mul_eq_zero.mp hfac).resolve_left hfnz

/-- **Partner-`j` polynomial for `Fam321_A(i, t)`** whenever `j_1 = 27/4` or `j_2 = 27/4`. -/
theorem fam321A_partner_j_poly {i t r3 r4 r5 r6 : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    (ht : t * (t ^ 4 - 1) ≠ 0) (hs1 : r3 + r4 = 0) (hp1 : r3 * r4 = t)
    (hs2 : r5 + r6 = 0) (hp2 : r5 * r6 = i * t) :
    let d1 := jDenSP (-i * t + i * t) (-i * t * (i * t)) (r3 + r4) (r3 * r4)
    let d2 := jDenSP (-i * t + i * t) (-i * t * (i * t)) (r5 + r6) (r5 * r6)
    let j1 := jNumSP (-i * t + i * t) (-i * t * (i * t)) (r3 + r4) (r3 * r4) / d1
    let j2 := jNumSP (-i * t + i * t) (-i * t * (i * t)) (r5 + r6) (r5 * r6) / d2
    d1 ≠ 0 ∧ d2 ≠ 0 ∧ (4 * j1 = 27 → polyPA j2 = 0) ∧ (4 * j2 = 27 → polyPA j1 = 0) := by
  intro d1 d2 j1 j2
  obtain ⟨ht0, htm1, htp1, htmi, htpi, _, _⟩ := t4_ne hi ht
  obtain ⟨hi3, hi4, _, _, _⟩ := ci_pows hi
  obtain ⟨hi0, _, _⟩ := one_pm_i_ne hi h2
  have h4 : (4 : F) ≠ 0 := by have := pow_ne_zero 2 h2; norm_num at this; exact this
  have hD : 4 * t ≠ 0 := mul_ne_zero h4 ht0
  have hND1 : (t + 1) ^ 2 ≠ 4 * t := fun h => htm1 (eq_zero_of_pow_eq_zero (by
    linear_combination h : (t - 1) ^ 2 = 0))
  have hND2 : -i * (t + i) ^ 2 ≠ 4 * t := fun h => htmi (eq_zero_of_pow_eq_zero
    (by have h' := congrArg (i * ·) h; ring_nf at h'; simp only [hi, hi3, hi4] at h'
        linear_combination h' + hi : (t - i) ^ 2 = 0))
  have hr12 : -i * t ≠ i * t := fun h => mul_ne_zero (mul_ne_zero h2 hi0) ht0 (by
    linear_combination -h)
  have h1 := j_of_u (-i * t) (i * t) (r3 + r4) (r3 * r4) ((t + 1) ^ 2) (4 * t) hD
    (by rw [hs1, hp1]; ring_nf; simp only [hi, hi4]; ring)
  have hi5 : i ^ 5 = i := by rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, hi4]; ring
  have hi6 : i ^ 6 = -1 := by rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, hi4, hi]; ring
  have h2' := j_of_u (-i * t) (i * t) (r5 + r6) (r5 * r6) (-i * (t + i) ^ 2) (4 * t) hD
    (by rw [hs2, hp2]; ring_nf; simp only [hi, hi3, hi4, hi5, hi6]; ring)
  have hd1 : d1 ≠ 0 := h1.2.mpr ⟨h4, hr12,
    by rw [hs1, hp1, zero_pow (by decide : 2 ≠ 0), zero_sub, ← neg_mul]
       exact mul_ne_zero (neg_ne_zero.mpr h4) ht0, hND1⟩
  have hd2 : d2 ≠ 0 := h2'.2.mpr ⟨h4, hr12,
    by rw [hs2, hp2, zero_pow (by decide : 2 ≠ 0), zero_sub, ← mul_assoc, ← neg_mul]
       exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero h4 hi0)) ht0, hND2⟩
  have hden1 : 4 * (4 * t) * ((t + 1) ^ 2 - 4 * t) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h4 hD) (pow_ne_zero 2 (sub_ne_zero.mpr hND1))
  have hden2 : 4 * (4 * t) * (-i * (t + i) ^ 2 - 4 * t) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h4 hD) (pow_ne_zero 2 (sub_ne_zero.mpr hND2))
  have hj1_eq : j1 = ((t + 1) ^ 2 + 3 * (4 * t)) ^ 3 / (4 * (4 * t) * ((t + 1) ^ 2 - 4 * t) ^ 2) :=
    (div_eq_div_iff hd1 hden1).mpr h1.1
  have hj2_eq : j2 = (-i * (t + i) ^ 2 + 3 * (4 * t)) ^ 3 /
      (4 * (4 * t) * (-i * (t + i) ^ 2 - 4 * t) ^ 2) := (div_eq_div_iff hd2 hden2).mpr h2'.1
  refine ⟨hd1, hd2, fun h => ?_, fun h => ?_⟩
  · have hrt := j_27_4_of_eq h2 hden1 hj1_eq h
    rcases hrt with h0 | h9
    · exact absurd (eq_zero_of_pow_eq_zero h0) htp1
    · have hq : t ^ 2 - 34 * t + 1 = 0 := by linear_combination h9
      let u := (-i * (t + i) ^ 2) / (4 * t)
      have hu : 4 * u ^ 2 - 4 * u + 289 = 0 := by
        dsimp only [u]; field_simp [ht0, h4]
        have hstep : -((t + i) ^ 2) ^ 2 + 4 * i * t * (t + i) ^ 2 + 1156 * t ^ 2 =
            -(t ^ 2 + 34 * t + 1) * (t ^ 2 - 34 * t +
              1) := by ring_nf; simp only [hi, hi4]; ring
        have h1' : i ^ 2 * (t + i) ^ 4 + 4 * i * t * (t + i) ^ 2 + 1156 * t ^ 2 =
            -((t + i) ^ 2) ^ 2 + 4 * i * t * (t + i) ^ 2 + 1156 * t ^ 2 := by rw [hi]; ring
        have h0 : (-i * (t + i) ^ 2) ^ 2 = i ^ 2 * (t + i) ^ 4 := by ring
        linear_combination h0 + h1' + hstep - (t ^ 2 + 34 * t + 1) * hq
      exact polyPA_of_quad_u h2 u j2 (by linear_combination hu) (j_of_u_div h4 hD hND2 hj2_eq)
  · have hrt := j_27_4_of_eq h2 hden2 hj2_eq h
    rcases hrt with h0 | h9
    · exact absurd (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr
      hi0))) htpi
    · have hq : t ^ 2 - 34 * i * t - 1 = 0 := by
        have h9' := congrArg (i * ·) h9; ring_nf at h9'; simp only [hi, hi3, hi4] at h9'
        linear_combination h9'
      let u := (t + 1) ^ 2 / (4 * t)
      have hu : 4 * u ^ 2 - 4 * u + 289 = 0 := by
        dsimp only [u]; field_simp [ht0, h4]
        have hstep : (t + 1) ^ 4 - 4 * t * (t + 1) ^ 2 + 1156 * t ^ 2 =
            (t ^ 2 +
              34 * i * t - 1) * (t ^ 2 - 34 * i * t -
              1) := by ring_nf; simp only [hi]; ring
        linear_combination hstep + (t ^ 2 + 34 * i * t - 1) * hq
      exact polyPA_of_quad_u h2 u j1 (by linear_combination hu) (j_of_u_div h4 hD hND1 hj1_eq)

/-- **Partner-`j` polynomial for `Fam321_B(i, v)`** whenever `j_1 = 27/4` or `j_2 = 27/4`. -/
theorem fam321B_partner_j_poly {i v r3 r4 r5 r6 : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    (hv : v * (v ^ 8 - 1) ≠ 0) (hs1 : r3 + r4 = 0) (hp1 : r3 * r4 = -i * v ^ 2)
    (hs2 : r5 + r6 = i - v ^ 2) (hp2 : r5 * r6 = -i * v ^ 2) :
    let d1 := jDenSP (-i * v ^ 2 + 1) (-i * v ^ 2 * 1) (r3 + r4) (r3 * r4)
    let d2 := jDenSP (-i * v ^ 2 + 1) (-i * v ^ 2 * 1) (r5 + r6) (r5 * r6)
    let j1 := jNumSP (-i * v ^ 2 + 1) (-i * v ^ 2 * 1) (r3 + r4) (r3 * r4) / d1
    let j2 := jNumSP (-i * v ^ 2 + 1) (-i * v ^ 2 * 1) (r5 + r6) (r5 * r6) / d2
    d1 ≠ 0 ∧ d2 ≠ 0 ∧
    (4 * j1 = 27 → polyPB0 j2 = 0 ∨ polyPB9 j2 = 0 ∨ polyPB1 j2 = 0) ∧
    (4 * j2 = 27 → polyPB0 j1 = 0 ∨ polyPB9 j1 = 0 ∨ polyPB1 j1 = 0) := by
  intro d1 d2 j1 j2
  obtain ⟨_, hv2, hv2m, hv2p, hv2mi, hv2pi, hv4p, _, _, _, _⟩ := v8_ne hi hv
  obtain ⟨hi3, hi4, _, _, _⟩ := ci_pows hi
  obtain ⟨hi0, h1pi, h1mi⟩ := one_pm_i_ne hi h2
  have h4 : (4 : F) ≠ 0 := by have := pow_ne_zero 2 h2; norm_num at this; exact this
  have hD1 : (v ^ 2 - i) ^ 2 ≠ 0 := pow_ne_zero 2 hv2mi
  have hD2 : (v ^ 4 + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hv4p
  have hND1 : -4 * i * v ^ 2 ≠ (v ^ 2 - i) ^ 2 := fun h => hv2pi (eq_zero_of_pow_eq_zero
    (by linear_combination -h : (v ^ 2 + i) ^ 2 = 0))
  have hND2 : (v ^ 4 + 4 * v ^ 2 + 1) ^ 2 ≠ (v ^ 4 + 1) ^ 2 := fun h =>
    mul_ne_zero (mul_ne_zero (mul_ne_zero h4 h2) hv2) (pow_ne_zero 2 hv2p)
      (by linear_combination h)
  have hr12 : -i * v ^ 2 ≠ 1 := fun h => hv2mi (by
    have h' := congrArg (i * ·) h; ring_nf at h'; rw [hi] at h'; linear_combination h')
  have h1 := j_of_u (-i * v ^ 2) 1 (r3 + r4) (r3 * r4) (-4 * i * v ^ 2) ((v ^ 2 - i) ^ 2) hD1
    (by rw [hs1, hp1]; ring_nf; simp only [hi, hi3, hi4]; ring)
  have h2' := j_of_u (-i * v ^ 2) 1 (r5 + r6) (r5 * r6)
    ((v ^ 4 + 4 * v ^ 2 + 1) ^ 2) ((v ^ 4 + 1) ^ 2) hD2
    (by rw [hs2, hp2]
        ring_nf; simp only [hi, hi3, hi4]; ring)
  have hd1 : d1 ≠ 0 := h1.2.mpr ⟨h4, hr12, by
    rw [hs1, hp1, zero_pow (by decide : 2 ≠ 0), zero_sub]
    rw [show -(4 * (-i * v ^ 2)) = 4 * i * v ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero h4 hi0) hv2, hND1⟩
  have hd2 : d2 ≠ 0 := h2'.2.mpr ⟨h4, hr12, by
    rw [hs2, hp2, show (i - v ^ 2) ^ 2 - 4 * (-i * v ^ 2) = (v ^ 2 + i) ^ 2 by ring]
    exact pow_ne_zero 2 hv2pi, hND2⟩
  have hden1 : 4 * (v ^ 2 - i) ^ 2 * (-4 * i * v ^ 2 - (v ^ 2 - i) ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h4 hD1) (pow_ne_zero 2 (sub_ne_zero.mpr hND1))
  have hden2 : 4 * (v ^ 4 + 1) ^ 2 * ((v ^ 4 + 4 * v ^ 2 + 1) ^ 2 - (v ^ 4 + 1) ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h4 hD2) (pow_ne_zero 2 (sub_ne_zero.mpr hND2))
  have hj1_eq : j1 = (-4 * i * v ^ 2 + 3 * (v ^ 2 - i) ^ 2) ^ 3 /
      (4 * (v ^ 2 - i) ^ 2 * (-4 * i * v ^ 2 - (v ^ 2 - i) ^ 2) ^ 2) :=
    (div_eq_div_iff hd1 hden1).mpr h1.1
  have hj2_eq : j2 = ((v ^ 4 + 4 * v ^ 2 + 1) ^ 2 + 3 * (v ^ 4 + 1) ^ 2) ^ 3 /
      (4 * (v ^ 4 + 1) ^ 2 * ((v ^ 4 + 4 * v ^ 2 + 1) ^ 2 - (v ^ 4 + 1) ^ 2) ^ 2) :=
    (div_eq_div_iff hd2 hden2).mpr h2'.1
  refine ⟨hd1, hd2, fun h => Or.inr (Or.inr ?_), fun h => ?_⟩
  · have hrt := j_27_4_of_eq h2 hden1 hj1_eq h
    rcases hrt with h0 | h9
    · exact absurd h0 (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h4) hi0) hv2)
    · have hq : 9 * v ^ 4 - 14 * i * v ^ 2 - 9 = 0 := by
        linear_combination -h9 - 9 * hi
      let u := (v ^ 4 + 4 * v ^ 2 + 1) ^ 2 / (v ^ 4 + 1) ^ 2
      have hsq : 8 * ((v ^ 4 + 4 * v ^ 2 + 1) / (v ^ 4 + 1) - 1) ^ 2 = 81 := by
        field_simp [hv4p]
        linear_combination (-9 * v ^ 4 - 14 * i * v ^ 2 + 9) * hq - 196 * v ^ 4 * hi
      have hu : 64 * u ^ 2 - 1424 * u + 5329 = 0 := by
        have hs' := hsq
        set s := (v ^ 4 + 4 * v ^ 2 + 1) / (v ^ 4 + 1)
        have hlin : 8 * s ^ 2 - 73 = 16 * s := by linear_combination hs'
        have hus : u = s ^ 2 := by dsimp only [u, s]; rw [div_pow]
        rw [hus]; linear_combination (8 * s ^ 2 - 73 + 16 * s) * hlin
      exact polyPB1_of_quad_u h2 u j2 (by linear_combination hu) (j_of_u_div h4 hD2 hND2 hj2_eq)
  · have hrt := j_27_4_of_eq h2 hden2 hj2_eq h
    rcases hrt with h0 | h9
    · left
      have hq : v ^ 4 + 4 * v ^ 2 + 1 = 0 := eq_zero_of_pow_eq_zero h0
      let u := (-4 * i * v ^ 2) / (v ^ 2 - i) ^ 2
      have hu : u ^ 2 - u + 1 = 0 := by
        dsimp only [u]; field_simp [hv2mi]
        have hstep : (-4 * i * v ^ 2) ^ 2 - (-4 * i * v ^ 2) * (v ^ 2 - i) ^ 2 + (v ^ 2 - i) ^ 4 =
            ((1) + (-4) * v ^ 2 + (1) * v ^ 4) * (v ^ 4 +
              4 * v ^ 2 + 1) := by ring_nf; simp only [hi, hi4]; ring
        linear_combination hstep + ((1) + (-4) * v ^ 2 + (1) * v ^ 4) * hq
      exact polyPB0_of_quad_u h2 u j1 (by linear_combination hu) (j_of_u_div h4 hD1 hND1 hj1_eq)
    · right; left
      have hfac : -8 * (v ^ 2 - 1) ^ 2 * (v ^ 4 + v ^ 2 + 1) = 0 := by linear_combination h9
      have hq : v ^ 4 + v ^ 2 + 1 = 0 :=
        (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero
          (by rw [show (-8 : F) = -(2 ^ 3) by norm_num]; exact neg_ne_zero.mpr (pow_ne_zero 3 h2))
          (pow_ne_zero 2 hv2m))
      let u := (-4 * i * v ^ 2) / (v ^ 2 - i) ^ 2
      have hu : u ^ 2 - 16 * u + 16 = 0 := by
        dsimp only [u]; field_simp [hv2mi]
        have hstep : (-4 * i * v ^ 2) ^ 2 - 16 * (-4 * i * v ^ 2) * (v ^ 2 - i) ^ 2 +
            16 * (v ^ 2 - i) ^ 4 =
            ((16) + (-16) * v ^ 2 + (16) * v ^ 4) * (v ^ 4 +
              v ^ 2 + 1) := by ring_nf; simp only [hi, hi4]; ring
        linear_combination hstep + ((16) + (-16) * v ^ 2 + (16) * v ^ 4) * hq
      exact polyPB9_of_quad_u h2 u j1 (by linear_combination hu) (j_of_u_div h4 hD1 hND1 hj1_eq)

/-- **Partner-`j` predicate for `Fam321_C(i, v)`** whenever `j_1 = 27/4` or `j_2 = 27/4`. -/
theorem fam321C_partner_j_pred {i v r3 r4 r5 r6 : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    (hv : v * (v ^ 8 - 1) ≠ 0) (hs1 : r3 + r4 = 0) (hp1 : r3 * r4 = -i * v ^ 2)
    (hs2 : r5 + r6 = i * v ^ 2 - v ^ 2) (hp2 : r5 * r6 = -i * v ^ 4) :
    let d1 := jDenSP (-1 + i) (-1 * i) (r3 + r4) (r3 * r4)
    let d2 := jDenSP (-1 + i) (-1 * i) (r5 + r6) (r5 * r6)
    let j1 := jNumSP (-1 + i) (-1 * i) (r3 + r4) (r3 * r4) / d1
    let j2 := jNumSP (-1 + i) (-1 * i) (r5 + r6) (r5 * r6) / d2
    d1 ≠ 0 ∧ d2 ≠ 0 ∧ (4 * j1 = 27 → predPC j2) ∧ (4 * j2 = 27 → predPC j1) := by
  intro d1 d2 j1 j2
  obtain ⟨hv0, hv2, hv2m, hv2p, hv2mi, hv2pi, _, _, _, _, _⟩ := v8_ne hi hv
  obtain ⟨hi3, hi4, _, _, _⟩ := ci_pows hi
  obtain ⟨hi0, h1pi, _⟩ := one_pm_i_ne hi h2
  have h4 : (4 : F) ≠ 0 := by have := pow_ne_zero 2 h2; norm_num at this; exact this
  have hD1 : 2 * v ^ 2 ≠ 0 := mul_ne_zero h2 hv2
  have hD2 : v ^ 4 ≠ 0 := pow_ne_zero 4 hv0
  have hND1 : (v ^ 2 + 1) ^ 2 ≠ 2 * v ^ 2 := fun h => by
    have : v ^ 4 + 1 = 0 := by linear_combination h
    exact (by exact absurd this (v8_ne hi hv).2.2.2.2.2.2.1)
  have hND2 : (v ^ 4 - v ^ 2 + 1) ^ 2 ≠ v ^ 4 := fun h =>
    mul_ne_zero (pow_ne_zero 2 hv2m) (v8_ne hi hv).2.2.2.2.2.2.1 (by linear_combination h)
  have hr12 : (-1 : F) ≠ i := fun h => h1pi (by linear_combination -h)
  have h1 := j_of_u (-1) i (r3 + r4) (r3 * r4) ((v ^ 2 + 1) ^ 2) (2 * v ^ 2) hD1
    (by rw [hs1, hp1]; ring_nf; simp only [hi, hi3]; ring)
  have h2' := j_of_u (-1) i (r5 + r6) (r5 * r6) ((v ^ 4 - v ^ 2 + 1) ^ 2) (v ^ 4) hD2
    (by rw [hs2, hp2]
        ring_nf; simp only [hi, hi3, hi4]; ring)
  have hd1 : d1 ≠ 0 := h1.2.mpr ⟨h4, hr12, by
    rw [hs1, hp1, zero_pow (by decide : 2 ≠ 0), zero_sub]
    rw [show -(4 * (-i * v ^ 2)) = 4 * i * v ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero h4 hi0) hv2, hND1⟩
  have hd2 : d2 ≠ 0 := h2'.2.mpr ⟨h4, hr12, by
    rw [hs2, hp2, show (i * v ^ 2 - v ^ 2) ^ 2 - 4 * (-i * v ^ 4) = (v ^ 2 +
      i * v ^ 2) ^ 2 by ring,
        show v ^ 2 + i * v ^ 2 = v ^ 2 * (1 + i) by ring]
    exact pow_ne_zero 2 (mul_ne_zero hv2 h1pi), hND2⟩
  have hden1 : 4 * (2 * v ^ 2) * ((v ^ 2 + 1) ^ 2 - 2 * v ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h4 hD1) (pow_ne_zero 2 (sub_ne_zero.mpr hND1))
  have hden2 : 4 * v ^ 4 * ((v ^ 4 - v ^ 2 + 1) ^ 2 - v ^ 4) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h4 hD2) (pow_ne_zero 2 (sub_ne_zero.mpr hND2))
  have hj1_eq : j1 = ((v ^ 2 + 1) ^ 2 + 3 * (2 * v ^ 2)) ^ 3 /
      (4 * (2 * v ^ 2) * ((v ^ 2 + 1) ^ 2 - 2 * v ^ 2) ^ 2) := (div_eq_div_iff hd1 hden1).mpr h1.1
  have hj2_eq : j2 = ((v ^ 4 - v ^ 2 + 1) ^ 2 + 3 * v ^ 4) ^ 3 /
      (4 * v ^ 4 * ((v ^ 4 - v ^ 2 + 1) ^ 2 - v ^ 4) ^ 2) := (div_eq_div_iff hd2 hden2).mpr h2'.1
  refine ⟨hd1, hd2, fun h => Or.inr (Or.inr ?_), fun h => ?_⟩
  · have hrt := j_27_4_of_eq h2 hden1 hj1_eq h
    rcases hrt with h0 | h9
    · exact absurd (eq_zero_of_pow_eq_zero h0) hv2p
    · have hq : v ^ 4 - v ^ 2 + 1 = 15 * v ^ 2 := by linear_combination h9
      have hden2' : (224 * v ^ 4) ^ 2 ≠ 0 := by
        rw [hq, show (15 * v ^ 2) ^ 2 - v ^ 4 = 224 * v ^ 4 by ring] at hden2
        exact right_ne_zero_of_mul hden2
      rw [hj2_eq, hq, show (15 * v ^ 2) ^ 2 + 3 * v ^ 4 = 228 * v ^ 4 by ring,
          show (15 * v ^ 2) ^ 2 - v ^ 4 = 224 * v ^ 4 by ring]
      rw [mul_div_assoc', div_eq_iff (mul_ne_zero (mul_ne_zero h4 hD2) hden2')]; ring
  · have hrt := j_27_4_of_eq h2 hden2 hj2_eq h
    rcases hrt with h0 | h9
    · left
      have hq : v ^ 4 - v ^ 2 + 1 = 0 := eq_zero_of_pow_eq_zero h0
      have hq' : (v ^ 2 + 1) ^ 2 = 3 * v ^ 2 := by linear_combination hq
      have h8 : (8 : F) ≠ 0 := by
        rw [show (8 : F) = 2 ^ 3 by norm_num]; exact pow_ne_zero 3 h2
      rw [hj1_eq, hq', show (3 * v ^ 2 + 3 * (2 * v ^ 2)) ^ 3 = 729 * v ^ 6 by ring,
        show 4 * (2 * v ^ 2) * (3 * v ^ 2 - 2 * v ^ 2) ^ 2 = 8 * v ^ 6 by ring,
        mul_div_assoc', div_eq_iff (mul_ne_zero h8 (pow_ne_zero 6 hv0))]; ring
    · right; left
      have hfac : (v ^ 4 - 4 * v ^ 2 + 1) * (v ^ 2 + 1) ^ 2 = 0 := by linear_combination h9
      have hq' : (v ^ 2 + 1) ^ 2 = 6 * v ^ 2 := by
        linear_combination (mul_eq_zero.mp hfac).resolve_right (pow_ne_zero 2 hv2p)
      have h128 : (128 : F) ≠ 0 := by
        rw [show (128 : F) = 2 ^ 7 by norm_num]; exact pow_ne_zero 7 h2
      rw [hj1_eq, hq', show (6 * v ^ 2 + 3 * (2 * v ^ 2)) ^ 3 = 1728 * v ^ 6 by ring,
        show 4 * (2 * v ^ 2) * (6 * v ^ 2 - 2 * v ^ 2) ^ 2 = 128 * v ^ 6 by ring,
        mul_div_assoc', div_eq_iff (mul_ne_zero h128 (pow_ne_zero 6 hv0))]; ring

/-- **`Fam321_A` and `Fam321_B` are NOT `PGL_2(F) × V_4`-equivalent** whenever one of
`Fam321_A`'s cross-ratio `j`-invariants equals `27 / 4` (outside 3 explicit nonzero resultants). -/
theorem fam321_A_not_pgl2_equiv_B [DecidableEq F] {i t v a b c d r3 r4 r5 r6 r3' r4' r5' r6' : F}
    (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    (ht : t * (t ^ 4 - 1) ≠ 0) (hv : v * (v ^ 8 - 1) ≠ 0)
    (hR0 : (4075719478327005 : F) ≠ 0) (hR9 : (491460437756890378095 : F) ≠ 0) (hR1 :
      (346894572316988087242213045998845 : F) ≠ 0)
    (hs1 : r3 + r4 = 0) (hp1 : r3 * r4 = t) (hs2 : r5 + r6 = 0) (hp2 : r5 * r6 = i * t)
    (hs1' : r3' + r4' = 0) (hp1' : r3' * r4' = -i * v ^ 2)
    (hs2' : r5' + r6' = i - v ^ 2) (hp2' : r5' * r6' = -i * v ^ 2)
    (hr34' : r3' ≠ r4') (hr56' : r5' ≠ r6')
    (h27 : 4 * (jNumSP (-i * t + i * t) (-i * t * (i * t)) (r3 + r4) (r3 * r4) /
            jDenSP (-i * t + i * t) (-i * t * (i * t)) (r3 + r4) (r3 * r4)) = 27 ∨
           4 * (jNumSP (-i * t + i * t) (-i * t * (i * t)) (r5 + r6) (r5 * r6) /
            jDenSP (-i * t + i * t) (-i * t * (i * t)) (r5 + r6) (r5 * r6)) = 27) :
    ¬ Mobius321Match a b c d (-i * t) (i * t) r3 r4 r5 r6 (-i * v ^ 2) 1 r3' r4' r5' r6' := by
  intro hm
  obtain ⟨hd1, hd2, hpA1, hpA2⟩ := fam321A_partner_j_poly hi h2 ht hs1 hp1 hs2 hp2
  obtain ⟨hd1', hd2', hpB1, hpB2⟩ := fam321B_partner_j_poly hi h2 hv hs1' hp1' hs2' hp2'
  obtain ⟨hi0, _, _⟩ := one_pm_i_ne hi h2
  have hr12' : -i * v ^ 2 ≠ 1 := fun h => (v8_ne hi hv).2.2.2.2.1 (by
    have h' := congrArg (i * ·) h; ring_nf at h'; rw [hi] at h'; linear_combination h')
  have hdisj : ∀ y : F, polyPA y = 0 → (polyPB0 y = 0 ∨ polyPB9 y = 0 ∨ polyPB1 y = 0) → False := by
    rintro y hA (hB | hB | hB)
    · exact hR0 (by
        unfold polyPA at hA; unfold polyPB0 at hB
        linear_combination ((8990785 : F) + (513792 : F) * y) * hA +
          ((1698505864700 : F) + (-171649686528 : F) * y) * hB)
    · exact hR9 (by
        unfold polyPA at hA; unfold polyPB9 at hB
        linear_combination ((3822653481147 : F) + (-1167549968 : F) * y) * hA +
          ((887254195236612 : F) + (390059763509312 : F) * y) * hB)
    · exact hR1 (by
        unfold polyPA at hA; unfold polyPB1 at hB
        linear_combination ((8158644057110066081613936 : F) +
          (-748889543792640362628096 : F) * y) * hA +
          ((32864621394552698189 : F) + (248159709415523198016 : F) * y) * hB)
  exact pair_ne_of_disj (P := fun y => polyPA y = 0) ⟨hpA1, hpA2⟩ ⟨hpB1, hpB2⟩ h27 hdisj
    (j_pair_of_match hm hr12' hr34' hr56' hd1 hd2 hd1' hd2')

/-- **`Fam321_A` and `Fam321_C` are NOT `PGL_2(F) × V_4`-equivalent** whenever one of
`Fam321_A`'s cross-ratio `j`-invariants equals `27 / 4` (outside 3 explicit nonzero integers). -/
theorem fam321_A_not_pgl2_equiv_C [DecidableEq F] {i t v a b c d r3 r4 r5 r6 r3' r4' r5' r6' : F}
    (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    (ht : t * (t ^ 4 - 1) ≠ 0) (hv : v * (v ^ 8 - 1) ≠ 0)
    (hE0 : (2682822985984 : F) ≠ 0) (hE1 : (2565018724 : F) ≠ 0) (hE2 : (167733506596595776 : F)
      ≠ 0)
    (hs1 : r3 + r4 = 0) (hp1 : r3 * r4 = t) (hs2 : r5 + r6 = 0) (hp2 : r5 * r6 = i * t)
    (hs1' : r3' + r4' = 0) (hp1' : r3' * r4' = -i * v ^ 2)
    (hs2' : r5' + r6' = i * v ^ 2 - v ^ 2) (hp2' : r5' * r6' = -i * v ^ 4)
    (hr34' : r3' ≠ r4') (hr56' : r5' ≠ r6')
    (h27 : 4 * (jNumSP (-i * t + i * t) (-i * t * (i * t)) (r3 + r4) (r3 * r4) /
            jDenSP (-i * t + i * t) (-i * t * (i * t)) (r3 + r4) (r3 * r4)) = 27 ∨
           4 * (jNumSP (-i * t + i * t) (-i * t * (i * t)) (r5 + r6) (r5 * r6) /
            jDenSP (-i * t + i * t) (-i * t * (i * t)) (r5 + r6) (r5 * r6)) = 27) :
    ¬ Mobius321Match a b c d (-i * t) (i * t) r3 r4 r5 r6 (-1) i r3' r4' r5' r6' := by
  intro hm
  obtain ⟨hd1, hd2, hpA1, hpA2⟩ := fam321A_partner_j_poly hi h2 ht hs1 hp1 hs2 hp2
  obtain ⟨hd1', hd2', hpC1, hpC2⟩ := fam321C_partner_j_pred hi h2 hv hs1' hp1' hs2' hp2'
  have hr12' : (-1 : F) ≠ i := fun h => (one_pm_i_ne hi h2).2.1 (by linear_combination -h)
  have hdisj : ∀ y : F, polyPA y = 0 → predPC y → False := by
    rintro y hA (hC | hC | hC)
    · exact hE0 (by unfold polyPA at hA; linear_combination (64 : F) * hA - ((42762752 : F) * y +
      3676781248) * hC)
    · exact hE1 (by unfold polyPA at hA; linear_combination (4 : F) * hA - ((10690688 : F) * y +
      89330656) * hC)
    · exact hE2 (by unfold polyPA at hA; linear_combination (9834496 : F) * hA -
      ((16762998784 : F) * y + 903690276416) * hC)
  exact pair_ne_of_disj (P := fun y => polyPA y = 0) ⟨hpA1, hpA2⟩ ⟨hpC1, hpC2⟩ h27 hdisj
    (j_pair_of_match hm hr12' hr34' hr56' hd1 hd2 hd1' hd2')

/-- **`Fam321_B` and `Fam321_C` are NOT `PGL_2(F) × V_4`-equivalent** whenever one of
`Fam321_B`'s cross-ratio `j`-invariants equals `27 / 4` (outside 9 explicit nonzero integers). -/
theorem fam321_B_not_pgl2_equiv_C [DecidableEq F] {i v v' a b c d r3 r4 r5 r6 r3' r4' r5' r6' : F}
    (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    (hv : v * (v ^ 8 - 1) ≠ 0) (hv' : v' * (v' ^ 8 - 1) ≠ 0)
    (hB00 : (10719856 : F) ≠ 0) (hB01 : (39676 : F) ≠ 0) (hB02 : (777101971984 : F) ≠ 0)
    (hB90 : (-272803184 : F) ≠ 0) (hB91 : (-1267484 : F) ≠ 0) (hB92 : (-26117969294576 : F) ≠ 0)
    (hB10 : (7118861365117504 : F) ≠ 0) (hB11 : (1889691511684 : F) ≠ 0) (hB12 :
      (412109270549345453056 : F) ≠ 0)
    (hs1 : r3 + r4 = 0) (hp1 : r3 * r4 = -i * v ^ 2)
    (hs2 : r5 + r6 = i - v ^ 2) (hp2 : r5 * r6 = -i * v ^ 2)
    (hs1' : r3' + r4' = 0) (hp1' : r3' * r4' = -i * v' ^ 2)
    (hs2' : r5' + r6' = i * v' ^ 2 - v' ^ 2) (hp2' : r5' * r6' = -i * v' ^ 4)
    (hr34' : r3' ≠ r4') (hr56' : r5' ≠ r6')
    (h27 : 4 * (jNumSP (-i * v ^ 2 + 1) (-i * v ^ 2 * 1) (r3 + r4) (r3 * r4) /
            jDenSP (-i * v ^ 2 + 1) (-i * v ^ 2 * 1) (r3 + r4) (r3 * r4)) = 27 ∨
           4 * (jNumSP (-i * v ^ 2 + 1) (-i * v ^ 2 * 1) (r5 + r6) (r5 * r6) /
            jDenSP (-i * v ^ 2 + 1) (-i * v ^ 2 * 1) (r5 + r6) (r5 * r6)) = 27) :
    ¬ Mobius321Match a b c d (-i * v ^ 2) 1 r3 r4 r5 r6 (-1) i r3' r4' r5' r6' := by
  intro hm
  obtain ⟨hd1, hd2, hpB1, hpB2⟩ := fam321B_partner_j_poly hi h2 hv hs1 hp1 hs2 hp2
  obtain ⟨hd1', hd2', hpC1, hpC2⟩ := fam321C_partner_j_pred hi h2 hv' hs1' hp1' hs2' hp2'
  have hr12' : (-1 : F) ≠ i := fun h => (one_pm_i_ne hi h2).2.1 (by linear_combination -h)
  have hdisj : ∀ y : F, (polyPB0 y = 0 ∨ polyPB9 y = 0 ∨ polyPB1 y = 0) → predPC y → False := by
    rintro y (hB | hB | hB) (hC | hC | hC)
    · exact hB00 (by unfold polyPB0 at hB; linear_combination (64 : F) * hB - ((128 : F) * y +
      14512) * hC)
    · exact hB01 (by unfold polyPB0 at hB; linear_combination (4 : F) * hB - ((32 : F) * y +
      1144) * hC)
    · exact hB02 (by unfold polyPB0 at hB; linear_combination (9834496 : F) * hB -
      ((50176 : F) * y + 4079504) * hC)
    · exact hB90 (by unfold polyPB9 at hB; linear_combination (64 : F) * hB - ((128 : F) * y -
      408368) * hC)
    · exact hB91 (by unfold polyPB9 at hB; linear_combination (4 : F) * hB - ((32 : F) * y -
      104576) * hC)
    · exact hB92 (by unfold polyPB9 at hB; linear_combination (9834496 : F) * hB -
      ((50176 : F) * y - 161689456) * hC)
    · exact hB10 (by unfold polyPB1 at hB; linear_combination (64 : F) * hB -
      ((129048256512 : F) * y + 9672705704448) * hC)
    · exact hB11 (by unfold polyPB1 at hB; linear_combination (4 : F) * hB -
      ((32262064128 : F) * y - 86166301824) * hC)
    · exact hB12 (by unfold polyPB1 at hB; linear_combination (9834496 : F) * hB -
      ((50586916552704 : F) * y + 2169322086306816) * hC)
  exact pair_ne_of_disj ⟨hpB1, hpB2⟩ ⟨hpC1, hpC2⟩ h27 hdisj
    (j_pair_of_match hm hr12' hr34' hr56' hd1 hd2 hd1' hd2')

end Fam321Separation

end ProximityGap.Fam321CubicQuartets
