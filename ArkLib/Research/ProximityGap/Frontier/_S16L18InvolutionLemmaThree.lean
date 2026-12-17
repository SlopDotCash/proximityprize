/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors (swarm 2026-12-16, lane 18)
-/
import ArkLib.Data.CodingTheory.ProximityGap.LamLeungTwoPow
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Lane 18 — the involution lemma IL₃ for `2`-power roots of unity, kernel-checked

## Statement

`card_chords_le_three_charZero`: let `F` be a field of characteristic `0`, `k : ℕ`, and
`p, q : F` with `(p, q) ≠ (0, 0)` and `p q ≠ 1`.  Then at most **three** two-element sets
`{a, b}` of `2^k`-th roots of unity in `F` satisfy `a + b = p + q·ab`.

Equivalently: a Möbius involution `A xy + B (x + y) + C = 0` that is neither `x ↦ c/x`
(`B = 0`), nor `x ↦ -x` (`A = C = 0`), nor degenerate (`B² = AC`) has at most three 2-cycles
inside `μ_{2^k}`.  Over `ℂ` (where two 2-cycles on the unit circle force `q = p̄`) this says: a
point other than the centre and off the circle lies on at most three chords of the regular
`2^k`-gon.  This is the statement called **IL₃** in
`docs/research/proximity-gap/surveys/2026-11-29-list-inverse-theorem.md` (Computation 3.5), where
it was computed for `n ≤ 256` and conjectured for all `n = 2^ν`.

## Prior art

For points **inside** the circle this is the case `n = 2^ν` of the theorem of B. Poonen and
M. Rubinstein, *The number of intersection points made by the diagonals of a regular polygon*,
SIAM J. Discrete Math. 11 (1998) 135–156, arXiv:math/9508209: for `n` even and not divisible by
`6` at most three diagonals pass through an interior point other than the centre (the result for
`6 ∤ n` goes back to Bol 1936 and Heineken/Harborth).  The cases not covered by that theorem are
the points outside the circle, and the purely algebraic form over an arbitrary field of
characteristic `0`.  The method is also the classical one (vanishing sums of roots of unity); for
`2`-power order every such sum cancels in antipodal pairs, which makes the case analysis finite
and mechanical.

## How it is proved

* **Engine** (`bal_of_sum_eq_zero`): from `LamLeungTwoPow.vanishing_iff_antipodal_coeffs`, a list
  of `n`-th roots of unity (`n = 2^(m+1)`) with zero sum has its exponent multiset invariant under
  `+ n/2`.  This is the only place characteristic `0` is used.
* **Prover** (`prove`, sound by `prove_sound`): works in an abstract exponent group with a unit
  `u` of order `16` (`Model`; realised by `ZMod (2^(m+1))`, `u = 2^(m-3)`, `m ≥ 3`).  It keeps a
  triangular system of linear equations in eight exponents, pairs the first unmatched term of a
  balanced list with each later one, halves equations `2y = 0` into `y = 0 ∨ y = 8u`, and closes a
  branch when a goal system is implied.  All of its reasoning is uniform in `n ≥ 16`.
* **Kernel computation A** (`stageA_check`, `decide +kernel`, 4801 nodes): the twelve monomials of
  the involution determinant of three pairs can cancel only if two endpoints coincide or the six
  exponents lie in one of sixteen explicit cosets (families P, D, M, T of the lane report; for
  interior points these are the "trivial solutions" of Poonen–Rubinstein, Theorem 4(1)).
* **Kernel computation B** (`stageB_check`, `decide +kernel`, 256 coset pairs): if chords 0, 1, 2
  and chords 0, 1, 3 are each in a coset, then two endpoints coincide, or two chords have the same
  product (hence are the same chord), or two chords are diameters (hence `p = q = 0`).
* `no_four_chords_exponents`, `no_four_chords`, `card_chords_le_three` assemble these for a field
  containing a primitive `2^(m+1)`-th root of unity, `m ≥ 3`; `card_chords_le_three_charZero`
  removes that hypothesis by passing to the algebraic closure.
* The step from the classification to IL₃ is characteristic-free:
  `card_chords_le_three_of_classifies` proves IL₃ in **any** field with a primitive
  `2^(m+1)`-th root of unity in which the classification (`ClassifiesTriples`) holds.  This is a
  conditional theorem; its hypothesis is proved here only in characteristic `0`.

No `native_decide`, no `sorry`, no new axioms: see the `#print axioms` lines at the end.

## What this does and does not say about lists

In the survey note cited above, Theorem R1 bounds the list of a Reed–Solomon code on `μ_n` at
agreement **exactly `k + 1`** in terms of a constant `c` valid in the involution lemma, and
Corollary R1 lists thresholds for `c = 5` (proved there for all `n`) and for `c = 3` (there:
"proved for `n ≤ 256`, conditional on IL₃ beyond").  The present file proves IL₃ for all
`n = 2^ν` in characteristic `0`, which is the hypothesis of that `c = 3` column.  It does **not**
formalise Theorem R1 or Corollary R1 (their proofs and exact class counts remain on paper and in
the probes), so the list statement itself is not kernel-checked.  Even granting it:

* it concerns only agreement `k + 1` (the largest radius, `e = n - k - 1` errors); it says
  nothing about any smaller radius, about proximity gaps, or about the prize statement;
* it is a characteristic-`0` statement.  Over `𝔽_p`, `p ≡ 1 (mod n)`, the hypothesis
  `ClassifiesTriples` holds when `p` divides the norm of no nonzero twelve-term determinant, for
  which `p > 46^(n/4)` suffices (`46` = largest sum of squared coefficients, computed for
  `n = 16, 32, 64`; `12^(n/2)` without any computation).  That reduction step is not formalised,
  and the threshold exceeds every 256-bit prime as soon as `n ≥ 256`; for `n = 2^30` no statement
  about a 256-bit prime follows.  For small `p` IL₃ is false: exactly at `p = 17, 97` for
  `n = 16`, and at exactly twenty primes, the largest `32257`, for `n = 32`
  (`scripts/probes/_out_s16_l18_bad_primes_n16.txt`, `_n32.txt`).
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.S16L18IL3

/-! ## 1. Linear forms in eight exponents and a unit -/

/-- A linear form `a₀ e₀ + ⋯ + a₇ e₇ + c u` with integer coefficients.  As an *equation* it
means that this element of the exponent group vanishes. -/
structure LF where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  a5 : Int
  a6 : Int
  a7 : Int
  c : Int

namespace LF

/-- Coefficient of the `v`-th variable. -/
def coef (q : LF) : Nat → Int
  | 0 => q.a0
  | 1 => q.a1
  | 2 => q.a2
  | 3 => q.a3
  | 4 => q.a4
  | 5 => q.a5
  | 6 => q.a6
  | _ => q.a7

/-- `d • q - k • r`. -/
def comb (d k : Int) (q r : LF) : LF :=
  ⟨d * q.a0 - k * r.a0, d * q.a1 - k * r.a1, d * q.a2 - k * r.a2, d * q.a3 - k * r.a3,
   d * q.a4 - k * r.a4, d * q.a5 - k * r.a5, d * q.a6 - k * r.a6, d * q.a7 - k * r.a7,
   d * q.c - k * r.c⟩

/-- Coefficientwise half (used only when `dbl (half q) = q`). -/
def half (q : LF) : LF :=
  ⟨q.a0 / 2, q.a1 / 2, q.a2 / 2, q.a3 / 2, q.a4 / 2, q.a5 / 2, q.a6 / 2, q.a7 / 2, q.c / 2⟩

/-- Coefficientwise double. -/
def dbl (q : LF) : LF :=
  ⟨2 * q.a0, 2 * q.a1, 2 * q.a2, 2 * q.a3, 2 * q.a4, 2 * q.a5, 2 * q.a6, 2 * q.a7, 2 * q.c⟩

/-- Add `k` to the constant. -/
def addc (q : LF) (k : Int) : LF :=
  ⟨q.a0, q.a1, q.a2, q.a3, q.a4, q.a5, q.a6, q.a7, q.c + k⟩

/-- Boolean equality. -/
def beq (q r : LF) : Bool :=
  q.a0 == r.a0 && q.a1 == r.a1 && q.a2 == r.a2 && q.a3 == r.a3 && q.a4 == r.a4 &&
    q.a5 == r.a5 && q.a6 == r.a6 && q.a7 == r.a7 && q.c == r.c

/-- All variable coefficients vanish. -/
def isZeroForm (q : LF) : Bool :=
  q.a0 == 0 && q.a1 == 0 && q.a2 == 0 && q.a3 == 0 && q.a4 == 0 && q.a5 == 0 && q.a6 == 0 &&
    q.a7 == 0

/-- Exchange the variables `4 ↔ 6` and `5 ↔ 7`. -/
def swap (q : LF) : LF :=
  ⟨q.a0, q.a1, q.a2, q.a3, q.a6, q.a7, q.a4, q.a5, q.c⟩

variable {A : Type*} [AddCommGroup A]

/-- Value of a form at exponents `e 0, …, e 7` and unit `u`. -/
def ev (q : LF) (e : ℕ → A) (u : A) : A :=
  q.a0 • e 0 + q.a1 • e 1 + q.a2 • e 2 + q.a3 • e 3 + q.a4 • e 4 + q.a5 • e 5 + q.a6 • e 6 +
    q.a7 • e 7 + q.c • u

theorem ev_comb (d k : Int) (q r : LF) (e : ℕ → A) (u : A) :
    (comb d k q r).ev e u = d • q.ev e u - k • r.ev e u := by
  simp only [ev, comb, sub_smul, mul_smul, smul_add]
  abel

theorem ev_dbl (q : LF) (e : ℕ → A) (u : A) : (dbl q).ev e u = (2 : ℤ) • q.ev e u := by
  simp only [ev, dbl, mul_smul, smul_add]

theorem ev_addc (q : LF) (k : Int) (e : ℕ → A) (u : A) :
    (addc q k).ev e u = q.ev e u + k • u := by
  simp only [ev, addc, add_smul]
  abel

theorem eq_of_beq {q r : LF} (h : beq q r = true) : q = r := by
  cases q; cases r
  simp only [beq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8
  rfl

theorem ev_of_isZeroForm {q : LF} (h : isZeroForm q = true) (e : ℕ → A) (u : A) :
    q.ev e u = q.c • u := by
  simp only [isZeroForm, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  simp only [ev, h0, h1, h2, h3, h4, h5, h6, h7, zero_smul, zero_add]

theorem ev_swap (q : LF) (e : ℕ → A) (u : A) :
    (swap q).ev e u
      = q.ev (fun i => if i = 4 then e 6 else if i = 5 then e 7 else if i = 6 then e 4
          else if i = 7 then e 5 else e i) u := by
  simp only [ev, swap]
  norm_num
  abel

end LF

open LF

/-! ## 2. The prover: elimination with odd pivots, halving, and pairing -/

/-- Reduce `q` by the rows of `B` (each row carries its pivot variable).  The result is an odd
multiple of `q` minus an integer combination of the rows. -/
def reduce : List (Nat × LF) → LF → LF
  | [], q => q
  | (v, row) :: B, q =>
      if q.coef v == 0 || row.coef v % 2 == 0 then reduce B q
      else reduce B (comb (row.coef v) (q.coef v) q row)

/-- Insert a new row with pivot variable `v`, eliminating `v` from the old rows. -/
def insertRow (B : List (Nat × LF)) (q : LF) (v : Nat) : List (Nat × LF) :=
  B.map (fun p => if p.2.coef v == 0 then p else (p.1, comb (q.coef v) (p.2.coef v) p.2 q))
    ++ [(v, q)]

/-- A variable with coefficient `±1` if there is one, otherwise one with an odd coefficient. -/
def pickVar (q : LF) : Option Nat :=
  match [0, 1, 2, 3, 4, 5, 6, 7].find? (fun v => q.coef v == 1 || q.coef v == -1) with
  | some v => some v
  | none => [0, 1, 2, 3, 4, 5, 6, 7].find? (fun v => q.coef v % 2 != 0)

/-- All equations of the goal `g` reduce to `0` modulo the rows of `B`. -/
def closes (B : List (Nat × LF)) (g : List LF) : Bool :=
  g.all fun q => (reduce B q).isZeroForm && (reduce B q).c % 16 == 0

/-- Some goal is closed. -/
def goalClosed (B : List (Nat × LF)) (goals : List (List LF)) : Bool :=
  goals.any (closes B)

/-- The equation `t' - t - 8u = 0` saying that the terms `t`, `t'` cancel. -/
def pairEq (t t' : LF) : LF := addc (comb 1 1 t' t) (-8)

/-- The prover.  State: a row basis `B` of derived equations, a list of pending equations, and
a list of terms whose values form a multiset invariant under `+ 8u`.  Returns `true` only if
every branch ends in a closed goal or in an inconsistent equation. -/
def prove (goals early : List (List LF)) : Nat → List (Nat × LF) → List LF → List LF → Bool
  | 0, _, _, _ => false
  | f + 1, B, q :: qs, terms =>
      if (reduce B q).isZeroForm then
        if (reduce B q).c % 16 == 0 then prove goals early f B qs terms else true
      else
        match pickVar (reduce B q) with
        | some v =>
            if goalClosed (insertRow B (reduce B q) v) early then true
            else prove goals early f (insertRow B (reduce B q) v) qs terms
        | none =>
            if beq (dbl (half (reduce B q))) (reduce B q) then
              prove goals early f B (half (reduce B q) :: qs) terms &&
                prove goals early f B (addc (half (reduce B q)) 8 :: qs) terms
            else false
  | _ + 1, B, [], [] => goalClosed B goals
  | f + 1, B, [], t :: rest =>
      (List.range rest.length).all fun j =>
        match rest[j]? with
        | some t' => prove goals early f B [pairEq t t'] (rest.eraseIdx j)
        | none => false

/-! ## 3. Soundness in an abstract exponent group -/

/-- What the prover uses about the exponent group `A` and the unit `u`: `u` has order `16`, the
only element of order two is `8u`, and odd integers act injectively.  Satisfied by
`ZMod (2^(m+1))` with `u = 2^(m-3)` for `m ≥ 3`. -/
structure Model (A : Type*) [AddCommGroup A] (u : A) : Prop where
  h16 : (16 : ℤ) • u = 0
  h8 : (8 : ℤ) • u ≠ 0
  cu : ∀ c : ℤ, c • u = 0 → (16 : ℤ) ∣ c
  two : ∀ y : A, (2 : ℤ) • y = 0 → y = 0 ∨ y = (8 : ℤ) • u
  odd : ∀ (d : ℤ) (y : A), Odd d → d • y = 0 → y = 0

section Sound

variable {A : Type*} [AddCommGroup A] {u : A} (e : ℕ → A)

theorem reduce_spec (B : List (Nat × LF)) (hB : ∀ p ∈ B, p.2.ev e u = 0) :
    ∀ q : LF, ∃ D : ℤ, Odd D ∧ (reduce B q).ev e u = D • q.ev e u := by
  induction B with
  | nil => intro q; exact ⟨1, odd_one, by simp [reduce]⟩
  | cons p B ih =>
      obtain ⟨v, row⟩ := p
      have hB' : ∀ p ∈ B, p.2.ev e u = 0 := fun p hp => hB p (List.mem_cons_of_mem _ hp)
      have hrow : row.ev e u = 0 := hB (v, row) List.mem_cons_self
      intro q
      by_cases hc : (q.coef v == 0 || row.coef v % 2 == 0) = true
      · simpa [reduce, hc] using ih hB' q
      · obtain ⟨D, hD, hev⟩ := ih hB' (comb (row.coef v) (q.coef v) q row)
        have hodd : Odd (row.coef v) := by
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc
          exact Int.odd_iff.mpr (by have := Int.emod_two_eq_zero_or_one (row.coef v); omega)
        refine ⟨D * row.coef v, hD.mul hodd, ?_⟩
        simp only [reduce, hc, Bool.false_eq_true, ite_false]
        rw [hev, ev_comb, hrow, smul_zero, sub_zero, mul_smul]

theorem insertRow_valid {B : List (Nat × LF)} (hB : ∀ p ∈ B, p.2.ev e u = 0) {q : LF}
    (hq : q.ev e u = 0) (v : Nat) : ∀ p ∈ insertRow B q v, p.2.ev e u = 0 := by
  intro p hp
  simp only [insertRow, List.mem_append, List.mem_map, List.mem_singleton] at hp
  rcases hp with ⟨p', hp', rfl⟩ | rfl
  · by_cases hc : (p'.2.coef v == 0) = true
    · simpa [hc] using hB p' hp'
    · simp only [hc, Bool.false_eq_true, ite_false, ev_comb, hB p' hp', hq, smul_zero, sub_zero]
  · exact hq

/-- A reduced valid equation with zero form has constant divisible by `16`. -/
theorem const_dvd_of_valid (M : Model A u) {B : List (Nat × LF)}
    (hB : ∀ p ∈ B, p.2.ev e u = 0) {q : LF} (hq : q.ev e u = 0)
    (hz : (reduce B q).isZeroForm = true) : (reduce B q).c % 16 = 0 := by
  obtain ⟨D, -, hev⟩ := reduce_spec e B hB q
  rw [ev_of_isZeroForm hz, hq, smul_zero] at hev
  exact Int.emod_eq_zero_of_dvd (M.cu _ hev)

theorem closes_sound (M : Model A u) {B : List (Nat × LF)}
    (hB : ∀ p ∈ B, p.2.ev e u = 0) {g : List LF} (hg : closes B g = true) :
    ∀ q ∈ g, q.ev e u = 0 := by
  intro q hq
  simp only [closes, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨hz, hc⟩ := hg q hq
  obtain ⟨D, hD, hev⟩ := reduce_spec e B hB q
  rw [ev_of_isZeroForm hz] at hev
  obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hc
  have h0 : (reduce B q).c • u = 0 := by rw [ht, mul_comm, mul_smul, M.h16, smul_zero]
  exact M.odd D _ hD (by rw [← hev, h0])

theorem goalClosed_sound (M : Model A u) {B : List (Nat × LF)}
    (hB : ∀ p ∈ B, p.2.ev e u = 0) {goals : List (List LF)} (hg : goalClosed B goals = true) :
    ∃ g ∈ goals, ∀ q ∈ g, q.ev e u = 0 := by
  simp only [goalClosed, List.any_eq_true] at hg
  obtain ⟨g, hgm, hgc⟩ := hg
  exact ⟨g, hgm, closes_sound e M hB hgc⟩

variable [DecidableEq A]

/-- The multiset of values of the terms is invariant under translation by `8u`. -/
def Bal (u : A) (e : ℕ → A) (terms : List LF) : Prop :=
  ∀ y : A, terms.countP (fun t => decide (t.ev e u = y))
    = terms.countP (fun t => decide (t.ev e u = y + (8 : ℤ) • u))

theorem countP_eraseIdx (p : LF → Bool) (l : List LF) (j : Nat) (hj : j < l.length) :
    l.countP p = (l.eraseIdx j).countP p + (if p l[j] then 1 else 0) := by
  have h1 : l = l.take j ++ l[j] :: l.drop (j + 1) := by
    rw [List.getElem_cons_drop hj, List.take_append_drop]
  rw [List.eraseIdx_eq_take_drop_succ]
  conv_lhs => rw [h1]
  simp only [List.countP_append, List.countP_cons]
  omega

/-- **Pairing step.**  In a balanced list the head has a partner in the tail, and removing both
keeps the list balanced. -/
theorem Bal.pair (M : Model A u) {t : LF} {rest : List LF} (h : Bal u e (t :: rest)) :
    ∃ j, ∃ hj : j < rest.length,
      rest[j].ev e u = t.ev e u + (8 : ℤ) • u ∧ Bal u e (rest.eraseIdx j) := by
  have hne : t.ev e u ≠ t.ev e u + (8 : ℤ) • u := fun h' => M.h8 (by
    have := congrArg (fun z => z - t.ev e u) h'
    simpa using this.symm)
  have h0 := h (t.ev e u)
  simp only [List.countP_cons, decide_true, ite_true, hne, decide_false] at h0
  have hpos : 0 < rest.countP (fun t' => decide (t'.ev e u = t.ev e u + (8 : ℤ) • u)) := by
    simp only [Bool.false_eq_true, ite_false, add_zero] at h0
    omega
  obtain ⟨t', ht', hval⟩ := List.countP_pos_iff.mp hpos
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht'
  have hval' : rest[j].ev e u = t.ev e u + (8 : ℤ) • u := by simpa using hval
  refine ⟨j, hj, hval', ?_⟩
  intro y
  have hy := h y
  simp only [List.countP_cons] at hy
  rw [countP_eraseIdx _ rest j hj, countP_eraseIdx (fun t' => decide (t'.ev e u = y + _)) rest j hj]
    at hy
  have e1 : (rest[j].ev e u = y) ↔ (t.ev e u = y + (8 : ℤ) • u) := by
    rw [hval']
    constructor
    · intro h1
      rw [← h1, add_assoc, ← add_smul]
      norm_num [M.h16]
    · intro h1
      rw [h1, add_assoc, ← add_smul]
      norm_num [M.h16]
  have e2 : (rest[j].ev e u = y + (8 : ℤ) • u) ↔ (t.ev e u = y) := by
    rw [hval']
    exact add_left_inj _
  simp only [decide_eq_true_eq] at hy
  simp only [e1, e2] at hy
  split_ifs at hy <;> omega

variable {goals early : List (List LF)}

/-- **Soundness of the prover.** -/
theorem prove_sound (M : Model A u) :
    ∀ (f : Nat) (B : List (Nat × LF)) (pend terms : List LF),
      prove goals early f B pend terms = true →
      (∀ p ∈ B, p.2.ev e u = 0) → (∀ q ∈ pend, q.ev e u = 0) → Bal u e terms →
      ∃ g, (g ∈ goals ∨ g ∈ early) ∧ ∀ q ∈ g, q.ev e u = 0 := by
  intro f
  induction f with
  | zero => intro B pend terms h; simp [prove] at h
  | succ f ih =>
      intro B pend terms h hB hpend hbal
      cases pend with
      | cons q qs =>
          have hq : q.ev e u = 0 := hpend q List.mem_cons_self
          have hqs : ∀ q' ∈ qs, q'.ev e u = 0 := fun q' h' => hpend q' (List.mem_cons_of_mem _ h')
          obtain ⟨D, hD, hev⟩ := reduce_spec e B hB q
          have hr : (reduce B q).ev e u = 0 := by rw [hev, hq, smul_zero]
          simp only [prove] at h
          by_cases hz : (reduce B q).isZeroForm = true
          · have hc := const_dvd_of_valid e M hB hq hz
            simp only [hz, ite_true, hc, beq_self_eq_true] at h
            exact ih B qs terms h hB hqs hbal
          · simp only [hz, Bool.false_eq_true, ite_false] at h
            cases hp : pickVar (reduce B q) with
            | some v =>
                simp only [hp] at h
                have hB' := insertRow_valid e hB hr v
                by_cases hcl : goalClosed (insertRow B (reduce B q) v) early = true
                · obtain ⟨g, hg, hgv⟩ := goalClosed_sound e M hB' hcl
                  exact ⟨g, Or.inr hg, hgv⟩
                · simp only [hcl, Bool.false_eq_true, ite_false] at h
                  exact ih _ qs terms h hB' hqs hbal
            | none =>
                simp only [hp] at h
                by_cases hd : beq (dbl (half (reduce B q))) (reduce B q) = true
                · simp only [hd, ite_true, Bool.and_eq_true] at h
                  have h2 : (2 : ℤ) • (half (reduce B q)).ev e u = 0 := by
                    rw [← ev_dbl, eq_of_beq hd, hr]
                  rcases M.two _ h2 with h0 | h8
                  · refine ih B _ terms h.1 hB ?_ hbal
                    intro q' hq'
                    rcases List.mem_cons.mp hq' with rfl | hq'
                    · exact h0
                    · exact hqs q' hq'
                  · refine ih B _ terms h.2 hB ?_ hbal
                    intro q' hq'
                    rcases List.mem_cons.mp hq' with rfl | hq'
                    · rw [ev_addc, h8, ← add_smul]
                      norm_num [M.h16]
                    · exact hqs q' hq'
                · simp [hd] at h
      | nil =>
          cases terms with
          | nil =>
              simp only [prove] at h
              obtain ⟨g, hg, hgv⟩ := goalClosed_sound e M hB h
              exact ⟨g, Or.inl hg, hgv⟩
          | cons t rest =>
              simp only [prove, List.all_eq_true, List.mem_range] at h
              obtain ⟨j, hj, hval, hbal'⟩ := hbal.pair e M
              have hj' := h j hj
              rw [List.getElem?_eq_getElem hj] at hj'
              refine ih B _ _ hj' hB ?_ hbal'
              intro q' hq'
              rw [List.mem_singleton.mp hq']
              simp only [pairEq, ev_addc, ev_comb, one_smul, hval]
              rw [neg_smul]
              abel

end Sound

/-! ## 4. The data: the determinant terms and the sixteen cosets -/

/-- The twelve terms of the involution determinant of the pairs `(e₀,e₁), (e₂,e₃), (e₄,e₅)`:
`ζ^(Aᵢ + xⱼ)` with sign `+` (constant `0`) or `-` (constant `8`, i.e. the factor `ζ^(8u) = -1`). -/
def detTerms : List LF :=
  [⟨1, 1, 0, 0, 1, 0, 0, 0, 0⟩,
   ⟨1, 1, 0, 0, 0, 1, 0, 0, 0⟩,
   ⟨1, 0, 1, 1, 0, 0, 0, 0, 0⟩,
   ⟨0, 1, 1, 1, 0, 0, 0, 0, 0⟩,
   ⟨0, 0, 1, 0, 1, 1, 0, 0, 0⟩,
   ⟨0, 0, 0, 1, 1, 1, 0, 0, 0⟩,
   ⟨1, 1, 1, 0, 0, 0, 0, 0, 8⟩,
   ⟨1, 1, 0, 1, 0, 0, 0, 0, 8⟩,
   ⟨0, 0, 1, 1, 1, 0, 0, 0, 8⟩,
   ⟨0, 0, 1, 1, 0, 1, 0, 0, 8⟩,
   ⟨1, 0, 0, 0, 1, 1, 0, 0, 8⟩,
   ⟨0, 1, 0, 0, 1, 1, 0, 0, 8⟩]

/-- The sixteen maximal torsion cosets of the zero set of the involution determinant, as linear
systems in the exponents (units of `u = n/16`): family P (index 0), D (13), M (1, 2, 3, 12, 14,
15) and T (4 to 11).  Produced by `scripts/probes/s16_l18_polygon_concurrency.py`; here they are
only data, and the theorem `stageA` below re-derives their completeness inside the kernel. -/
def cosets : List (List LF) :=
  [[⟨-1, -1, 1, 1, 0, 0, 0, 0, 0⟩, ⟨-1, -1, 0, 0, 1, 1, 0, 0, 0⟩],
   [⟨1, 0, 0, 1, -2, 0, 0, 0, 0⟩, ⟨0, 1, 1, 0, -2, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, -1, 1, 0, 0, 8⟩],
   [⟨0, 0, -1, 1, 0, 0, 0, 0, 8⟩, ⟨1, 0, -2, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, -2, 0, 0, 1, 0, 0, 0⟩],
   [⟨0, 0, -1, 1, 0, 0, 0, 0, 8⟩, ⟨0, 1, -2, 0, 1, 0, 0, 0, 0⟩, ⟨1, 0, -2, 0, 0, 1, 0, 0, 0⟩],
   [⟨-1, -2, 2, 1, 0, 0, 0, 0, 0⟩, ⟨1, 0, -2, 0, 1, 0, 0, 0, 0⟩, ⟨-1, -1, 1, 0, 0, 1, 0, 0, 8⟩],
   [⟨-2, -1, 1, 2, 0, 0, 0, 0, 0⟩, ⟨-1, -1, 0, 1, 1, 0, 0, 0, 8⟩, ⟨0, 1, 0, -2, 0, 1, 0, 0, 0⟩],
   [⟨-1, -2, 2, 1, 0, 0, 0, 0, 0⟩, ⟨-1, -1, 1, 0, 1, 0, 0, 0, 8⟩, ⟨1, 0, -2, 0, 0, 1, 0, 0, 0⟩],
   [⟨-2, -1, 1, 2, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, -2, 1, 0, 0, 0, 0⟩, ⟨-1, -1, 0, 1, 0, 1, 0, 0, 8⟩],
   [⟨-2, -1, 2, 1, 0, 0, 0, 0, 0⟩, ⟨0, 1, -2, 0, 1, 0, 0, 0, 0⟩, ⟨-1, -1, 1, 0, 0, 1, 0, 0, 8⟩],
   [⟨-2, -1, 2, 1, 0, 0, 0, 0, 0⟩, ⟨-1, -1, 1, 0, 1, 0, 0, 0, 8⟩, ⟨0, 1, -2, 0, 0, 1, 0, 0, 0⟩],
   [⟨-1, -2, 1, 2, 0, 0, 0, 0, 0⟩, ⟨1, 0, 0, -2, 1, 0, 0, 0, 0⟩, ⟨-1, -1, 0, 1, 0, 1, 0, 0, 8⟩],
   [⟨-1, -2, 1, 2, 0, 0, 0, 0, 0⟩, ⟨-1, -1, 0, 1, 1, 0, 0, 0, 8⟩, ⟨1, 0, 0, -2, 0, 1, 0, 0, 0⟩],
   [⟨0, 1, 0, 1, -2, 0, 0, 0, 0⟩, ⟨1, 0, 1, 0, -2, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, -1, 1, 0, 0, 8⟩],
   [⟨0, 0, -1, 1, 0, 0, 0, 0, 8⟩, ⟨-1, 1, 0, 0, 0, 0, 0, 0, 8⟩, ⟨0, 0, 0, 0, -1, 1, 0, 0, 8⟩],
   [⟨-1, 1, 0, 0, 0, 0, 0, 0, 8⟩, ⟨-2, 0, 1, 0, 1, 0, 0, 0, 0⟩, ⟨-2, 0, 0, 1, 0, 1, 0, 0, 0⟩],
   [⟨-1, 1, 0, 0, 0, 0, 0, 0, 8⟩, ⟨-2, 0, 0, 1, 1, 0, 0, 0, 0⟩, ⟨-2, 0, 1, 0, 0, 1, 0, 0, 0⟩]]

/-- The form `e_v`. -/
def unitForm : Nat → LF
  | 0 => ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0, 0, 0, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0⟩
  | 6 => ⟨0, 0, 0, 0, 0, 0, 1, 0, 0⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩

/-- The form `e_a - e_b`. -/
def diffForm (a b : Nat) : LF := comb 1 1 (unitForm a) (unitForm b)

/-- The goals "two of the first `k` exponents coincide". -/
def coinc (k : Nat) : List (List LF) :=
  (List.range k).flatMap fun a => ((List.range k).filter fun b => a < b).map fun b => [diffForm a b]

/-- `e_{2x} + e_{2x+1} - e_{2y} - e_{2y+1}`: chords `x` and `y` have the same product. -/
def prodEq (x y : Nat) : LF :=
  comb 1 1 (comb 1 (-1) (unitForm (2 * x)) (unitForm (2 * x + 1)))
    (comb 1 (-1) (unitForm (2 * y)) (unitForm (2 * y + 1)))

/-- `e_{2x} - e_{2x+1} + 8u`: chord `x` is a diameter. -/
def diam (x : Nat) : LF := addc (diffForm (2 * x) (2 * x + 1)) 8

/-- The six pairs of chords. -/
def chordPairs : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- Goals of the classification: a coincidence among six exponents, or one of the cosets. -/
def goalsA : List (List LF) := coinc 6 ++ cosets

/-- Goals of the four-chord analysis: a coincidence among eight exponents, two chords with the
same product, or two diameters. -/
def goalsB : List (List LF) :=
  coinc 8 ++ chordPairs.map (fun p => [prodEq p.1 p.2]) ++
    chordPairs.map (fun p => [diam p.1, diam p.2])

/-- **Kernel computation A** (classification of concurrent triples). -/
theorem stageA_check : prove goalsA (coinc 6) 40 [] [] detTerms = true := by decide +kernel

/-- **Kernel computation B** (no two cosets are compatible on four chords). -/
theorem stageB_check :
    (cosets.all fun ci => cosets.all fun cj =>
      prove goalsB (coinc 8) 40 [] (ci ++ cj.map swap) []) = true := by decide +kernel

/-! ## 5. Reading the goals -/

section Goals

variable {A : Type*} [AddCommGroup A] (e : ℕ → A) (u : A)

theorem ev_unitForm {v : Nat} (hv : v < 8) : (unitForm v).ev e u = e v := by
  interval_cases v <;> simp [unitForm, LF.ev]

theorem ev_diffForm {a b : Nat} (ha : a < 8) (hb : b < 8) :
    (diffForm a b).ev e u = e a - e b := by
  rw [diffForm, ev_comb, ev_unitForm e u ha, ev_unitForm e u hb, one_smul, one_smul]

theorem ev_prodEq {x y : Nat} (hx : x < 4) (hy : y < 4) :
    (prodEq x y).ev e u = e (2 * x) + e (2 * x + 1) - (e (2 * y) + e (2 * y + 1)) := by
  rw [prodEq, ev_comb, ev_comb, ev_comb, ev_unitForm e u (by omega), ev_unitForm e u (by omega),
    ev_unitForm e u (by omega), ev_unitForm e u (by omega)]
  simp only [one_smul, neg_smul, sub_neg_eq_add]

theorem ev_diam {x : Nat} (hx : x < 4) :
    (diam x).ev e u = e (2 * x) - e (2 * x + 1) + (8 : ℤ) • u := by
  rw [diam, ev_addc, ev_diffForm e u (by omega) (by omega)]

theorem coinc_sound {k : Nat} (hk : k ≤ 8) {g : List LF} (hg : g ∈ coinc k)
    (hv : ∀ q ∈ g, q.ev e u = 0) : ∃ a b, a < 8 ∧ b < 8 ∧ a ≠ b ∧ e a = e b := by
  simp only [coinc, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at hg
  obtain ⟨a, ha, b, ⟨hb, hab⟩, rfl⟩ := hg
  have h := hv _ List.mem_cons_self
  rw [ev_diffForm e u (by omega) (by omega)] at h
  exact ⟨a, b, by omega, by omega, by omega, sub_eq_zero.mp h⟩

theorem chordPairs_lt : ∀ p ∈ chordPairs, p.1 < p.2 ∧ p.2 < 4 := by decide

end Goals

/-! ## 6. The model `ZMod (2^(m+1))` with `u = 2^(m-3)` -/

section ZModModel

/-- The unit `u = n/16` of `ZMod n`, `n = 2^(m+1)`. -/
def unit16 (m : ℕ) : ZMod (2 ^ (m + 1)) := ((2 ^ (m - 3) : ℕ) : ZMod (2 ^ (m + 1)))

theorem zsmul_unit16 {m : ℕ} (c : ℤ) :
    c • unit16 m = ((c * 2 ^ (m - 3) : ℤ) : ZMod (2 ^ (m + 1))) := by
  rw [unit16, zsmul_eq_mul]
  push_cast
  rfl

theorem eight_unit16 {m : ℕ} (hm : 3 ≤ m) :
    (8 : ℤ) • unit16 m = ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [zsmul_unit16]
  have : (8 : ℤ) * 2 ^ (3 + k - 3) = ((2 ^ (3 + k) : ℕ) : ℤ) := by
    rw [Nat.add_sub_cancel_left]
    push_cast
    ring
  rw [this, Int.cast_natCast]

theorem zmodModel {m : ℕ} (hm : 3 ≤ m) : Model (ZMod (2 ^ (m + 1))) (unit16 m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hN : ((2 ^ (3 + k + 1) : ℕ) : ℤ) = 16 * 2 ^ k := by push_cast; ring
  have hk : (3 + k - 3 : ℕ) = k := by omega
  have hpos : (0 : ℤ) < 2 ^ k := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [zsmul_unit16, ZMod.intCast_zmod_eq_zero_iff_dvd, hN, hk]
  · rw [zsmul_unit16, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, hN, hk]
    intro h
    have := Int.le_of_dvd (by positivity) h
    omega
  · intro c hc
    rw [zsmul_unit16, ZMod.intCast_zmod_eq_zero_iff_dvd, hN, hk] at hc
    exact (mul_dvd_mul_iff_right hpos.ne').mp hc
  · intro y hy
    have hy' : ((2 * y.val : ℕ) : ZMod (2 ^ (3 + k + 1))) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      simpa [two_mul, two_smul] using hy
    rw [ZMod.natCast_eq_zero_iff] at hy'
    have hlt := ZMod.val_lt y
    obtain ⟨t, ht⟩ := hy'
    have hpow : 2 ^ (3 + k + 1) = 2 * 2 ^ (3 + k) := by ring
    have ht1 : t = 0 ∨ t = 1 := by
      rcases t with _ | _ | t
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        have : 2 ^ (3 + k + 1) * (t + 1 + 1) ≥ 2 ^ (3 + k + 1) * 2 :=
          Nat.mul_le_mul_left _ (by omega)
        omega
    rcases ht1 with rfl | rfl
    · left
      have : y.val = 0 := by omega
      exact (ZMod.val_eq_zero y).mp this
    · right
      have : y.val = 2 ^ (3 + k) := by omega
      rw [eight_unit16 (Nat.le_add_right 3 k), ← this, ZMod.natCast_zmod_val]
  · intro d y hd hy
    have hy' : ((d * (y.val : ℤ) : ℤ) : ZMod (2 ^ (3 + k + 1))) = 0 := by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ← zsmul_eq_mul]
      exact hy
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hy'
    have hcop : IsCoprime ((2 ^ (3 + k + 1) : ℕ) : ℤ) d := by
      push_cast
      have h2 : IsCoprime (2 : ℤ) d := by
        obtain ⟨j, rfl⟩ := hd
        exact ⟨-j, 1, by ring⟩
      exact h2.pow_left
    have hdvd : ((2 ^ (3 + k + 1) : ℕ) : ℤ) ∣ (y.val : ℤ) := hcop.dvd_of_dvd_mul_left hy'
    have hdvd' : 2 ^ (3 + k + 1) ∣ y.val := Int.natCast_dvd_natCast.mp hdvd
    have hlt := ZMod.val_lt y
    have : y.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
    exact (ZMod.val_eq_zero y).mp this

end ZModModel

/-! ## 7. From a vanishing sum of roots of unity to a balanced list -/

section Field

variable {F : Type*} [Field F] {m : ℕ} {ζ : F}

/-- `ζ ^ z` for an exponent `z : ZMod n`. -/
def zp (ζ : F) {n : ℕ} (z : ZMod n) : F := ζ ^ z.val

theorem zp_add (hζ : ζ ^ 2 ^ (m + 1) = 1) (z w : ZMod (2 ^ (m + 1))) :
    zp ζ (z + w) = zp ζ z * zp ζ w := by
  unfold zp
  rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hζ]

theorem zp_natCast (hζ : ζ ^ 2 ^ (m + 1) = 1) (x : ℕ) :
    zp ζ ((x : ℕ) : ZMod (2 ^ (m + 1))) = ζ ^ x := by
  unfold zp
  rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hζ]

theorem zp_eight (hm : 3 ≤ m) (hζ : IsPrimitiveRoot ζ (2 ^ (m + 1))) :
    zp ζ ((8 : ℤ) • unit16 m) = -1 := by
  rw [eight_unit16 hm, zp_natCast hζ.pow_eq_one, LamLeungTwoPow.pow_half_eq_neg_one hζ]

theorem zp_add_eight (hm : 3 ≤ m) (hζ : IsPrimitiveRoot ζ (2 ^ (m + 1)))
    (z : ZMod (2 ^ (m + 1))) : zp ζ (z + (8 : ℤ) • unit16 m) = -zp ζ z := by
  rw [zp_add hζ.pow_eq_one, zp_eight hm hζ, mul_neg_one]

/-- The generating identity: a sum of powers of `ζ` over a list, sorted by exponent. -/
theorem sum_countP (e : ℕ → ZMod (2 ^ (m + 1))) (u : ZMod (2 ^ (m + 1))) (l : List LF) :
    ∑ s ∈ Finset.range (2 ^ (m + 1)),
        ((l.countP (fun t => decide ((t.ev e u).val = s)) : ℕ) : F) * ζ ^ s
      = (l.map fun t => zp ζ (t.ev e u)).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons, Nat.cast_add, add_mul,
        Finset.sum_add_distrib, ih]
      rw [add_comm]
      congr 1
      have hlt : (t.ev e u).val < 2 ^ (m + 1) := ZMod.val_lt _
      simp only [decide_eq_true_eq, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_range, hlt, ite_true, zp]

variable [CharZero F]

/-- **Engine** (Lam–Leung for `2`-power order, from `LamLeungTwoPow`): if the powers of `ζ`
listed by `l` sum to zero, the list of exponents is invariant under `+ n/2`. -/
theorem bal_of_sum_eq_zero (hm : 3 ≤ m) (hζ : IsPrimitiveRoot ζ (2 ^ (m + 1)))
    (e : ℕ → ZMod (2 ^ (m + 1))) (l : List LF)
    (h : (l.map fun t => zp ζ (t.ev e (unit16 m))).sum = 0) : Bal (unit16 m) e l := by
  set u := unit16 m with hu
  have h8 : (8 : ℤ) • u = ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) := eight_unit16 hm
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  have hcoef := (LamLeungTwoPow.vanishing_iff_antipodal_coeffs (F := F) hζ
    (fun s => ((l.countP (fun t => decide ((t.ev e u).val = s)) : ℕ) : ℚ))).mp (by
      rw [← h, ← sum_countP]
      simp)
  have hK : ∀ z : ZMod (2 ^ (m + 1)),
      l.countP (fun t => decide (t.ev e u = z))
        = l.countP (fun t => decide ((t.ev e u).val = z.val)) := by
    intro z
    apply List.countP_congr
    intro t _
    simp only [decide_eq_true_eq]
    exact ⟨fun h' => by rw [h'], fun h' => ZMod.val_injective _ h'⟩
  have key : ∀ y : ZMod (2 ^ (m + 1)), y.val < 2 ^ m →
      l.countP (fun t => decide (t.ev e u = y))
        = l.countP (fun t => decide (t.ev e u = y + (8 : ℤ) • u)) := by
    intro y hy
    have hval : (y + (8 : ℤ) • u).val = y.val + 2 ^ m := by
      rw [h8, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 ^ m < 2 ^ (m + 1)),
        Nat.mod_eq_of_lt (by omega)]
    rw [hK, hK, hval]
    exact_mod_cast hcoef y.val hy
  intro y
  by_cases hy : y.val < 2 ^ m
  · exact key y hy
  · have hlt := ZMod.val_lt y
    have hval : (y + (8 : ℤ) • u).val = y.val - 2 ^ m := by
      rw [h8, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 ^ m < 2 ^ (m + 1))]
      have : y.val + 2 ^ m = (y.val - 2 ^ m) + 2 ^ (m + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h16 : y + (8 : ℤ) • u + (8 : ℤ) • u = y := by
      rw [add_assoc, ← add_smul, show (8 : ℤ) + 8 = 16 by norm_num, (zmodModel hm).h16, add_zero]
    have := key (y + (8 : ℤ) • u) (by rw [hval]; omega)
    rw [h16] at this
    exact this.symm

/-! ## 8. The involution determinant -/

/-- The involution determinant of three pairs (as in `_S16L18PolygonInvolution`): it vanishes iff
the three points `(aᵢ bᵢ, aᵢ + bᵢ)` are collinear. -/
def invDet (a₁ b₁ a₂ b₂ a₃ b₃ : F) : F :=
  (a₁ - b₂) * (a₂ - b₃) * (a₃ - b₁) - (a₁ - b₃) * (a₂ - b₁) * (a₃ - b₂)

omit [CharZero F] in
theorem invDet_eq_zero_of_line {p q a₁ b₁ a₂ b₂ a₃ b₃ : F}
    (h₁ : a₁ + b₁ = p + q * (a₁ * b₁)) (h₂ : a₂ + b₂ = p + q * (a₂ * b₂))
    (h₃ : a₃ + b₃ = p + q * (a₃ * b₃)) : invDet a₁ b₁ a₂ b₂ a₃ b₃ = 0 := by
  unfold invDet
  linear_combination (a₂ * b₂ - a₃ * b₃) * h₁ + (a₃ * b₃ - a₁ * b₁) * h₂
    + (a₁ * b₁ - a₂ * b₂) * h₃

omit [CharZero F] in
/-- The twelve terms of `detTerms` are the monomials of the involution determinant. -/
theorem detTerms_sum (hm : 3 ≤ m) (hζ : IsPrimitiveRoot ζ (2 ^ (m + 1)))
    (e : ℕ → ZMod (2 ^ (m + 1))) :
    (detTerms.map fun t => zp ζ (t.ev e (unit16 m))).sum
      = invDet (zp ζ (e 0)) (zp ζ (e 1)) (zp ζ (e 2)) (zp ζ (e 3)) (zp ζ (e 4)) (zp ζ (e 5)) := by
  simp only [detTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LF.ev, one_smul,
    zero_smul, add_zero, zero_add]
  simp only [zp_add_eight hm hζ]
  simp only [zp_add hζ.pow_eq_one, invDet]
  ring

end Field

/-! ## 9. The involution lemma -/

section Main

variable {F : Type*} [Field F] {m : ℕ} {ζ : F}

/-- The classification statement for a field `F` with a primitive `2^(m+1)`-th root `ζ`: three
chords of `μ_n` on a common line `a + b = p + q·ab`, with distinct endpoints, lie in one of the
sixteen cosets.  It is a theorem in characteristic `0` (`triple_in_coset`); over `𝔽_p` it holds
exactly when no "accidental" triple exists, which is the case when `p` divides the norm of no
nonzero value of the twelve-term determinant (not formalised; false for small `p`). -/
def ClassifiesTriples (ζ : F) (m : ℕ) : Prop :=
  ∀ e : ℕ → ZMod (2 ^ (m + 1)), (∀ a b, a < 8 → b < 8 → a ≠ b → e a ≠ e b) → ∀ p q : F,
    (∀ x, x < 3 → zp ζ (e (2 * x)) + zp ζ (e (2 * x + 1))
      = p + q * (zp ζ (e (2 * x)) * zp ζ (e (2 * x + 1)))) →
    ∃ g ∈ cosets, ∀ r ∈ g, r.ev e (unit16 m) = 0

/-- **Classification in characteristic `0`**: three chords on a common line `a + b = p + q·ab`,
with distinct endpoints, lie in one of the sixteen cosets. -/
theorem triple_in_coset [CharZero F] (hm : 3 ≤ m) (hζ : IsPrimitiveRoot ζ (2 ^ (m + 1))) :
    ClassifiesTriples ζ m := by
  intro e hinj p q hline
  have hbal : Bal (unit16 m) e detTerms :=
    bal_of_sum_eq_zero hm hζ e detTerms (by
      rw [detTerms_sum hm hζ]
      exact invDet_eq_zero_of_line (hline 0 (by norm_num)) (hline 1 (by norm_num))
        (hline 2 (by norm_num)))
  obtain ⟨g, hg, hv⟩ := prove_sound e (zmodModel hm) 40 [] [] detTerms stageA_check
    (by simp) (by simp) hbal
  have hco : g ∈ coinc 6 ∨ g ∈ cosets := by
    rcases hg with hg | hg
    · exact List.mem_append.mp hg
    · exact Or.inl hg
  rcases hco with hco | hco
  · obtain ⟨a, b, ha, hb, hab, heq⟩ := coinc_sound e (unit16 m) (by norm_num) hco hv
    exact absurd heq (hinj a b ha hb hab)
  · exact ⟨g, hco, hv⟩

/-- **IL₃, exponent form, in any field in which the classification holds.**  Four chords of
`μ_n`, `n = 2^(m+1) ≥ 16`, with eight distinct endpoints `ζ^(e i)`, all satisfying
`a + b = p + q·ab`, force `p = q = 0`.  The step from the classification to IL₃ is
characteristic-free. -/
theorem no_four_chords_exponents_of_classifies (hm : 3 ≤ m)
    (hζ : IsPrimitiveRoot ζ (2 ^ (m + 1))) (hcl : ClassifiesTriples ζ m)
    (e : ℕ → ZMod (2 ^ (m + 1)))
    (hP : ∀ a b, a < 8 → b < 8 → a ≠ b → zp ζ (e a) ≠ zp ζ (e b)) (p q : F)
    (hline : ∀ x, x < 4 → zp ζ (e (2 * x)) + zp ζ (e (2 * x + 1))
      = p + q * (zp ζ (e (2 * x)) * zp ζ (e (2 * x + 1)))) :
    p = 0 ∧ q = 0 := by
  have hinj : ∀ a b, a < 8 → b < 8 → a ≠ b → e a ≠ e b :=
    fun a b ha hb hab h => hP a b ha hb hab (by rw [h])
  -- chords 0, 1, 2
  obtain ⟨g₁, hg₁, hv₁⟩ := hcl e hinj p q (fun x hx => hline x (by omega))
  -- chords 0, 1, 3
  set e' : ℕ → ZMod (2 ^ (m + 1)) := fun i => if i = 4 then e 6 else if i = 5 then e 7
    else if i = 6 then e 4 else if i = 7 then e 5 else e i with he'
  have hinj' : ∀ a b, a < 8 → b < 8 → a ≠ b → e' a ≠ e' b := by
    intro a b ha hb hab
    interval_cases a <;> interval_cases b <;> first
      | exact absurd rfl hab
      | (simp only [he']; norm_num; exact hinj _ _ (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨g₂, hg₂, hv₂⟩ := hcl e' hinj' p q (by
    intro x hx
    interval_cases x
    · simpa [he'] using hline 0 (by norm_num)
    · simpa [he'] using hline 1 (by norm_num)
    · simpa [he'] using hline 3 (by norm_num))
  -- the two cosets together
  have hB : prove goalsB (coinc 8) 40 [] (g₁ ++ g₂.map swap) [] = true := by
    have h := stageB_check
    rw [List.all_eq_true] at h
    have h1 := h g₁ hg₁
    rw [List.all_eq_true] at h1
    exact h1 g₂ hg₂
  have hpend : ∀ r ∈ g₁ ++ g₂.map swap, r.ev e (unit16 m) = 0 := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hv₁ r hr
    · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      rw [ev_swap]
      exact hv₂ r' hr'
  obtain ⟨g, hg, hv⟩ := prove_sound e (zmodModel hm) 40 [] _ [] hB (by simp) hpend
    (fun y => rfl)
  have hcases : g ∈ coinc 8 ∨ (∃ c ∈ chordPairs, g = [prodEq c.1 c.2]) ∨
      (∃ c ∈ chordPairs, g = [diam c.1, diam c.2]) := by
    rcases hg with hg | hg
    · simp only [goalsB, List.mem_append, List.mem_map] at hg
      rcases hg with (hg | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
      · exact Or.inl hg
      · exact Or.inr (Or.inl ⟨c, hc, rfl⟩)
      · exact Or.inr (Or.inr ⟨c, hc, rfl⟩)
    · exact Or.inl hg
  have hone := hζ.pow_eq_one
  rcases hcases with hco | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
  · obtain ⟨a, b, ha, hb, hab, heq⟩ := coinc_sound e (unit16 m) le_rfl hco hv
    exact absurd heq (hinj a b ha hb hab)
  · -- two chords with the same product: same sum, hence the same chord
    obtain ⟨hxy, hy⟩ := chordPairs_lt c hc
    obtain ⟨x, y⟩ := c
    simp only at hxy hy hv
    have hx : x < 4 := by omega
    have h0 := hv _ List.mem_cons_self
    rw [ev_prodEq e _ hx hy, sub_eq_zero] at h0
    have hprod : zp ζ (e (2 * x)) * zp ζ (e (2 * x + 1))
        = zp ζ (e (2 * y)) * zp ζ (e (2 * y + 1)) := by
      rw [← zp_add hone, ← zp_add hone, h0]
    have hsum : zp ζ (e (2 * x)) + zp ζ (e (2 * x + 1))
        = zp ζ (e (2 * y)) + zp ζ (e (2 * y + 1)) := by
      rw [hline x hx, hline y hy, hprod]
    have hfac : (zp ζ (e (2 * x)) - zp ζ (e (2 * y)))
        * (zp ζ (e (2 * x)) - zp ζ (e (2 * y + 1))) = 0 := by
      linear_combination zp ζ (e (2 * x)) * hsum - hprod
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (sub_eq_zero.mp h) (hP _ _ (by omega) (by omega) (by omega))
    · exact absurd (sub_eq_zero.mp h) (hP _ _ (by omega) (by omega) (by omega))
  · -- two diameters: `p = q·a² = q·a'²` with `a² ≠ a'²`
    obtain ⟨hxy, hy⟩ := chordPairs_lt c hc
    obtain ⟨x, y⟩ := c
    simp only at hxy hy hv
    have hx : x < 4 := by omega
    have hdiam : ∀ z, z < 4 → (diam z).ev e (unit16 m) = 0 →
        zp ζ (e (2 * z + 1)) = -zp ζ (e (2 * z)) ∧
          p = q * (zp ζ (e (2 * z)) * zp ζ (e (2 * z))) := by
      intro z hz h0
      rw [ev_diam e _ hz] at h0
      have h1 : e (2 * z + 1) = e (2 * z) + (8 : ℤ) • unit16 m := by
        rw [sub_add_eq_add_sub, sub_eq_zero] at h0
        exact h0.symm
      have h2 : zp ζ (e (2 * z + 1)) = -zp ζ (e (2 * z)) := by
        rw [h1, zp_add_eight hm hζ]
      refine ⟨h2, ?_⟩
      have h3 := hline z hz
      rw [h2] at h3
      linear_combination -h3
    obtain ⟨hx1, hx2⟩ := hdiam x hx (hv _ List.mem_cons_self)
    obtain ⟨hy1, hy2⟩ := hdiam y hy (hv _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hne1 : zp ζ (e (2 * x)) - zp ζ (e (2 * y)) ≠ 0 :=
      sub_ne_zero.mpr (hP _ _ (by omega) (by omega) (by omega))
    have hne2 : zp ζ (e (2 * x)) + zp ζ (e (2 * y)) ≠ 0 := by
      intro h
      have : zp ζ (e (2 * x)) = zp ζ (e (2 * y + 1)) := by
        rw [hy1]
        linear_combination h
      exact hP _ _ (by omega) (by omega) (by omega) this
    have hq : q * ((zp ζ (e (2 * x)) - zp ζ (e (2 * y))) * (zp ζ (e (2 * x)) + zp ζ (e (2 * y))))
        = 0 := by
      linear_combination hy2 - hx2
    have hq0 : q = 0 := by
      rcases mul_eq_zero.mp hq with h | h
      · exact h
      · exact absurd h (mul_ne_zero hne1 hne2)
    exact ⟨by rw [hx2, hq0, zero_mul], hq0⟩

/-- **IL₃, exponent form, characteristic `0`.** -/
theorem no_four_chords_exponents [CharZero F] (hm : 3 ≤ m)
    (hζ : IsPrimitiveRoot ζ (2 ^ (m + 1))) (e : ℕ → ZMod (2 ^ (m + 1)))
    (hP : ∀ a b, a < 8 → b < 8 → a ≠ b → zp ζ (e a) ≠ zp ζ (e b)) (p q : F)
    (hline : ∀ x, x < 4 → zp ζ (e (2 * x)) + zp ζ (e (2 * x + 1))
      = p + q * (zp ζ (e (2 * x)) * zp ζ (e (2 * x + 1)))) :
    p = 0 ∧ q = 0 :=
  no_four_chords_exponents_of_classifies hm hζ (triple_in_coset hm hζ) e hP p q hline

/-- **IL₃, point form, in any field in which the classification holds.**  Eight distinct
`2^(m+1)`-th roots of unity `P 0, …, P 7` (`m ≥ 3`) whose four chords `{P (2x), P (2x+1)}` all
satisfy `a + b = p + q·ab` force `p = q = 0`. -/
theorem no_four_chords_of_classifies (hm : 3 ≤ m) (hζ : IsPrimitiveRoot ζ (2 ^ (m + 1)))
    (hcl : ClassifiesTriples ζ m) (P : ℕ → F)
    (hroot : ∀ i, i < 8 → P i ^ 2 ^ (m + 1) = 1)
    (hP : ∀ a b, a < 8 → b < 8 → a ≠ b → P a ≠ P b) (p q : F)
    (hline : ∀ x, x < 4 → P (2 * x) + P (2 * x + 1) = p + q * (P (2 * x) * P (2 * x + 1))) :
    p = 0 ∧ q = 0 := by
  have hex : ∀ i, ∃ k : ℕ, i < 8 → ζ ^ k = P i := by
    intro i
    by_cases hi : i < 8
    · obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one (hroot i hi)
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose k hk using hex
  have hz : ∀ i, i < 8 → zp ζ ((k i : ℕ) : ZMod (2 ^ (m + 1))) = P i := fun i hi => by
    rw [zp_natCast hζ.pow_eq_one, hk i hi]
  refine no_four_chords_exponents_of_classifies hm hζ hcl
    (fun i => ((k i : ℕ) : ZMod (2 ^ (m + 1)))) ?_ p q ?_
  · intro a b ha hb hab
    rw [hz a ha, hz b hb]
    exact hP a b ha hb hab
  · intro x hx
    rw [hz _ (by omega), hz _ (by omega)]
    exact hline x hx

/-- **IL₃, point form, characteristic `0`.** -/
theorem no_four_chords [CharZero F] (hm : 3 ≤ m) (hζ : IsPrimitiveRoot ζ (2 ^ (m + 1)))
    (P : ℕ → F) (hroot : ∀ i, i < 8 → P i ^ 2 ^ (m + 1) = 1)
    (hP : ∀ a b, a < 8 → b < 8 → a ≠ b → P a ≠ P b) (p q : F)
    (hline : ∀ x, x < 4 → P (2 * x) + P (2 * x + 1) = p + q * (P (2 * x) * P (2 * x + 1))) :
    p = 0 ∧ q = 0 :=
  no_four_chords_of_classifies hm hζ (triple_in_coset hm hζ) P hroot hP p q hline

end Main

/-! ## 10. Counting form -/

section Count

variable {F : Type*} [Field F] [DecidableEq F]

/-- A *chord of `μ_N` on the line `(p, q)`*: a two-element set `{a, b}` of `N`-th roots of unity
with `a + b = p + q·ab`.  Equivalently `{a, b}` is a 2-cycle of the Möbius involution
`x ↦ (p - x)/(1 - q x)`; over `ℂ` with `q = p̄` it is a chord of the regular `N`-gon through the
point `p`. -/
def IsChord (N : ℕ) (p q : F) (s : Finset F) : Prop :=
  ∃ a b, a ≠ b ∧ s = {a, b} ∧ a ^ N = 1 ∧ b ^ N = 1 ∧ a + b = p + q * (a * b)

omit [DecidableEq F] in
/-- Two chords of the same line through a common endpoint coincide unless `p q = 1`. -/
theorem chord_eq_of_common {p q x y y' : F} (hpq : p * q ≠ 1)
    (h : x + y = p + q * (x * y)) (h' : x + y' = p + q * (x * y')) : y = y' := by
  by_contra hne
  have h1 : (y - y') * (1 - q * x) = 0 := by linear_combination h - h'
  have h2 : q * x = 1 := by
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd (sub_eq_zero.mp h2) hne
    · linear_combination -h2
  have h3 : x = p := by linear_combination h + y * h2
  exact hpq (by rw [← h3, mul_comm]; exact h2)

variable {m : ℕ} {ζ : F}

/-- **IL₃, counting form, in any field in which the classification holds** (conditional outside
characteristic `0`).  Let `n = 2^(m+1) ≥ 16` and let `F` contain a primitive `n`-th root of unity
`ζ` with `ClassifiesTriples ζ m`.  If `(p, q) ≠ (0, 0)` and `p q ≠ 1`, at most three two-element
subsets `{a, b}` of `μ_n` satisfy `a + b = p + q·ab`. -/
theorem card_chords_le_three_of_classifies (hm : 3 ≤ m) (hζ : IsPrimitiveRoot ζ (2 ^ (m + 1)))
    (hcl : ClassifiesTriples ζ m) {p q : F}
    (h0 : ¬(p = 0 ∧ q = 0)) (h1 : p * q ≠ 1) (C : Finset (Finset F))
    (hC : ∀ s ∈ C, IsChord (2 ^ (m + 1)) p q s) : C.card ≤ 3 := by
  by_contra hcard
  have h4 : Fintype.card (Fin 4) ≤ Fintype.card C := by
    simp only [Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h4
  have hs : ∀ i : Fin 4, IsChord (2 ^ (m + 1)) p q (f i).1 := fun i => hC _ (f i).2
  choose a b hab hs' ha hb hl using hs
  have hl' : ∀ i, b i + a i = p + q * (b i * a i) := fun i => by
    rw [add_comm, mul_comm (b i)]
    exact hl i
  have hne : ∀ i j, i ≠ j → ({a i, b i} : Finset F) ≠ {a j, b j} := by
    intro i j hij h
    rw [← hs' i, ← hs' j] at h
    exact hij (f.injective (Subtype.ext h))
  have hdisj : ∀ i j, i ≠ j → a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ a j ∧ b i ≠ b j := by
    intro i j hij
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have hj := hl j
      rw [← h] at hj
      have := chord_eq_of_common h1 (hl i) hj
      exact hne i j hij (by rw [h, this])
    · have hj := hl' j
      rw [← h] at hj
      have := chord_eq_of_common h1 (hl i) hj
      exact hne i j hij (by rw [h, this, Finset.pair_comm])
    · have hj := hl j
      rw [← h] at hj
      have := chord_eq_of_common h1 (hl' i) hj
      exact hne i j hij (by rw [h, this, Finset.pair_comm])
    · have hj := hl' j
      rw [← h] at hj
      have := chord_eq_of_common h1 (hl' i) hj
      exact hne i j hij (by rw [h, this])
  have hab' : ∀ i j, a i ≠ b j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact hab i
    · exact (hdisj i j hij).2.1
  let idx : ℕ → Fin 4 := fun n => ⟨n / 2 % 4, Nat.mod_lt _ (by norm_num)⟩
  let P : ℕ → F := fun n => if n % 2 = 0 then a (idx n) else b (idx n)
  have hidx : ∀ i j, i < 8 → j < 8 → i % 2 = j % 2 → idx i = idx j → i = j := by
    intro i j hi hj hpar h
    have := congrArg Fin.val h
    simp only [idx] at this
    omega
  refine h0 (no_four_chords_of_classifies hm hζ hcl P ?_ ?_ p q ?_)
  · intro i _
    by_cases hi : i % 2 = 0
    · simp only [P, hi, ite_true]
      exact ha _
    · simp only [P, hi, ite_false]
      exact hb _
  · intro i j hi hj hij h
    by_cases hi2 : i % 2 = 0 <;> by_cases hj2 : j % 2 = 0
    · simp only [P, hi2, hj2, ite_true] at h
      by_cases hidxeq : idx i = idx j
      · exact hij (hidx i j hi hj (by omega) hidxeq)
      · exact (hdisj _ _ hidxeq).1 h
    · simp only [P, hi2, hj2, ite_true, ite_false] at h
      exact hab' _ _ h
    · simp only [P, hi2, hj2, ite_true, ite_false] at h
      exact hab' _ _ h.symm
    · simp only [P, hi2, hj2, ite_false] at h
      by_cases hidxeq : idx i = idx j
      · exact hij (hidx i j hi hj (by omega) hidxeq)
      · exact (hdisj _ _ hidxeq).2.2.2 h
  · intro x hx
    have e1 : idx (2 * x) = ⟨x, hx⟩ := by
      apply Fin.ext
      simp only [idx]
      omega
    have e2 : idx (2 * x + 1) = ⟨x, hx⟩ := by
      apply Fin.ext
      simp only [idx]
      omega
    have p1 : (2 * x) % 2 = 0 := by omega
    have p2 : ¬ (2 * x + 1) % 2 = 0 := by omega
    simp only [P, p1, p2, ite_true, ite_false, e1, e2]
    exact hl _

variable [CharZero F]

/-- **IL₃, counting form, characteristic `0`, with a primitive root in the field.** -/
theorem card_chords_le_three (hm : 3 ≤ m) (hζ : IsPrimitiveRoot ζ (2 ^ (m + 1))) {p q : F}
    (h0 : ¬(p = 0 ∧ q = 0)) (h1 : p * q ≠ 1) (C : Finset (Finset F))
    (hC : ∀ s ∈ C, IsChord (2 ^ (m + 1)) p q s) : C.card ≤ 3 :=
  card_chords_le_three_of_classifies hm hζ (triple_in_coset hm hζ) h0 h1 C hC

/-- **IL₃ for every `2`-power order in characteristic `0`.**  Let `F` be any field of
characteristic `0`, `k` any natural number, and `(p, q) ≠ (0, 0)` with `p q ≠ 1`.  Then at most
three two-element sets `{a, b}` of `2^k`-th roots of unity in `F` satisfy `a + b = p + q·ab`.
(Proof: pass to the algebraic closure, which contains a primitive `2^(k+4)`-th root of unity.) -/
theorem card_chords_le_three_charZero (k : ℕ) {p q : F} (h0 : ¬(p = 0 ∧ q = 0)) (h1 : p * q ≠ 1)
    (C : Finset (Finset F)) (hC : ∀ s ∈ C, IsChord (2 ^ k) p q s) : C.card ≤ 3 := by
  classical
  let φ : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
  have hφ : Function.Injective φ := φ.injective
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F)
    (2 ^ (k + 3 + 1))
  let ψ : Finset F ↪ Finset (AlgebraicClosure F) := ⟨Finset.map ⟨φ, hφ⟩, Finset.map_injective _⟩
  have key := card_chords_le_three (m := k + 3) (by omega) hζ (p := φ p) (q := φ q)
    (by
      rintro ⟨hp, hq⟩
      exact h0 ⟨(map_eq_zero φ).mp hp, (map_eq_zero φ).mp hq⟩)
    (by
      rw [← map_mul, Ne, map_eq_one_iff φ hφ]
      exact h1)
    (C.map ψ)
    (by
      intro s hs
      obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_map.mp hs
      obtain ⟨a, b, hab, rfl, ha, hb, hl⟩ := hC s₀ hs₀
      refine ⟨φ a, φ b, fun h => hab (hφ h), ?_, ?_, ?_, ?_⟩
      · simp [ψ]
      · rw [← map_pow, show k + 3 + 1 = k + 4 by ring, pow_add, pow_mul, ha, one_pow, map_one]
      · rw [← map_pow, show k + 3 + 1 = k + 4 by ring, pow_add, pow_mul, hb, one_pow, map_one]
      · rw [← map_add, hl, map_add, map_mul, map_mul])
  simpa using key

end Count

/-! ## 11. What IL₃ says about lists at agreement `k + 1`

The survey `surveys/2026-11-29-list-inverse-theorem.md` (Section 0 and Lemma 3.1) writes a
received word for `RS[μ_n, k]` as a linear functional `Φ` on polynomials (its syndrome), and a
set `T` of `e = n - k - 1` positions as a *raw member* of the list at agreement `k + 1` iff
`Φ(Z_T) = 0`, `Z_T` the locator of `T`.  For an `(e - 2)`-set `R` the raw members containing `R`
are `R ∪ {x, y}` with `Φ(Z_R (X - x)(X - y)) = 0`, i.e. `A xy - B (x + y) + C = 0` with
`(A, B, C) = (Φ Z_R, Φ (X Z_R), Φ (X² Z_R))`.  The type "other" of Lemma 3.1 is `B ≠ 0`,
`(A, C) ≠ (0, 0)`, `B² ≠ A C`.  The theorem below is the local step of Theorem R1 with `c = 3`:
such an `R` lies in **at most three** raw members.  It is proved for an arbitrary linear
functional on `F[X]` (no degree restriction is needed) and any field of characteristic `0`.
Theorem R1 itself (the global double count) and Corollary R1 are **not** formalised. -/

section RawMembers

open Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

omit [DecidableEq F] in
/-- Expansion of `Φ(Z (X - x)(X - y))` for a linear functional `Φ`. -/
theorem functional_quadratic (Φ : F[X] →ₗ[F] F) (Z : F[X]) (x y : F) :
    Φ (Z * ((X - Polynomial.C x) * (X - Polynomial.C y)))
      = Φ (X ^ 2 * Z) - (x + y) * Φ (X * Z) + x * y * Φ Z := by
  have h : Z * ((X - Polynomial.C x) * (X - Polynomial.C y))
      = X ^ 2 * Z - (x + y) • (X * Z) + (x * y) • Z := by
    simp only [smul_eq_C_mul, map_add, map_mul]
    ring
  rw [h, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- **Local list bound at agreement `k + 1` (IL₃ form), characteristic `0`.**  Let `Φ` be a
linear functional on `F[X]` and `Z` a polynomial (the locator of an `(e - 2)`-set `R`), and put
`A = Φ Z`, `B = Φ (X Z)`, `C = Φ (X² Z)`.  If `(A, B, C)` is of type *other* (`B ≠ 0`,
`(A, C) ≠ (0, 0)`, `B² ≠ A C`), then at most three two-element sets `{x, y}` of `2^k`-th roots of
unity satisfy `Φ(Z (X - x)(X - y)) = 0`.  In the survey's language: a non-dihedral `R` lies in
at most three raw members of the list at agreement `k + 1`.  (No hypothesis that `x, y ∉ R` is
needed.) -/
theorem card_rawMembers_le_three [CharZero F] (k : ℕ) (Φ : F[X] →ₗ[F] F) (Z : F[X])
    (hB : Φ (X * Z) ≠ 0) (hAC : ¬(Φ Z = 0 ∧ Φ (X ^ 2 * Z) = 0))
    (hdeg : Φ (X * Z) ^ 2 ≠ Φ Z * Φ (X ^ 2 * Z)) (S : Finset (Finset F))
    (hS : ∀ s ∈ S, ∃ x y, x ≠ y ∧ s = {x, y} ∧ x ^ 2 ^ k = 1 ∧ y ^ 2 ^ k = 1 ∧
      Φ (Z * ((X - Polynomial.C x) * (X - Polynomial.C y))) = 0) :
    S.card ≤ 3 := by
  set A := Φ Z
  set B := Φ (X * Z)
  set C' := Φ (X ^ 2 * Z)
  refine card_chords_le_three_charZero (p := C' / B) (q := A / B) k ?_ ?_ S ?_
  · rintro ⟨hp, hq⟩
    rcases div_eq_zero_iff.mp hp with hp | hp
    · rcases div_eq_zero_iff.mp hq with hq | hq
      · exact hAC ⟨hq, hp⟩
      · exact hB hq
    · exact hB hp
  · intro h1
    apply hdeg
    field_simp at h1
    linear_combination -h1
  · intro s hs
    obtain ⟨x, y, hxy, rfl, hx, hy, h0⟩ := hS s hs
    refine ⟨x, y, hxy, rfl, hx, hy, ?_⟩
    rw [functional_quadratic] at h0
    field_simp
    linear_combination -h0

end RawMembers

#print axioms prove_sound
#print axioms stageA_check
#print axioms stageB_check
#print axioms bal_of_sum_eq_zero
#print axioms triple_in_coset
#print axioms no_four_chords_exponents
#print axioms no_four_chords
#print axioms card_chords_le_three_of_classifies
#print axioms card_chords_le_three
#print axioms card_chords_le_three_charZero
#print axioms functional_quadratic
#print axioms card_rawMembers_le_three

end ArkLib.ProximityGap.Frontier.S16L18IL3
