STATUS: IN PROGRESS

# Lane 29 — Theorem R1 (list inverse theorem at agreement k+1), formalised

Branch `claude/pp1216-l29-theorem-r1`. Scope reminder: Theorem R1 concerns **agreement exactly
`k + 1`** (radius `e = n - k - 1`) only. It is not a list bound at the bracket radii and moves no
benchmark integer.

## 1. Kernel-checked results

### 1.1 Headline: `n = 64`, rate 1/2, agreement 33, characteristic 0 (unconditional)

`ArkLib/Research/ProximityGap/Frontier/_S16L29R1Rate12N64.lean`,
theorem `r1_rate_half_n64_charZero`. Field `F` of characteristic 0 with a primitive 64-th root
of unity `ζ`; domain `μ_64 = {ζ^i}`; code `RS[F, μ_64, 32]` (polynomials of degree `< 32`);
agreement `≥ 33`:

1. every received word has at most `P(64,32) = C(64,31)/64 = 27,767,032,438,524,099` codewords;
2. the bound is attained (word `x^63 + β x^32`; list = the product class `∏T = 1`);
3. a word whose centre is not rational (`Φ_u ∉ span(ev_0, ev_∞)` on degree `≤ 31`) has at most
   `0.94 P(64,32)` codewords; hence every maximiser has a rational (product-class) centre.

`#print axioms`: `[propext, Classical.choice, Quot.sound]`. No `sorry`, no `native_decide`
(the class counts are `decide +kernel` over a verified DP).

### 1.2 Same cell over any field, conditional on lane 18's classification

`r1_rate_half_n64_of_classifies`: statements 1–3 hold in any field with a primitive 64-th root
of unity `ζ` satisfying `S16L18IL3.ClassifiesTriples ζ 5`. **Conditional**: that hypothesis is
not proved for any finite field here. (Lane 18's probe: over `F_p`, `p ≡ 1 mod 64`, IL_3 holds
for all `p > 708,158,977`; not formalised.)

### 1.3 Against the in-tree list definitions

`_S16L29R1InTreeBridge.lean`, with `dom64 hζ : Fin 64 ↪ F`, `i ↦ ζ^i`:

* `closeCodewords_n64_charZero` (char 0, unconditional): for every `y : Fin 64 → F`,
  `Code.closeCodewords (ReedSolomon.code (dom64 hζ) 32) y 31` is finite with
  `ncard ≤ 27,767,032,438,524,099`;
* `closeCodewords_n64_charZero_attained`: some `y` has `ncard = 27,767,032,438,524,099`;
* `closeCodewords_n64_of_classifies`: both, over any field, **conditional** on
  `ClassifiesTriples ζ 5`.

So the maximal list size of `RS[F, μ_64, 32]` at Hamming radius 31 (agreement 33) over a
char-0 field is exactly `C(64,31)/64`.

`#print axioms` for all three: `[propext, Classical.choice, Quot.sound]`.

### 1.4 The field-independent core

`_S16L29R1Core.lean` (any field; IL_c as the hypothesis `ILBound`):

| theorem | survey step |
|---|---|
| `repr_err` | error-vector representation `Φ = Σ_{x∈T} c_x ev_x` on degree `≤ e` (needs only vanishing power sums on `G`) |
| `isOther_of_good` | Lemma 3.2: `μ_T(x) ≠ μ_T(y)`, `y ≠ -x` ⇒ `T∖{x,y}` is of type other |
| `mu_formula`, `lagrange_zero`, `hasRep_of_levelSet` | Lemma 3.6 (level set ⇒ representation with anchors `T ∖ L`) |
| `full_structure`, `nonfull_levelSet_le` | Lemma 3.7 (a), (b) |
| `card_good_full`, `card_good_nonfull` | `ν(T) ≥ j(e-j) - j` (full), `ν(T) ≥ e(e-1-λ_j)/2` (non-full), in ordered pairs |
| `double_count` | `Σ_T ν(T) ≤ c C(n, e-2)` |
| `short_bound` | `L_2 ≤ C(n,k)/C(k+2,2)` |
| `r1_core` | Theorem R1, abstract form (three cases) |

`_S16L29ClassCountDP.lean`: `dpRun_correct` (verified subset-sum DP), used for exact class counts.

## 2. Written steps checked

No written step of Theorem R1 was found wrong. Made explicit while formalising:
* full exact members force `α ≠ 0`, `β ≠ 0` (else not exact) — implicit in the survey;
* for a rational centre with an exact member, a short member would force `β = 0`; so the list of
  a rational centre lies in one product class;
* the anchor minimality `j(Φ)` must be taken over `J ⊆ G` (anchors in the domain); the survey's
  definition agrees.
* Difference in the numeric step: I bound the full members by the class count through **one**
  anchor for every `j` (instead of `P_J ≤ P_2`, `j ≥ 2`); at `n = 64` this gives
  `max_j B_j ≤ 0.936 P` (worst `j = 30`) vs the survey's `0.905` (worst `j = 1`).

## 3. F_p transfer (task 2): not reached unconditionally

Lane 18's thresholds (`n = 64`: `p > 708,158,977`) come from a probe computing norms of
all candidate concurrency polynomials; they are not Lean theorems. `r1_core` needs only
`ILBound` (IL_c on `G`, any field), and the `n = 64` arithmetic and construction are
field-independent, so the **only** missing input over `F_p` is IL_3 on `μ_64 ⊂ F_p`. I state
it as lane 18's `ClassifiesTriples ζ 5` (`r1_rate_half_n64_of_classifies`,
`closeCodewords_n64_of_classifies`). An explicit `p` bound would need either a kernel check of
`ClassifiesTriples` for each prime (infeasible: `~10^8` triples per prime and infinitely many
primes) or a formal norm bound for the concurrency resultants in `Z[ζ_64]`. Neither is done.

## 4. Probes

* `scripts/probes/s16_l29_r1numerics.py` → `_out_s16_l29_r1numerics.txt`: exact rationals.
  The survey's bound gives `max_j B_j / P = 0.9046` at `n = 64` and `0.7137` at `n = 128`, matching the survey.
  The formalised one-anchor bound gives `0.9358` (worst `j = 30`) at `n = 64` and
  `0.7293` (worst `j = 62`) at `n = 128`.
* Kernel feasibility: `decide +kernel` on the `n = 64` DP takes about 30 s. The `n = 128`
  analogue (row 62 of `dpRun 128 62 [1..127]`) used more than 28 GB in under 6 minutes, and I
  killed it. Do not retry it on a shared box.

## 5. Open leads (ranked)

1. `n = 128` and larger at rate 1/2. The core needs nothing new. The obstacle is the class
   counts `P(128,64)` and the one-anchor maximum `P_1`. Two routes: a kernel DP with
   `Nat.rec`-friendly arrays or a better reduction, or an analytic proof. For the analytic
   proof, `e` odd gives uniform classes `C(n,e)/n` exactly by the rotation action. A bound
   `P_1 ≤ (1/2 + o(1)) P` with an explicit error suffices.
2. All `n ≥ 64`: the same, plus a general numeric lemma replacing `numeric_n64`.
3. F_p: formalise lane 18's norm bound, or kernel-check `ClassifiesTriples` for one explicit
   prime `p ≡ 1 mod 64` to get a single unconditional `F_p` instance.
