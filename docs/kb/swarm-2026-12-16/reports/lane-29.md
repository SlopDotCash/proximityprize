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

## 3. F_p transfer (task 2): proved for characteristic > 12^32; explicit F_p instance

`ArkLib/Research/ProximityGap/Frontier/_S16L29FpTransfer.lean` (all unconditional, axioms
`[propext, Classical.choice, Quot.sound]`, no `native_decide`):

* `classifies_of_charP`: every field of characteristic `p > 12^32 = 34,182,189,187,166,852,111,
  368,841,966,125,056` with a primitive 64-th root of unity `ζ` satisfies lane 18's
  `ClassifiesTriples ζ 5` (hence IL_3 on `μ_64`). This uses the resultant/norm argument.
  1. Over ℤ, `Res(X^32+1, f_e) = (X^32+1)P + f_e Q`, so a root in characteristic `p` gives
     `p | Res`.
  2. Over ℂ, `Res = ∏_{β^32=-1} f_e(β)` and `|f_e(β)| ≤ 12`, so `|Res| ≤ 12^32 < p`.
  3. Hence `Res = 0`: some primitive 64-th root `β ∈ ℂ` is a root, and lane 18's char-0 engine
     classifies `e`.
* `r1_rate_half_n64_of_charP`, `closeCodewords_n64_of_charP`: Theorem R1 at `n = 64`, rate 1/2,
  agreement 33 (radius 31) over any such field. Every list is at most
  `C(64,31)/64 = 27,767,032,438,524,099`, the bound is attained, and non-rational centres get
  at most 0.94 of it.
* `closeCodewords_n64_zmod_pBig`: the explicit instance `ZMod p`, `p = 2^99·3^10 + 1 =
  37,426,750,146,438,358,964,489,413,787,123,713`. Primality is `pBig_prime`, a Lucas
  certificate with witness 5. The ζ is `5^((p-1)/64)`. Both are checked by `decide +kernel` on
  a fuel-bounded binary powmod (`bpow`, proved correct in `bpow_spec`) and take about 13 s.

The proved threshold `12^32 ≈ 3.4e34` is much larger than lane 18's computed `708,158,977`.
Reaching lane 18's exact thresholds in Lean would need one of two things:

* lane 18's ℓ2/AM-GM refinement, `46^16 ≈ 4e26`, which is still far off;
* per-prime enumeration of the twelve-term determinants. `ClassifiesTriples` quantifies over
  `64^6 ≈ 6.9e10` exponent 6-tuples, or about `1e9` after the rotation normalisation. The
  `n = 64` subset DP (about `1e5` bignum operations) already takes about 30 s in the kernel,
  so this enumeration is out of reach.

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
3. F_p, lower threshold: formalise the `Σ c_j^2` refinement (AM-GM over the 32 conjugates,
   which gives `46^16`). Lane 18's `7.08e8` needs exact norms and is out of kernel reach.
