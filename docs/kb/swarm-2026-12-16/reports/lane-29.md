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

### 1.5 `n = 128`, rate 1/2, agreement 65 (radius 63)

`_S16L29R1Rate12N128.lean`, `r1_rate_half_n128_charZero` (char 0, unconditional):

* every list has at most `P(128,64) = C(128,63)/128 =
  184,239,584,937,908,329,739,504,521,356,773,475` codewords;
* the bound is attained by the product class;
* a word with a non-rational centre has at most `0.73·P`;
* so every maximiser is product class.

The class counts come from characters, in `_S16L29ClassCountChar.lean`, because the DP needed
more than 28 GB:

* `cnt_range_odd`, the rotation/uniformity step: for `n = 2^ν` and odd `e`, every class of
  `e`-subsets of `ℤ/n` has exactly `C(n,e)/n` elements.
* `cnt_erase_zero_le`, the anchored classes: `n·#{m-subsets of ℤ/n∖{0}, sum ≡ s}` is at most
  `C(n-1,m) + (n-1)·n·2^(n/2)`. At `n = 128` this is `0.4922 P`, against the exact `0.4922 P`.

How these are proved:

* Orthogonality gives `n·cnt = Σ_j ω^{-js} e_m(ω^{ja})`.
* For `j ≠ 0`, `∏_{a<n}(X+η^a) = (X^d-1)^{n/d}` with `d` even. This uses Vieta,
  `X_pow_sub_one_eq_prod`, and `X ↦ -X`.
* The coefficients of `(X^d-1)^{n/d}` vanish in odd degree, which gives exactness. They are at
  most `2^{n/d}` in absolute value, and dividing by `X+1` costs a factor `n`.

The worst anchor complexity is `j = 62`, with ratio `0.7293`.

Over other fields, `_S16L29FpTransferGen.lean` proves:

* `classifies_of_charP_gen`: `ClassifiesTriples ζ m` holds in every characteristic
  `p > 12^(2^m)`, for `m ≥ 3`;
* `r1_rate_half_n128_of_charP`: R1 at `n = 128` in every characteristic `p > 12^64`;
* `r1_rate_half_n128_zmod_pBig128`: the explicit field `𝔽_p` with `p = 2^136·3^59 + 1`, with a
  Lucas certificate and `ζ = 5^((p-1)/128)`.

All of these are axiom-clean.

### 1.6 Every `n = 2^ν ≥ 64`, rate 1/2, agreement `n/2 + 1` (radius `n/2 - 1`)

`_S16L29R1Rate12Pow2.lean` holds the general result in two forms:

* `r1_rate_half_pow2_charZero` (characteristic 0, unconditional);
* `r1_rate_half_pow2_of_charP` (every field of characteristic `p > 12^(n/2)`, unconditional,
  via `classifies_of_charP_gen` with `m = ν - 1`).

Both hold for all `ν ≥ 6`. Fix such a field with a primitive `n`-th root of unity `ζ`, domain
`μ_n` and code `RS[F, μ_n, n/2]`. Then:

1. every list has at most `P(n) = C(n, n/2 - 1)/n` codewords;
2. the bound is attained by the product class (`attained_pow2`);
3. a word with a non-rational centre has at most `(19/20)·P(n)` codewords;
4. every maximiser has a rational centre.

**Exact range.** The theorems cover every `ν ≥ 6`, which is every `n = 2^ν ≥ 64`.

* `ν = 6` comes from the `n = 64` file. Its constant there is 0.94, which is stronger than
  19/20.
* `ν ≥ 7` comes from `r1_rate_half_pow2_of_ilBound` through the general numeric lemma
  `numeric_gen` in `_S16L29NumericGen.lean`.

`numeric_gen` is proved for `e ≥ 63`, which is `n ≥ 128`. It does not reach `n = 64`, because
there its crude constants fail and the kernel DP counts are needed.

How `numeric_gen` works. Write `E = e` and `P = C(n,e)/n` with `n = 2E + 2`.

* The binomial ratios are exact:
  * `C(n,e-2)·(e+4)(e+3) = C(n,e)·e(e-1)`;
  * `C(n,e+1)·(e+1) = C(n,e)·(e+2)`;
  * `(2e+2)·C(2e+1,e-1) = C(n,e)·e`.
* The anchored-class error `(n-1)·n·2^(n/2)` is at most `C(n,e)/1000` for `e ≥ 63` (`err_le`).
  This uses `4^k ≤ (2k+1)C(2k,k)` and `2000(2k+1)^3 ≤ 2^k` for `k ≥ 64`. It gives
  `Fc ≤ 0.501 P`.
* Then split on the anchor complexity `j`:
  * `2j ≤ e` (`numeric_case1`) closes for `E ≥ 63` because `0.449E ≥ 28`;
  * `2j > e` (`numeric_case2`) uses `b ≥ E(E-1)/2` and the cubic
    `24(E+1)(E+3) ≤ (E-1)(E+4)(0.449E - 2.653)`, which holds for `E ≥ 63`.

`_S16L29R1InTreeBridgeGen.lean` restates the result against the in-tree list definitions, using
a generic domain `domN hζ : Fin n ↪ F`, `i ↦ ζ^i`:

* `closeCodewords_pow2_charZero`: for `ν ≥ 6`, characteristic 0, the list
  `Code.closeCodewords (ReedSolomon.code (domN hζ) (2^(ν-1))) y (2^(ν-1) - 1)` is finite with
  `ncard ≤ C(2^ν, 2^(ν-1) - 1)/2^ν`;
* `closeCodewords_pow2_charZero_attained`: some `y` attains that bound;
* `closeCodewords_pow2_of_charP`: the same bound and attainment in characteristic
  `p > 12^(2^(ν-1))`.

All of them have `#print axioms` `[propext, Classical.choice, Quot.sound]`.
Commits: 29834c00d0 and e4cc48e7ef.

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
  killed it. Do not retry it on a shared box. The character bounds replace it.

## 5. Open leads (ranked)

1. **A lower `F_p` threshold.** The proved threshold `12^(n/2)` is crude. The ℓ2/AM-GM
   refinement gives `46^16` at `n = 64`. Lane 18's computed `7.08e8` needs exact norms and is
   beyond kernel reach.
2. **Other rates at agreement `k + 1`.** `r1_core` is rate-free. Only the numeric step and the
   choice `e` odd (which makes `cnt_range_odd` exact) are rate-1/2-specific. For even `e`, the
   class counts are no longer uniform, so the bound would need the
   `C(n/d, e/d)`-correction terms.
3. **A sharper constant.** The general constant is 19/20. The survey-style bound tends to about
   `1/2 + o(1)` as `n` grows, which suggests the non-rational ratio is at most `0.5 + O(1/e)`.
   A tighter version of `numeric_case1` would show this.
