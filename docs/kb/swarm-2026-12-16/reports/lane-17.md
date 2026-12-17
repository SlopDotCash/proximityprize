STATUS: EXHAUSTED

# Lane 17 — torsion points, vanishing sums, novelty scout

Branch `claude/pp1216-l17-torsion-unlikely-intersections`. No benchmark integer and no
production statement moved. Targets (A), (B), (C) are as open as before this lane.

Evidence labels: **[L]** kernel-checked Lean, **[C]** exact computation with a script in
`scripts/probes/`, **[P]** written argument in this report, **[H]** heuristic, **[T]** already
in tree (file cited; not re-derived here unless said).

## 0. Summary

1. **The primary seed is already in tree, almost completely.** The 2-power Lam–Leung
   structure, its valued form, the tower theorem, the split-pencil classification over `C`,
   the list inverse theorem at agreement `k+1` via torsion points on `(1,1)`-curves, the
   Beukers–Smyth and Aliev–Smyth bounds, the norm ceilings and the characteristic-transfer
   no-gos are all present (Section 1). What the brief calls the new ingredient, the
   torsion-coset classification, is what the in-tree parity descents already are.
2. **New [L], characteristic zero:** `Frontier/_S16L17PsumFiberTorsionCoset.lean` (commit
   `4ed4bef394`). Every power-sum class fibre on `2`-power roots of unity, zero class or
   not, is a single torsion-coset family. This discharges the two named hypotheses of
   `ClassChartBounds.lean` (`ASIsolatedBound`, `CosetFamilyBound`) with isolated constant
   `1`, without Aliev–Smyth. It moves no prize integer.
3. **New [L], every characteristic:** `Frontier/_S16L17OddNewtonAccidentFree.lean` (commit
   `92bc680def`). Two sets without antipodal pairs, of total size at most `2z`, with equal
   odd power sums `p_1, p_3, ..., p_{2z-1}`, are equal, in any field where the odd integers
   below `2z` are nonzero. This is the minimum-distance statement of the folded model. It
   fixes where coincidences special to `F_p` can start; it bounds no list.
4. **New [C]:** two probes (commits `1d4c55e618` and the census commit named in Section 8).
   - Over `C` the fibre size is exactly `C(P, F)` in all 283,372 fibres checked on `mu_16`
     and all fibres with `w <= 5` on `mu_32`.
   - One congruence: the last accident prime sits at 70% to 92% of the Parseval/AM-GM
     ceiling in `log p` on `mu_16`, `mu_32`, `mu_64`. The norm ceiling is essentially sharp.
   - Two and three congruences at the first weight the Lean theorem does not cover: the
     accident primes are determined completely on `mu_64`. They are
     `{193, 257, 449, 577, 641, 769, 1409, 2113, 7937, 65537}` for two congruences (no other
     prime up to the norm ceiling `12^8`) and `{193, 257, 449}` for three.
   - On `mu_128` (two congruences, scanned to `2 * 10^8`, not complete) the bulk follows the
     counting model, but there are accidents at 6,700,417 and 65,456,257, which is about
     10,000 times the counting scale.
5. **Transfer verdict.** For `p >= 2^158` a norm argument can certify absence of accidents
   only at tower level at most 256 (energy at most 5 with one forced prime) and 512 (energy
   at most 5 with two). This reproduces the in-tree ceilings. Safety does not descend from
   a quotient (in-tree K2, K6), so nothing follows for the first-failure brackets at
   `n = 2^30`.
6. **Uniform torsion bounds are vacuous at prize shape, even over `C`.** Aliev–Smyth's
   constant exceeds the trivial count `n^w` at `n = 2^30` for every ambient dimension
   `w >= 2`. Only the curve case (Beukers–Smyth, `22 * Area`) is non-trivial, and there the
   in-tree 2-power results are already sharper.
7. **Novelty scout:** 46 techniques checked by grep (Section 4). Four have no real trace
   in the tree (Tate–Voloch, Ax–Katz, Wendt determinants, sparse identity testing); each
   is killed below by a short argument. No survivor reaches a production statement.

## 1. What the tree already has (brief step 1)

Counts are file counts from `grep -rilE '<term>'` over `docs/` and
`ArkLib/Research/ProximityGap/` on the lane base commit. They are indicative only (the
patterns vary in breadth); the file pointers are the evidence.

| Key term | docs | Lean | Where it is used |
|---|---:|---:|---|
| Lam–Leung | 177 | 181 | `LamLeungTwoPow.lean` (`vanishing_iff_antipodal_coeffs`, `windowed_coeff_congr_invariant`, `full_tower_sparse`), `_AvX_LamLeungTwoPowerAntipodalBalan.lean` |
| Mann / Conway–Jones | 149 / 26 | 43 / 9 | accident ledger G136–G146, `_wfHJ1_SubspaceSUnitCountVacuous.lean` |
| torsion | 68 | 60 | list inverse theorem (`surveys/2026-11-29-list-inverse-theorem.md`), `ClassChartBounds.lean` |
| Laurent | 71 | 9 | mostly Laurent polynomials; Laurent's theorem via Aliev–Smyth in DISPROOF_LOG O51 |
| Beukers–Smyth | 11 | 2 | DISPROOF_LOG O156/O157 (constant-6 law, conjugate-reciprocal test), I012, `quarter-opposite-edge-characters.md` |
| Aliev–Smyth | 6 | 0 | DISPROOF_LOG O51; `ClassChartBounds.lean` names it as a hypothesis |
| vanishing sum | 84 | 40 | as Lam–Leung |
| unlikely intersection / Zilber–Pink | 4 / 6 | 1 / 1 | named in `december-arithmetic-transfer.md` (no lifting argument available) |
| Manin–Mumford | 1 | 0 | list inverse theorem section 4(c) |
| antipodal | 350 | 409 | everywhere |

The specific files the brief names:

- `_OCPieceBHeightNormCeiling.lean`: a height-`H` relation in `Z[zeta_n]` has
  `v_p(N) log p <= phi(n) log H`.
- `_FBGaloisTransversalitySharpCeiling.lean`: the Parseval-sharp form `|N| <= E^{n/4}`; it
  coincides with the CRT threshold of `_G82TransversalityCRTThreshold.lean`, so the Galois
  transversality seam has zero width.
- `_G136AccidentTolerance.lean`, `_G139AccidentQuantizationConsumer.lean`: the rung-2
  "accident" bridge. At the named primes the fourth moment is exact by a recorded scan.
- `_CharPTransferChebotarevObstruction.lean`: bad primes of non-abelian cofactors obey no
  congruence law.
- `surveys/2026-11-28-transfer-{identities,norms,point-counting,wall-verdict}.md`,
  `surveys/2026-11-29-transfer-separating-inputs.md`: the four transfer no-gos (accidental
  pencils exist for `p > n`, e.g. `(n,d,p) = (64,14,193)`, `(32,5,1153)`; a norm certificate needs
  3.4 million primes where an unramified pencil supplies two; point counting sees only
  per-component ratios).
- `docs/research/proximity-gap/swarm-2026-12-16-wild-padic.md` on `origin/main` (parallel
  session): Teichmüller lifts, Stickelberger/Gross–Koblitz, Hurwitz deformation and the
  Carlitz analogue are all recorded dead at the same wall.

## 2. The characteristic-zero model (brief step 2)

### 2.1 Exact cells already in tree

| Cell (`n`, `k`, errors) | Value over `C` | Source |
|---|---|---|
| 16, 8, 5 / 6 / 7 | list 3 / 13 / 715 | `mu16-septic-list-large-characteristic.md`, `thirteen-septics.md` (also `p > 2^84`), list inverse census |
| 32, 16, 9 / 10 | list 3 / at least 4 | `mu32-list-threshold-large-characteristic.md` |
| any `2^nu`, agreement `k+1` | product class is the unique maximum for `n >= 64` at rate 1/2 | Theorem R1 of the list inverse survey |
| three full fibres of degree `d` on `mu_N` | exist iff `3d <= N` and odd part of `d` is 1 or 3 | `dyadic-full-fiber-degree-spectrum.md` |
| cubic benefit bound | holds on quotients up to 32 (rate 1/4), 64 (rate 1/8); open profile `(14,13,13)` on `mu_64` | `surveys/2026-11-29-cubic-benefit-char0.md` |

I did not recompute these. The brief's request for `n = 64` beyond Johnson at rate 1/2 is
not met by anything in tree or by this lane: exhaustive arrangement search is out of reach
(the `mu_16` rate-1/2 cell is the largest exhaustive one).

### 2.2 New: power-sum fibres are one torsion-coset family [L] + [C]

Setting: `zeta` a primitive `2^(m+1)`-th root of unity in a field of characteristic zero,
`k <= m`, `S, S'` finite sets of `2^(m+1)`-th roots of unity.

`Frontier/_S16L17PsumFiberTorsionCoset.lean`, all with axioms
`[propext, Classical.choice, Quot.sound]`:

| Theorem | Statement |
|---|---|
| `window_diff_congr` | equal power sums `p_{2^j}`, `j <= k`, force `1_S - 1_S'` to be constant on exponent classes modulo `2^(m-k)` |
| `mem_diff_coset_transfer` | a point of `S \ S'` drags its whole `mu_{2^(k+1)}`-coset into `S \ S'` |
| `eq_of_no_coset` | two sets with the same window, neither containing a full coset, are equal |
| `asIsolatedBound_two_pow` | `ClassChart.ASIsolatedBound D0 w t (ContainsCoset k) 1` when `2^k <= t` |
| `psumFiber_card_le_two_pow` | every class fibre has at most `2 ^ #(mu_{2^(k+1)}-classes of D0)` members |
| `cosetFamilyBound_two_pow`, `nonzero_fiber_card_le_two_pow` | the O51 decomposition with no hypotheses left |

The proof is one application of the in-tree valued law `windowed_coeff_congr_invariant` to
the difference of two indicator vectors. `psumFiber_card_le_two_pow` extends
`sparse_tower_count` from the zero class to all classes.

Exact count [C] (Part A of the probe): with `2^k <= t < 2^(k+1)`, `P` the number of
`mu_{2^(k+1)}`-cosets on which `S` is full or empty and `F` the number of full ones, the
fibre of `S` has exactly `C(P, F)` members. Checked with zero mismatches on `mu_16` for all
`w` and `t = 1, 2, 3, 4, 7` (24,056 + 64,124 + 64,124 + 65,534 + 65,534 fibres) and on
`mu_32` for `w <= 5`, `t = 1, 2, 3` (178,914 + 242,625 + 242,625 fibres). Largest
nonzero-class fibre on `mu_16` over all `w`: 35 at `t = 1`, 3 at `t = 2, 3`, 1 at `t >= 4`.
At `w = 8`, `t = 3` the law gives at most 2, which is the value the O51 probe found in
`F_257`.

Reading: for the power-sum chart (monomial and bounded-degree centres) the
characteristic-zero model has **no** isolated torsion points. The Aliev–Smyth input that
O51 planned to import is not needed, and its constant would have been useless (Section 5).

### 2.3 Are characteristic-zero thresholds governed by torsion cosets alone?

No, outside the power-sum chart. From in-tree data, read through the torsion dictionary:

- A positive-dimensional torsion coset in a bad variety is a multiplicative condition on
  the sites: a prescribed product, or a union of full cosets. The product class and the
  reserved-fibre lists are of this kind.
- Rational centres of type `(2,2)` add additive conditions on quotient labels. Over `C`
  these reduce to antipodal exchanges one level down, again coset structure.
- Isolated torsion points occur and win in some cells. The extremal three-head MCA
  configuration is the cubic pencil on `mu_16` (36 triples, two Galois classes) and its
  power pullbacks. The eleven primitive two-full classes on `mu_64` are Galois descents,
  not pullbacks. At `k = 2` the best known lists (10 on `mu_16`, 22 on `mu_32` at agreement
  `k+2`) have no coset structure.
- Configurations with a partial fibre carry non-torsion parameters (extra roots off the
  grid that are unimodular but not roots of unity; cubic-benefit survey item 7). The bad
  variety is then a projection, and Laurent's theorem applies only after an elimination
  that destroys the low degree.

So the honest statement is: torsion cosets give every known construction that scales with
`n`; isolated torsion points at levels 8 and 16 give the extremal few-head configurations;
and no theorem says an over-budget configuration must be one or the other. That last
statement is Conjecture S / Step A of `grand-challenge-theory.md`, unchanged.

## 3. Transfer to `F_p` (brief step 3)

### 3.1 One congruence: exact accident primes [C]

System: `p_1(S) = p_1(S')` for two sets of `n`-th roots of unity with
`|S \ S'| = |S' \ S| <= v`. A prime `p = 1 mod n` has an accident iff `p | N(beta_d)` for a
nonzero folded vector `d in {-2..2}^{n/2}` with even `l1`-norm at most `2v`. Part B
enumerates every such vector up to rotation and sign, computes the norm exactly and factors
it. Cross-checked against brute force in `F_p` on `mu_16` (10 accident primes and 12
accident-free primes, all agree).

One forced prime:

| `n` | `v` | accident primes | last accident prime `P*` | ceiling `(4v)^{n/4}` | `log P* / log ceiling` |
|---:|---:|---:|---:|---:|---:|
| 16 | 2 | 5 | 337 | 4,096 | 0.700 |
| 16 | 4 | 101 | 15,761 | 65,536 | 0.872 |
| 16 | 8 | 274 | 205,553 | 1,048,576 | 0.882 |
| 32 | 2 | 36 | 194,977 | 16,777,216 | 0.732 |
| 32 | 3 | 1,009 | 14,394,433 | 429,981,696 | 0.829 |
| 64 | 2 | 187 | 76,293,591,169 | 2^48 | 0.753 |

Reading. Accidents persist up to the norm ceiling within a factor 0.7 to 0.92 in the
exponent. For four-term sums (`v = 2`) `log2 P*` is 8.4, 17.6, 36.2 at `n = 16, 32, 64`,
about `0.56 n`. The norm ceiling cannot be improved for single-congruence systems, and at
`n = 2^30` such accidents should exist at primes far beyond `2^256` [H, extrapolation]. A
statement quantified over every prime of the sponsor range cannot assume even four-term
accident-freeness.

### 3.2 Several congruences: where accidents can start [L], and where they stop [C]

System: `beta_d(x^j) = 0` in `F_p` for `j = 1, 3, ..., 2z - 1` (`z` forced primes), `d` a
nonzero folded vector with entries in `{-2..2}` and `l1`-norm `sigma`.

**Start of the band [L].** `Frontier/_S16L17OddNewtonAccidentFree.lean`, axioms
`[propext, Classical.choice, Quot.sound]`, any field `K`:

| Theorem | Statement |
|---|---|
| `newton_multiset` | Newton's identity for a multiset in a field |
| `esymm_odd_eq_zero` | vanishing odd power sums up to `m` force vanishing odd elementary symmetric functions up to `m`, if the odd integers up to `m` are nonzero in `K` |
| `map_neg_eq_self` | a multiset of at most `2z` elements with vanishing odd power sums up to `2z - 1` equals its negative |
| `eq_zero_of_no_antipodal` | if it also has no antipodal pair, it is empty |
| `finset_eq_of_odd_psum_eq` | two sets without antipodal pairs, `|A| + |B| <= 2z`, equal odd power sums up to `2z - 1`, are equal |

So no accident has `sigma <= 2z`, at any level `n` and any prime `p > 2z`. No norm bound and
no hypothesis on the order of the roots are involved. This is Newton's identities applied
to the odd part; it doubles the Vandermonde bound of `BCHVarietyRigidity.lean` for vectors
with entries `0, +-1`. It is the minimum distance of the folded code, the analogue of the
unique-decoding radius. Every pair of distinct list members already lies beyond it, so it
says nothing about list sizes.

**First uncovered weight [C].** `scripts/probes/s16_l17_odd_window_census.py` scans weight
`sigma = 2z + 2` over every prime `p = 1 mod n` up to a bound. An accident forces
`p^z <= (2 sigma)^{n/4}`, so a scan to `(2 sigma)^{n/(4z)}` is complete.

| `n` | `z` | `sigma` | primes scanned | complete? | accident primes | counting scale | norm ceiling |
|---:|---:|---:|---:|---|---|---:|---:|
| 16 | 2 | 6 | 3 | yes | 17 | 25 | 144 |
| 32 | 2 | 6 | 150 | yes | 97, 193, 257 | 177 | 20,736 |
| 32 | 3 | 8 | 15 | yes | 97 | 72 | 1,625 |
| 64 | 2 | 6 | 713,550 | yes | 193, 257, 449, 577, 641, 769, 1409, 2113, 7937, 65537 | 1,109 | 429,981,696 |
| 64 | 3 | 8 | 6,034 | yes | 193, 257, 449 | 420 | 2,642,245 |
| 128 | 2 | 6 | 173,146 | no, to `2 * 10^8` | 26 primes; the last five are 131969, 264961, 6700417, 65456257 after 65537 | 6,588 | `1.8 * 10^17` |
| 128 | 3 | 8 | 1,223 | no, to `10^6` | 257, 641, 769, 1153, 1409, 3457 | 2,259 | `7.0 * 10^12` |

"Counting scale" is the prime at which one accident orbit is expected if each
configuration is hit with probability `p^{-z}`. The first probe (Part B2) also runs every
even weight on `mu_16` for `z = 2`: the accident primes are exactly 17, 97, 113, against a
norm ceiling of 1,024.

Reading.

- In bulk the counts follow the counting model (the output file lists observed against
  expected by range). On `mu_64` there is no accident at all between 65,537 and the norm
  ceiling `4.3 * 10^8`: 711,000 primes, complete.
- The last accident prime is not controlled by the counting scale when `z = 2`. The model
  itself predicts a heavy tail: the expected number of accident primes above `X` falls only
  like `1 / (X log X)`. For `z = 1` the same sum diverges, which is why Section 3.1 sees
  accidents up to the ceiling. For `z >= 3` the tail is thin.
- Two outliers have an arithmetic cause. `65537` and `6700417` divide Fermat numbers, so
  `2` lies in `mu_32`, respectively `mu_64`, and the accident vector is a relation among
  powers of two (norms `2^4 * 65537^4` and `(2 * 641 * 6700417)^2`). The tree already
  records that sparse primes behave differently (`dyadic-prime-norm-periods.md`).
- The accident at `65456257` on `mu_128` is unexplained. Its vector is
  `1 + x^23 - x^25 + x^29 - x^37 + x^54`, of norm exactly `8 p^2`, and `mu_128` has no
  element of small rational height there. Under the counting model an accident that high
  has probability about `10^-3`. One event; I draw no conclusion beyond "the tail is not
  thinner than the model".
- With three congruences no outlier appears: on `mu_128` the last accident prime up to
  `10^6` is 3,457, and 65,537 is not an accident prime.

### 3.3 What a prime `p >= 2^158` provably excludes [P, arithmetic in Part C]

A nonzero `beta in Z[zeta_n]` of coefficient energy `E` lying in `z` primes above `p` forces
`p^z <= E^{n/4}` (in-tree, Parseval plus AM-GM). Largest energy with no accident:

| level `n` | `p >= 2^158`, `z = 1` | `z = 2` | `z = 4` | `p >= 2^255`, `z = 1` | `z = 2` |
|---:|---:|---:|---:|---:|---:|
| 64 | 939 | 881,743 | `< 2^40` | 62,757 | `< 2^32` |
| 128 | 30 | 939 | 881,743 | 250 | 62,757 |
| 256 | 5 | 30 | 939 | 15 | 250 |
| 512 | 2 | 5 | 30 | 3 | 15 |
| 1024 | 1 | 2 | 5 | 1 | 3 |
| 2048 | 1 | 1 | 2 | 1 | 1 |

At `n = 2^30` energy 4 needs `z >= 3,397,918` forced primes at `p ~ 2^158` (2,105,377 at
`2^255`). This is the in-tree figure of 3.4 million.

Combined with Section 3.2, the open band for a vector of weight `sigma` at production size
is

```
   (counting, heuristic)   sigma * log2(n / sigma) / log2(p)   <~   z   <   sigma / 2   (proved)
```

unless `z` is so large that the norm descent of `grand-challenge-theory.md` section 5.2
applies (`z > (n/4) log2(2n) / log2(p)`, about `0.049 n` at `p ~ 2^158`). At `n = 2^30`,
`p ~ 2^158` the two ends differ by a factor of about 3 in `z` at `sigma = 100` and about 7
at `sigma = 10^6` [H, binomial count against `p^z`]. That
band is where list decoding beyond the unique radius lives; this lane proves nothing
inside it.

### 3.4 Consequence for the brackets at `n = 2^30`

None.

- Attacks (upper ends) are characteristic-free quotient constructions. They need no
  transfer beyond distinctness of small elements.
- Floors need every over-budget configuration excluded. A classification at tower level
  at most 256 or 512 says nothing about configurations that are not pullbacks, and safety
  does not descend or ascend along the tower (`FiberReverseRatio.lean`, no-go K2, K6).
- The power-sum theorem of Section 2.2 transfers to `F_p` exactly in the in-tree norm band
  (`LowDegreeCenterListRigidity`, `grand-challenge-theory.md` section 5.2: windows of `r`
  consecutive exponents with `r/n > log2(2n) / (2 log2 p)`). Below that band the tree says
  nothing is known even for monomial centres, and this lane does not change that.

The new ingredient hoped for in the brief, the classification rather than the norm bound,
does not help: the classification is a characteristic-zero statement produced by the
Galois action `zeta -> zeta^k`, and modulo `p` the only formal transport is
`P_g <-> P_{g^{-1}}` (transfer-norms survey, Lemma 5).

## 4. Novelty scout

Grep evidence: number of files matching (case-insensitive regex) in `docs/` and in
`ArkLib/Research/ProximityGap/`. Verdicts marked "in tree" rely on the cited file or no-go
item and were not re-derived. Targets: A = MCA, B = lists, C = Paley/BGK core.

| # | Technique | Target | docs / Lean | In-tree status or kill | Verdict |
|---:|---|---|---|---|---|
| 1 | Laurent / torsion cosets in fixed dimension | A, B | 71 / 9 | used in list inverse theorem; Section 5 here | dead above curves |
| 2 | Beukers–Smyth for curves | B | 11 / 2 | O156: 22 against proved 5, computed 3 | in tree, sharper there |
| 3 | Aliev–Smyth in higher dimension | A, B | 6 / 0 | constant exceeds `n^w`; Section 5; hypothesis now discharged by Section 2.2 | dead |
| 4 | Lam–Leung valued law, all classes | B | 177 / 181 | this lane, Section 2.2 | **done [L]**, char 0 only |
| 5 | Mann / Conway–Jones minimal relations | C | 149 / 43 | accident ledger G136–G146 | in tree |
| 6 | Slice rank / Croot–Lev–Pach | B | 37 / 7 | `_wf2NG_partition_rank_vacuous.lean`, `_wfS10_analytic_rank_reencoding.lean` | in tree, vacuous |
| 7 | Entropy / Shearer | B | 8 / 1 | no-go G9: vacuous once blocks have size at least `k` | dead |
| 8 | Weak partition connectivity / reduced intersection matrices | B | 38 / 6 | no-go H1, H2: the generic certificate vanishes on `mu_n`; corank linear in `n` | dead |
| 9 | Delsarte LP | B | 41 / 9 | `DelsarteLPNoGo.lean`; no-go G10 | dead |
| 10 | Sum-of-squares certificates | B, C | 20 / 13 | `_wf5A2_sos_blindness.lean`, `_A1SOSLadderN16.lean` | in tree |
| 11 | Ax–Katz / Chevalley–Warning | C | 1 / 0 (brief only) | after `x = y^{(p-1)/n}` the degree is `(p-1)/n ~ 2^128` against at most 12 variables; divisibility exponent `ceil(m n/(p-1)) - 1 = 0` [P] | dead |
| 12 | Mason–Stothers / function-field abc | A | 9 / 3 | holds in `F_p` where the bound fails (theory note section 8) | dead |
| 13 | Cyclotomic numbers / Fermat curves / Jacobi sums | C | 50 / 46 | Weil error `sqrt p` per character against main term `n^2/p`; wild-padic log seed (b) | dead |
| 14 | `Lambda(p)` sets | C | 9 / 2 | `_LambdaQRudinEndToEnd.lean` | in tree |
| 15 | Burgess amplification | C | 121 / 57 | many notes; `_AmplificationGainOne.lean` | in tree |
| 16 | Tate–Voloch `p`-adic distance | A, B | 0 / 0 | every point of `V(F_p-bar)` is the reduction of a prime-to-`p` torsion point, so no separation uniform in the order exists; the content is the bound on the order, which is the wall [P] | dead |
| 17 | Pila–Zannier / o-minimal counting | A, B | 26 / 3 | needs Galois orbits; modulo `p` the orbit is `{+-1}` | dead |
| 18 | Mahler measure / equidistribution of torsion | C | 20 / 14 | `_wfS3_badprime_density_finite.lean`, `_wfTT10_mahler_lehmer_house_kb.lean` | in tree |
| 19 | S-unit equations / subspace theorem | A | 16 / 4 | `_wfHJ1_SubspaceSUnitCountVacuous.lean`; cubic-benefit item 7 (S-unit rigidity false) | dead |
| 20 | Uncertainty principle on `Z/2^s` (Meshulam) | B | 24 / 31 | `UncertaintyTwoPowerBounds.lean` | in tree |
| 21 | Chebotarev minors of the Fourier matrix | B | 35 / 40 | `_ChebotarevValuationModP.lean`, `UncertaintyCapacitySidePrime.lean` | in tree |
| 22 | Stickelberger / Gross–Koblitz | C | 80 / 58 | `_GrossKoblitzPhaseNoGo.lean`; wild-padic log | dead |
| 23 | Hrushovski / Frobenius difference equations | A, B | 2 / 0 (named) | a characteristic-zero Galois argument (`omega -> omega^q`); same failure as #17 [P] | dead |
| 24 | Teichmüller / Hensel lifting | A | 75 / 46 | wild-padic log seed (a): accidents are non-flat points, depth 1 | dead |
| 25 | Combinatorial Nullstellensatz / Alon–Füredi | B | 2 / 1 | gives the Schwartz–Zippel count `d n^{w-1}` on the grid `mu_n^w`, which is the trivial bound here [P] | dead |
| 26 | Szemerédi–Trotter / incidences | B | 15 / 7 | `affine-list-incidences.md` | in tree |
| 27 | Elekes–Szabó | C | 9 / 2 | `_EnergyFreqBlind.lean`, `_A9KelleyMekaPFRNoGo.lean` | in tree |
| 28 | Hypergraph containers | B | 2 / 1 | `_A8ContainerTransferenceNoGo.lean` | dead |
| 29 | Flag algebras | B | 3 / 0 | named only; uses overlap statistics, capped at Johnson (filter row 1) | dead |
| 30 | Tropical / BKK root counts | A | 34 / 16 | `mca-toric-graph.md` | in tree |
| 31 | Iwasawa tower | C | 21 / 10 | no-go K8 | dead |
| 32 | Wendt-type determinants | C | 0 / 0 | the accident integer of a few-term sum at level `n` is a resultant of Wendt type, a product of norms of few-term cyclotomic integers; Section 3.1 computes exactly these. What I recall of that literature is growth rates and congruence conditions on prime factors, not absence of a given large prime (from memory, not checked) [P] | dead; pointer only |
| 33 | Prouhet–Tarry–Escott in `mu_n` | B | 3 / 2 | this is Step B (equal power sums of supports); Section 3.2 has the Lean start of the band and an exact census at the first open weight | same wall |
| 34 | Dobrowolski / Lehmer / house | C | 20 / 9 | `_H1MahlerHouseDominantConjugate.lean` | in tree |
| 35 | Stepanov / Heath-Brown–Konyagin | C | 110 / 66 | lane 07 | in tree |
| 36 | Bourgain–Gamburd–Sarnak | C | 26 / 7 | `_AttackMarkoffCouplingNoGo.lean` | dead |
| 37 | Corvaja–Zannier | A | 34 / 5 | transfer point-counting survey: constant needed 27/32, forced at least 27/16 | dead |
| 38 | Sparse polynomial identity testing on roots of unity | B | 1 / 0 | a `t`-sparse polynomial vanishing on `t` consecutive powers is zero: the Vandermonde bound, in tree as `bch_support_ge`; Section 3.2 doubles it for `0, +-1` vectors and that is all it gives | dead beyond the minimum distance |
| 39 | Descartes / fewnomial bounds | B | 18 / 3 | `_SparseRootCheck.lean` | in tree |
| 40 | Gowers norms | C | 63 / 46 | `cubic-trace.md` and others | in tree |
| 41 | Matroid / rigidity | A | 26 / 7 | `syndrome-flat-list-profile.md` | in tree |
| 42 | Schur functions / `n`-cores | B | 52 / 61 | `HOMDSSmoothObstruction.lean` | in tree |
| 43 | Lattice reduction (LLL, ellipsoid) | A | 26 / 17 | `mu128-unit-ellipsoid-transfer.md`: works at order 128, fails by Minkowski from 256 | in tree |
| 44 | Zilber–Pink (effective) | A | 6 / 1 | `december-arithmetic-transfer.md`: no lifting argument | dead |
| 45 | Subspace designs / subspace-evasive sets | B | 33 / 1 | `frontier.md`; folded codes do not transfer (no-go J6) | dead |
| 46 | Collaborative decoding of interleaved RS | A | 9 / 10 | named in no-go map S5; `_FBGrandLDBox.lean` | open in tree, not attacked here |

Attacked in depth: #4 (Lean and probe, Section 2.2); the accident problem behind #32, #33
and #38 (Lean theorem and two censuses, Sections 3.1 and 3.2); the quantitative test of
#1 and #3 (Section 5).

## 5. Refuted routes, with the obstruction

1. **"The torsion count is bounded independently of `n`, so the bad count is bounded
   independently of the field."** True for a fixed variety in a fixed torus. Every
   prize-shaped system lives in a torus of dimension proportional to `n`. Aliev–Smyth
   Theorem 1.1 (statement read in arXiv:0704.1747; proof not checked) gives
   `c_1(w) d^{c_2(w)}` with `c_1(w) = w^{(3/2)(2+w) 5^w}`. Then `c_1(2) = 2^150`,
   `c_1(3) > 2^1485`, `c_1(8) > 2^{17,000,000}`, against the trivial `n^w = 2^{30 w}`. The
   bound is weaker than the trivial count for every `w >= 2` at `n = 2^30`. Only curves
   (Beukers–Smyth) are non-trivial, for degree below `n/11`.
2. **"Solutions modulo `p` lift to torsion solutions or are accidents, and accidents are
   rare at `p >= 2^158`."** For one congruence, accidents exist up to the norm ceiling
   (Section 3.1). With several congruences the bulk follows counting, but counting is not
   a proof, the last accident prime has a heavy tail at `z = 2`, and primes for which a
   small integer lies in `mu_n` produce accidents of their own (Section 3.2). No identity
   or norm argument sees the difference (in-tree verdict; exact numbers here).
3. **Importing Aliev–Smyth for the class-chart programme (O51).** Unnecessary in
   characteristic zero (constant 1 by Lam–Leung, Section 2.2) and unusable in `F_p`.
4. **Tate–Voloch, Hrushovski, Pila–Zannier.** Each needs either a separation uniform in
   the torsion order or a large Galois orbit. Both fail modulo `p`.
5. **Ax–Katz, Chevalley–Warning.** The substituted degree `(p-1)/n` exceeds the number of
   variables by a factor of about `2^125`.

## 6. Open leads, ranked by my estimate

1. **The accident band of the folded model** (low probability, well posed). Prove that a
   nonzero vector of weight `sigma` with entries in `{-2..2}` cannot vanish at `z`
   consecutive odd frequencies of `mu_n` in `F_p` for some `z < sigma / 2`, with a
   threshold that does not grow with `n`. Section 3.2 gives the proved end (`z >= sigma/2`),
   the complete list of exceptions at `sigma = 2z + 2` on `mu_64`, and two warnings any
   statement must respect: primes dividing Fermat numbers, and the heavy tail at `z = 2`.
   At weight `2z + 2` a solution is a polynomial `A(W^2) + c W^{2z+1}` that splits
   completely over `mu_n`, i.e. a pencil with two totally split fibres, so this is the
   in-tree transfer wall in its smallest instance.
2. **Explain `65456257`.** Decide whether the `mu_128` accident with norm `8 p^2` belongs to
   a family (for example an ideal-class or unit phenomenon in `Q(zeta_128)`) or is chance.
   Cheap next step: complete the `z = 3` census on `mu_128` and extend `z = 2` past
   `2 * 10^8`.
3. **Exact count in Lean** (certain, small value). Upgrade `psumFiber_card_le_two_pow` to
   the equality `C(P, F)` checked by the probe.
4. **Collaborative decoding against the MCA rank criterion** (unknown). Scout row 46, the
   one item the no-go map still lists as unexamined. Not a torsion topic; not attacked.

## 7. External statements used

| Source | What was used | Checked? |
|---|---|---|
| Aliev–Smyth, arXiv:0704.1747, Theorem 1.1 | the constants `c_1`, `c_2` | statement read; proof not checked |
| Beukers–Smyth, `22 * Area` | comparison only | quoted from the in-tree log, not checked |
| Laurent's theorem; Mann; Conway–Jones; Tate–Voloch; Hrushovski; Meshulam | context | quoted from memory, unverified |
| Lam–Leung for `2`-powers | the Lean theorem depends on it | in-tree Lean proof (`LamLeungTwoPow.lean`) |

## 8. Reproduce

```
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/_S16L17PsumFiberTorsionCoset.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/_S16L17OddNewtonAccidentFree.lean
python3 scripts/probes/s16_l17_psum_fibre_accidents.py   # about 1 minute, pure Python
python3 scripts/probes/s16_l17_odd_window_census.py      # needs numpy; about 30 minutes on 6 cores
```

Recorded outputs: `scripts/probes/_out_s16_l17_psum_fibre_accidents.txt`,
`scripts/probes/_out_s16_l17_odd_window_census.txt`.

Commits on `claude/pp1216-l17-torsion-unlikely-intersections`: `4ed4bef394` (Lean,
characteristic zero), `1d4c55e618` (first probe), `92bc680def` (Lean, odd Newton), and the
census and report commits that follow.

`./scripts/lake-locked.sh build` of both new modules completed (6385 jobs). No existing file
was modified.
