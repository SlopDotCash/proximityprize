# Referee report: LIST, rate 1/16 (P1 and P2)

Status: FINAL (all checks listed below were run; Lean was not run, per instructions).

Reference checkout: origin/main at 622f3c924 (commit 622f3c924).
All repository paths below are relative to that checkout. My own scripts and logs are in
scripts/probes/audits_2026_11_28/l16/ (subfolder `mine/`; repository probes copied to `probes/` and run from there, so nothing was written into the checkout).

Cells under audit (docs/research/proximity-gap/full-prize-review.md, table at line 17):

| Cell | Table interval |
|---|---|
| LIST 1/16, P1 (B = 2^30) | 819,801,883 – 989,855,734 |
| LIST 1/16, P2 (B = 2^31) | 819,801,883 – 989,855,741 |

Parameters (recomputed with exact integers): n = 2^30, k = 2^26 = 67,108,864, d = k-1, h = n/128 = 2^23.
P1 = 2^30(2^128+192)+1 = 365375409332725729550921208179070755120141565953, floor(P1/2^128) = 2^30.
P2 = 2^30(2*2^128+13)+1 = 730750818665451459101842416358141509841924915201, floor(P2/2^128) = 2^31.
Both literals agree with `_PrizeShapePrimeP30.lean` / `_PrizeShapePrimeP30Second.lean`.

## Summary

| Cell / side | Claimed | Kernel-checked end to end | Written proofs, no gap found | Verdict |
|---|---:|---:|---:|---|
| P1 Lo | 819,801,883 | 805,306,371 | 819,801,883 | written, no gap found; all finite arithmetic independently re-derived |
| P2 Lo | 819,801,883 | 805,306,403 | 819,801,883 | same |
| P1 Hi | 989,855,734 | 989,855,745 | 989,855,734 only together with an exact C++ census not rerun here; 989,855,745 without it | construction sound; count is [C] |
| P2 Hi | 989,855,741 | 989,855,745 | 989,855,741 only together with the same census; 989,855,745 without it | construction sound; count is [C] |

ERRORS: none found. No false step and no counterexample was found in any link of the four chains.

## 1. Lower endpoint, both fields: Lo = 819,801,883

Claim: for t = ceil(473n/2000) = 253,939,942 (n - t = 819,801,882), every received word, every positive
width, every injective length-n grid over a field of characteristic P1 or P2, has at most n codewords with
at least t agreements. Since n <= B1 = n and n <= B2 = 2n, both fields are safe through 819,801,882.

Primary source: docs/research/proximity-gap/sixteenth-list-factor-contact-orders.md (added in commit 622f3c924).
No Lean theorem states this bound (no occurrence of 819801882/819,801,882 in any .lean file).

### Chain

| # | Link | Type | Where |
|---|---|---|---|
| L1 | Interleaved list <= scalar list over an extension of the same characteristic | [W], standard; [L] available | quotient-jets note, first paragraph. The cited Lean file `Frontier/ListScalarExtension.lean` (`lambda_le`) only proves monotonicity under a field embedding of a scalar code. The interleaved-to-scalar step itself is `Lambda_interleaved_le_ratFunc` in `ArkLib/Data/CodingTheory/ReedSolomon/Interleaved/AgreementBounds.lean`, which the note does not cite; its import closure has no sorry. Citation mismatch only. |
| L2 | Jet-vanishing primary interpolant: weight < P = 9t, V-degree <= 4, local order 9; exists since N(9t,4) > n C(9,4) | [W]+[C] | sixteenth-list-quotient-jets.md ("The local quotient"); factor-contact note paragraph 2 |
| L3 | Local contact rank C(r,h) = (h+1)r(r+1)/2 - sum_b (2b+1-r)_+(b+h+1-r)_+ | [W]+[C] | sixteenth-list-quotient-jets.md; implemented as `local` (probe_sixteenth_list_quotient_jets.py) and `rank` (probe_sixteenth_list_adaptive_quotient.py) |
| L4 | Grouping: factors free of V hold <= b words (b = floor((P-1)/(d-1)) = 34); at most 4-v small positive-derivative factors, each < L = floor(n/13); hence at most (4-v)L + b words outside the large groups | [W] | sixteenth-list-joint-quotient.md, factor-contact note |
| L5 | Contact-order facts: o_x additive; o_x <= floor(D/d) + v (no factor X - x); ord_x g_V(X,f,f') >= o_x - 1, so sum over the t chosen hits of o_x <= t + D - d + 1 for every word with g_V(X,f,f') != 0; at most b^2 words per group on g_V = 0 | [W] | sixteenth-list-quotient-jets.md ("Bounding the mean contact order") |
| L6 | Site-adapted secondary interpolant: q_x = max(0, r - lambda o_x), r = 3000; local cost C(q,h) - C(q-o,h-v); quotient by multiples of g of dimension N(w-D,h-v); Markov count of eligible words; mixed resultant Y-degree <= v floor((w-1)/d) + hb; smooth lower bound S(w,h) and concavity in D; 256 intervals per v in {2,3,4} | [W]+[C] | factor-contact note; sixteenth-list-joint-quotient.md ("Finite quotient comparisons"); scripts/probes/probe_sixteenth_factor_contact_orders.py |
| L7 | v = 2, 4(d-1) <= D <= 6d-2: contacts of the V^2 coefficient, three-slope bound, rational dual certificates, uniform secondary order 6000 | [W]+[C] | eighth-list-quadratic-coefficient-contacts.md; `middle_weights` in scripts/probes/probe_eighth_quadratic_coefficient_contacts.py with COEFFICIENT_ROWS from the factor-contact probe |
| L8 | v = 2,3 with D < 4(d-1) (total degree <= 3): normalized differential-curve count 2Bv - v^2 + B + d(4Bv-2B-2v^2) + v(n-d)/(t-d) | [W] | first-order-normalized-curve.md; families from first-order-integral-families.md ("Entire families") |
| L9 | v = 1: local intersection inequality I_x >= 2j o_x - j(j+1) - 1, Sylvester X-degree bound, uniform secondary order 3000 excludes D >= 8d-1; then total degree <= 7 and at most max(7+12d, (n-d)/(t-d)) words | [W]+[C] | linear-contact-quotient.md; `linear` in scripts/probes/probe_joint_list_contact_boards.py |
| L10 | Final budget sums | [C] | factor-contact probe `verify()` |

### Verdicts

- L1: correct (basis expansion over F_{p^m}, or the RatFunc packing; characteristic unchanged; the proof never uses finiteness of the field).
- L2: reconstructed. Q(x+u, y+uz, z+uw) = 0 mod u^r as a polynomial in (u,z,w) implies ord_x Q(X,f,f') >= r for every f through (x,y), because f(x+u) = y + u z_f(u) and f'(x+u) = z_f + u z_f'. Weight < 9t bounds deg Q(X,f,f'). Independent recomputation: N(9t,4) - n C(9,4) = 955,634,435 > 0, C(9,4) = 165.
- L3: the block decomposition (b = i+j, a = j+k; consecutive k; binomial rank min(|K|, r-b), valid in every characteristic by remark R3) is correct. Checked by exact Gaussian elimination of the actual local image span for all r <= 10, h <= 7 (`mine/check_rank.py`: 0 mismatches), and the note's formula, `local`, `rank` and my own O(r) routine agree for r up to 10,000 and h up to 6,000.
- L4: correct. b = 34 also bounds the Y-degree of every factor.
- L5: correct. Order bound: the block (j, j+k) of a nonzero coefficient of (Y-y)^j V^k in g(x,Y,V) has at most v+1 columns separated by the first v+1 binomial rows. Derivative bound: (g_V)_loc = u^{-1} d/dw (g_loc). The bound sum o_x <= t + D - d + 1 actually holds for every retained word, not only on average (see remark R1). Brute-force test of the order bound and of the quotient dimension (next item) on 1,620 random small cases: 0 failures (`mine/local_quotient_test.py`).
- L6: reconstructed. Kernel of multiplication by g_loc = u^o * (unit not divisible by u) on local images is exactly order >= q - o (k[u,z,w] is a UFD, u prime), so the image of multiples of g mod u^q has dimension C(q-o,h-v), and the condition costs C(q,h) - C(q-o,h-v). Multiples of g in the source are exactly g times the source of weight < w-D, V-degree <= h-v (weighted degree is additive). A solution outside them is coprime to some large irreducible factor g_j; every eligible word of group j is then a root in Y of Res_V(H, g_j) != 0, whose Y-degree is at most v floor((w-1)/d) + hb (Sylvester). The row identity sum_j (z-jd)_+ = (z^2+dz)/(2d) + (d/2)u(1-u) is correct; the D^2 coefficient vlambda^2 - (h-v+1)(2lambda+1) over 2d is correct. Independent exact re-implementation (`mine/indep_lower.py`, own rank and monomial routines, the note's boards used only as candidate parameters) reproduces the three least surpluses exactly: 1,070,816,294,126 (v=2), 6,614,665,992,695 (v=3), 5,219,311,400,734 (v=4); every piece passes the eligibility, w - D >= h(d-1) and curvature checks; 2,304 additional spot checks with exact monomial counts at piece endpoints and midpoints are all positive.
- L7: reconstructed (bound (1) via invertible binomial rows on the <= 3 columns; phi_j; Hasse derivatives along f; second-moment bounds (3) including the three-slope term; slopes at o <= 1 from g(x,y,z) (degree <= 2) or the u-coefficient g_X + z g_Y (degree <= 3, w-free because g_V(x,y,z) = 0); M_0 = L - 2b^2). The dual bias is a maximum over integer o and real p of a concave quadratic in p; my own implementation of that maximum, with the stored dual rows, reproduces the least surplus 5,166,568,239,981 exactly (`mine/indep_lower2.py`). Monotone increments of C(., h-2) at r = 6000 checked for every cap used.
- L8: reviewed as a referee (plane Bezout with multiplicity >= B-s at [0:1:0] gives the singular count 2Bs - s^2 - B; plane genus minus the delta at [0:1:0] plus tame Riemann-Hurwitz gives R <= (s-1)(2B-s); per-place pole growth h+e_P, e_P, 0, (h-e_P)_+; degree of V - lambda Y <= B; the family incidence M <= s(n-d)/(t-d)). I found no error. This is the least mechanically checkable link (algebraic geometry over K^sep in characteristic p), but every characteristic hypothesis (p > max(rt+1, 2b^3+2), degrees < p) holds with enormous room at P1, P2.
- L9: reconstructed. For o >= 2 and m = o-1, A and B vanish to order m, U A_m + L B_m = 0, and the m-1 syzygies (UH, LH) give I >= m^2+m-1 = o^2-o-1; then I >= 2jo - j(j+1) - 1 for all o >= 0 by (o-j)(o-j-1) >= 0. The Sylvester X-degree a0 D + b0(D-d+1) - d a0 b0 is monotone up to the caps. Independent recomputation over [8d-1, 9t-1] split at every md-1 and md (54 pieces): every piece has a positive certificate, least 28,785,102,777,598; Bezout L > 34 floor(3000t/(d-1)) holds; monotone increments of C(., h-1) at r = 3000 checked for the caps used.
- L10: recomputed: max(7+12d,(n-d)/(t-d)) + 3L + b = 1,053,092,969 <= n; curve bound + 2L + b = 836,279,733.8 (v=2) and + L + b = 887,901,942.2 (v=3) <= n; 4L + b = 330,382,130 <= n.
- The repository verifier itself was run (`probe_sixteenth_factor_contact_orders.py`, 3.6 s) and prints exactly the numbers in the note. What it checks: only the finite arithmetic of the written argument (primary surplus, budgets, interval certificates); it does not check any geometric step.

Remark R1 (not an error): the Markov step ("at least (L-b^2)at/(rt-w) members ... are eligible") is weaker than necessary. Since sum_{x in A_f} o_x <= t + D - d + 1 holds for each retained word individually, every retained word has weighted agreement >= w + at. The certified inequalities are therefore stronger than needed.

Remark R2 (where the slack is thin): the v = 1 count is the tightest step. The budget leaves n - 3L - b = 825,955,218 for the words on one large linear factor, and the bound used is 7 + 12d = 805,306,363 (slack 20,648,855, about 2.5%). This bound is the s = 1 case of the normalized-curve pole count, B + (2B-2)d with B <= 7. The cruder count of sixteenth-list-quotient-jets.md (2E + floor(D/d) - 1 with E = D-d+1 <= 7d-1, i.e. 14d+4 = 939,524,086) would NOT fit (939,524,086 + 3L + b = 1,187,310,692 > n). So the s = 1 pole count is load-bearing. I rederived it directly: on the rational curve V = -A/B with K(Y) as function field, V has pole degree max(deg_Y A, deg_Y B) <= B, the finite poles are the roots of B(X,Y) (A, B coprime), and each application of delta = d/dX + V d/dY raises the pole order by at most h_P + 1 at a finite pole and by at most (h_inf - 1)_+ at infinity. Both sums are at most B-1, so the increase is at most 2(B-1) per derivative. Every polynomial solution has B(X,f) != 0 and is a zero of delta^{d+1}Y. The step is correct.

Remark R3 (characteristic): the rank statement in L3 holds in every characteristic, since the binomial minor on consecutive rows k0..k0+m-1 and columns 0..m-1 has determinant 1. Every remaining characteristic requirement (separability of V-degree <= 4 factors, tame ramification for degrees <= 3, p > rt+1 in the family truncation) holds at P1 and P2 with vast room.

Predecessor verifiers (run from the copied probes; all reproduce their notes): probe_sixteenth_list_quotient_jets.py (805,531,368), probe_sixteenth_list_adaptive_quotient.py (810,406,368), probe_sixteenth_list_joint_quotient.py (818,306,368), probe_first_order_normalized_curve.py, probe_eighth_quadratic_coefficient_contacts.py (709,206,474).

### Kernel-checked lower endpoints actually available

- P1: `ProximityGap.InterleavedListJohnsonRank.first_prime_four_rates` (Frontier/InterleavedListJohnsonRank.lean): AtErrors D arity 67108864 805306370 (P1/2^128), i.e. Lambda <= n at 805,306,370 errors for every injective D : Fin 2^30 -> ZMod P1 and every width. Hypothesis 2^30 <= B discharged by decide. Hence first failure >= 805,306,371. I found no Lean theorem with list <= 2^30 at a larger rate-1/16 radius. I enumerated every AtErrors/Lambda statement with k = 67108864 and every error-form (8.05e8-8.2e8) or agreement-form (2.5e8-2.69e8) numeral in .lean files that mention 67108864. The others have bounds 4,294,967,340, 5,010,795,150, 7,874,106,789, 17,179,869,712, 68,719,480,960 or 49n, or they concern slices or shells of hypothetical over-budget lists, or MCA.
- P2: `ProximityGap.SupportDeficitMatrix.production_at_errors` (Frontier/SupportDeficitMatrix.lean): AtErrors D arity 67108864 805306402 2147483648 for every field and injective D. Hence first failure >= 805,306,403 at B = 2^31.
- Caveat on both: the transitive import closure contains one `sorry`, the upstream external admit `random_linear_lambda_lower` ([GLMRSW22], ArkLib/Data/CodingTheory/ListDecodability/Bounds/Linear.lean:1041), a random-linear-code statement unrelated to these proofs. The files carry `#print axioms` lines; I could not run Lean to confirm that the axiom lists are clean.

## 2. Upper endpoints

### 2a. Kernel-checked ceiling, both fields: 989,855,745

`ProximityGap.NamedProductionLists.First.failures` and `Second.failures`
(ArkLib/Research/ProximityGap/Frontier/NamedProductionLists.lean), via `four_failures` and
`TwoAnchorListWitness.cyclic_exceeds`.
- (a) No sorry/admit/axiom/native_decide in the file or in its 30-module ArkLib import closure (scanned with comments stripped). The file is imported by ArkLib/Research/ProximityGap/All.lean.
- (b) Statement, read literally: (P/2^128 : N-inf) < Lambda(interleavedCodeSet (Fin width) (ReedSolomon.code (cyclicDomain g hg) (8*8388608))) (989855745/2^30) for every width > 0. `ReedSolomon.code D k` is the evaluation of degreeLT k (dimension 2^26 = n/16); `cyclicDomain` maps Fin 128 x Fin 2^23 bijectively onto all powers g^e, e < 2^30, so the domain is the full order-2^30 subgroup; `Lambda` is the supremum over centers of the closed relative ball (relHammingBall uses <=). This is exactly the list event at e = 989,855,745.
- (c) Hypotheses: orderOf g = 2^30 (proved with binaryPow and decide; rechecked numerically for both generators), r*B < C(126,9) with B <= 128,644,068,888 = floor(C(126,9)/128) (C(126,9) = 16,466,440,817,750; B = 2^30, 2^31 are far below), width > 0. None carries the conclusion. The proof is the pigeonhole of nine-subsets of 126 ordinary fibers by root product.

### 2b. P1: Hi = 989,855,734 (gain g = 11 over n - 10h + 1 = 989,855,745)

Chain (two independent constructions are claimed at this value):
1. [W] Center and candidates: f_T = H(X) Q_T(X^h), Q_T = (Y^9 + c - L_T(Y))/Y, deg f_T <= 8h-1 < k; candidates agree on 9h ordinary sites and h-1 roots of H; at an allocated site of a serving fiber the agreement is exactly L_T(y) = allocated value (H(x) != 0 there). Sources: sixteenth-locator-union.md ("One center at all fifteen anchors"), odd-product-sixteenth-locators.md ("From the finite count to one received word"), rotated-locator-union.md. Verdict: correct (rederived).
2. [L] Generic identities: `ReciprocalFiberLists.locator_square`, `norm_double`, `locator_eq_or_neg`, `split_fiber(s)`, `lift_agreements` (Frontier/ReciprocalFiberLists.lean; closure clean). These cover the algebra but not the count.
3. [W] Signed mode: at anchor u^a with relative exponents R, prod(1 - zeta^r) = (-2i)^9 exp(pi i e(R)/M) prod sin(pi r/M), so (leaf vector, e(R) mod 2M) fixes the complex value; the integer difference polynomial vanishes at zeta, so Phi_128 divides it and the equality holds at the order-128 root of either named field. Verdict: correct. Numerical check (`mine/signed_modes.py`): about 50,000 sets per prime, 0 signed modes with two field values; at most two values per unsigned vector, as claimed.
4. [W] High-bit transport formula under odd multipliers. Verified on 20,000 random (R, w) at M = 128: 0 mismatches. (The census computes the bit at the other anchors by direct translation; the formula is used for orbit bookkeeping.)
5. [C] Census: 1,075,401,692 distinct candidates for the signed product-one palette with b = 762,600 modes per anchor (11b = 8,388,600 <= h) after one single-anchor substitution (1,073,709,616 - 61,386,048 + 63,078,124); alternatively 1,084,262,272 for the odd-product palette, 714,938 ranks served at all 16 reserved anchors (16*714,938*11 + h - 1 = 134,217,695 <= 16h). Programs: scripts/probes/probe_sixteenth_locator_union.cpp + check_sixteenth_locator_union.py; scripts/probes/probe_odd_product_sixteenth.cpp + .py.
   - Reproducibility: the programs are in the tree and deterministic. I ran only their small-board controls (orders 16 and 32; both pass and print the control numbers quoted in the notes). The production runs enumerate about 4.3e10 product-one nine-sets per anchor class and were not rerun (machine load about 48 on 24 cores).
   - Independent corroboration: a Monte Carlo of my own (`mine/mc_uniform_pool.py`, own leaf-tree and score code, scores checked equal to the repository's on 3,000 sets) for the simplest production pool (all vectors with score > 9504 at all 15 anchors) gives union fractions 0.02552 +- 0.00079 and 0.02687 +- 0.00081 (two seeds of 40,000; pooled with a 3,000-sample smoke run, 0.02606 +- 0.00055) against the census value 1,132,216,224/42,926,239,920 = 0.02638 (-0.6 sigma). Mean incidences are 0.0344 and 0.0371 (pooled 0.0354) against 0.0362. The exact number of product-one nine-sets, 42,926,239,920, was computed by a DP. The census is not grossly wrong at M = 128, but sampling cannot certify the claimed margins (0.155% above 2^30 for the signed witness, 0.98% for the odd-product witness, 1.67% for the P2 witness). The refined pools behind the claimed values depend on exact populations and could not be sampled independently.

### 2c. P2: Hi = 989,855,741 (gain 4)

Chain: items 1, 2 and 5 above, with the unsigned scheme: [L] `locator_eq_or_neg` gives at most two values per (anchor, leaf vector), so 2b*g = 2*1,048,576*4 = h sites per anchor; [C] census: 2,183,380,672 distinct candidates (2^31 + 35,897,024) for the product-conditioned pools after one overlap refinement. Same reproducibility status as 2b.

## GAPS (precise missing items; none is a logical gap in a written argument)

1. Lower endpoint, both fields (formalization gap; no gap found in the written argument): no Lean theorem covers L2-L10 at production parameters. Lemmas needed for a kernel check: (i) jet-vanishing implies Q(X,f,f') = 0 (first-order interpolation with the (u,z,w) substitution); (ii) dim span of local images mod u^r = C(r,h) (the RoundedCounts definitions exist, the rank theorem is not linked); (iii) local quotient dimension C(q-o,h-v) and o_x <= floor(D/d) + v; (iv) the site-adapted secondary existence plus resultant count; (v) the v=2 middle dual certificate; (vi) the normalized differential-curve bound (Riemann-Hurwitz pole count over K^sep and the family incidence); (vii) the linear intersection inequality (1) of linear-contact-quotient.md.
2. Upper endpoints 989,855,734 (P1) and 989,855,741 (P2): the exact union counts 1,075,401,692 / 1,084,262,272 / 2,183,380,672 are [C] only. The census was not reproduced at production scale in this audit. A Lean statement taking the census as a checked certificate (or an exact independent recount) would close it.
3. Citation mismatch: the lower-endpoint notes cite `ListScalarExtension.lambda_le` for scalarization; the interleaved reduction is `Lambda_interleaved_le_ratFunc`.
4. The kernel-checked lower endpoints (805,306,371 and 805,306,403) depend on `#print axioms` outputs I could not generate (Lean not run). The only sorry in their import closures is an unrelated upstream admit.

## ERRORS

None found. Every numerical inequality I recomputed matched the notes exactly; every algebraic step I reconstructed holds.
Side note (outside the four chains): surveys/2026-11-27-no-go-map.md (I7) says that on P1 every list lower endpoint is the Johnson pivot plus one. That holds for the kernel-checked value (805,306,371) but not for the written table value 819,801,883 at rate 1/16.

## Strongest certified values

| Cell / side | (i) kernel-checked end to end | (ii) written proofs, no gap found |
|---|---:|---:|
| P1 Lo | 805,306,371 | 819,801,883 |
| P2 Lo | 805,306,403 | 819,801,883 |
| P1 Hi | 989,855,745 | 989,855,734, conditional on the unrerun [C] census (989,855,745 without it) |
| P2 Hi | 989,855,745 | 989,855,741, conditional on the unrerun [C] census (989,855,745 without it) |
