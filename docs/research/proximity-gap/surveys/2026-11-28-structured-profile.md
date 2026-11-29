# Structured list profile near capacity: attack staircase, budget sweep, small-quotient maxima, MCA analogue, conjectured thresholds

Status: complete. **Update 2026-11-29:** the rate-1/8 integers of Conjecture E (920,811,049 and 921,826,181) are refuted by the kernel-checked ceilings 920,649,729 and 921,814,814 of `ListCongruenceEighthR16`; see [the theory note, Section 8](../grand-challenge-theory.md#8-conjectured-answers-and-the-precise-missing-theorems). The rest of this report is unchanged. Every number below is either quoted from the tree with its source, or computed by a script saved next to this report; estimates are marked [H].

Evidence labels: [L] kernel-checked Lean in the reference tree (statement read, not re-run), [P] written proof (in-tree note or this report), [C] computation reproduced by a script saved next to this report, [H] heuristic/conjecture.

Notation: n = 2^30, rate rho = k/n, h = n/s (fiber size), s = quotient order, m = rho*s (so k = m*h), t = agreement, e = n - t errors. B = list/bad-label budget.

## Summary

1. **Staircase (Task 1).** For every agreement t in [k+1, k+n/8] the best plain family is the product-class family of the dyadic window containing t: U(n/h) at t = k+h, the reserved (Al Kindi) family R(n/h) on [k+h+1, k+2h-1]. Exact class counts by a Ramanujan-sum formula (checked against direct enumeration). Plain families are [L] through the general Lean lemmas `SmoothPowerListDescent.smooth_list_exceeds` and `SmoothReservedProductList.smooth_list_exceeds`. Inside each window the one-anchor refinement of the next finer level exceeds the plain value over the left part of the window: over the whole first anchor fibre at rates 1/2 and 1/4, for gains up to about h/8 at rate 1/8, and only for small gains (about h/60) at rate 1/16. For example, at rate 1/2 with e = 486,539,265 the best known list has at least 191,125,343 words, not R(32) = 8,287,155 [P]+[C]. The in-tree witnesses at B = 2^30, 2^31 are points on these anchored curves.
2. **Budgets (Task 2).** Plain bounds for B = 2^30 .. 2^128 at all four rates are in Section 2. The table endpoints equal the plain step minus an anchor gain g < h. New exact one-anchor refinements at large budgets [P]+[C]:
   - rate 1/2 at B = 2^64: **511,705,089** (plain 520,093,697);
   - rate 1/2 at B = 2^128: **524,288,001**, relative 125/256 + 1/n, improving the kernel-checked 528,482,305 by h = 4,194,304. A single signed locator mode at level 256 holds 1.037 x 10^42 = 2^139.57 candidates;
   - rate 1/4 at B = 2^96: **792,723,457**;
   - rate 1/8 at B = 2^64: **930,995,679**.
3. **Small quotients (Task 3).** I wrote an exact enumeration of rich syndrome functionals for agreement k+1, using a recursion through pencils and the unforced counts of degenerate functionals.
   - s = 8: all rates exact.
   - s = 16, rate 1/2, agreement 9: the maximum is exactly **715**, attained **only** by the product-class (rational) centres, at two independent 61/62-bit primes with no completeness flags.
   - s = 16, rate 1/4, agreement 5: no non-degenerate centre exceeds 273. The degenerate part is not certified: the recursion raised rich-pencil flags there.
   - Agreement k+2: rational centres are **beaten** by product classes plus spike sites (8 against 7 at s = 16, rates 1/2 and 1/4). At s = 8, k = 2, non-rational configurations tie the maximum.
   - So "rational type" is right at r = 1 for rates 1/2 and 1/4. At r >= 2 the extremal type is "product class plus anchors", which is what the n = 2^30 witnesses use. No construction beats the known families.
4. **MCA (Task 4).** The lifted circuit-endpoint count C(s-1, m+1) [L] is s times the list class and dominates the KKH subset-sum count at every prize rate and every s. KKH is also only unconditional for p > (2s)^{s/4}, i.e. s <= 64 at q < 2^256. At q ~ 2^256 with B ~ 2^128 the plain MCA and list thresholds coincide: 528,482,305; 796,917,761; 931,135,489; 1,002,438,657. Through `SameDomainListMca.from_list`, where L*k << q makes the bad-scalar count essentially L, the rate-1/2 MCA bound drops to **524,288,001**.
5. **Conjecture (Task 5).** Conjecture E: the first failing list count of each benchmark cell is attained by anchored product centres at the crossing level s* (64 at rates 1/2 and 1/4, 128 at rates 1/8 and 1/16).
   - Numerically I conjecture the table endpoints: 500,520,279 / 502,025,926; 771,728,657 / 771,741,384; 920,811,049 / 921,826,181; 989,855,734 / 989,855,741.
   - Confidence is high only at rate 1/16 on P2, where an in-tree cap shows gain 5 is impossible within the family.
   - A safety proof needs an inverse theorem at gap 2/s* plus two finite steps. The finite steps are quotient rigidity at s* (in norm range for s* = 64) and allocation optimality.

## 0. Sources read

- Lean statements: `SmoothReservedListBoundary.failure` (errors (s-m-2)h+1, needs s*B < C(s-1,m+1), any field with q < 2^256, s = 256/512), `SmoothPrizeCapacityTable.failures` (unreserved, errors (s-m-1)h), general lemmas `Frontier/SmoothReservedProductList.smooth_list_exceeds` (hypothesis h*B < C(h-1, j+1) in Lean's letters = s*B < C(s-1,m+1), any B, any smooth domain of length divisible by s) and `Frontier/SmoothPowerListDescent.smooth_list_exceeds(_of_count)`. MCA: `SmoothReservedMcaBoundary.failure` via `Frontier/PuncturedSmoothMca.failure` (needs only B < C(s-1,m+1) and C(B+1,2) <= q), `Frontier/SameDomainListMca.from_list/budget`.
- Notes: oriented-fiber-list-bounds, rotated-locator-union, sixteenth-locator-union, antipodal-locator-backup, low-degree-center-list-rigidity, dyadic-locator-degree-caps, odd-product-sixteenth-locators, quarter-locator-reweighting, staggered-locator-anchors, sixteen-all-rate-thresholds, mu16-septic-list-large-characteristic; theory overview and both surveys (no-go filter section 8 read).

## 1. Task 1: the attack staircase at n = 2^30, agreement k+1 .. k+n/8

### 1.1 The two plain families and their exact sizes

Fix a power of two h | n, put s = n/h and m = rho*s, so k = m*h, and let Y = X^h map mu_n onto the quotient mu_s.

- **U(s), unreserved product family**, agreement exactly t = k + h. Agreement sets are unions of m+1 fibres of Y whose labels in mu_s have a fixed product c. Codewords (Y^{m+1} + c - L_T(Y))/Y, centre Y^m + c/Y. List size = the largest number of (m+1)-subsets of Z/s with a prescribed sum. **[L]** `Frontier/SmoothPowerListDescent.smooth_list_exceeds` (hypothesis s*B < C(s, m+1); every field containing mu_n, every width). The exact class maximum (not the pigeonhole C(s,m+1)/s) is **[C]+[P]** (same construction; class count by the Ramanujan-sum formula below).
- **R(s), reserved product family (Al Kindi)**, agreement t in [k+h+1, k+2h-1]. One fibre is reserved; h-1 of its sites carry the roots of a common monic H, and T ranges over (m+1)-subsets of the other s-1 labels with fixed product. Codewords H(X)(Y^{m+1}+c-L_T(Y))/Y. List size = largest number of (m+1)-subsets of Z/s minus {0} with prescribed sum. **[L]** `Frontier/SmoothReservedProductList.smooth_list_exceeds` (hypothesis s*B < C(s-1, m+1), errors (s-m-2)h+1 = n-k-2h+1), instantiated in tree at s = 256/512 for q < 2^256 (`SmoothReservedListBoundary.failure`).

Exact class counts (s a power of two, c_d = Ramanujan sum):
`#{j-subsets of Z/s, sum = r} = (1/s) sum_{d | gcd(s,j)} (-1)^{j+j/d} C(s/d, j/d) c_d(r)` and
`#{j-subsets of Z/s - {0}, sum = r} = (1/s) sum_{d | s} (-1)^{j+floor(j/d)} C(s/d-1, floor(j/d)) c_d(r)`.
Both are checked against a direct dynamic programme for all s <= 64, all j, all r (`staircase.py`). [C]

For every t in [k+1, k+n/8] the best plain family is the one of the dyadic window containing t: t = k+h uses U(n/h), and t in [k+h+1, k+2h-1] uses R(n/h) (the next coarser family is smaller, and the next finer one does not reach). For h <= 2^19 (s >= 2048) all lists exceed 2^1000, far beyond every budget considered; the rows with s <= 1024 follow (full table for all h in `staircase_tables.md`). The last row of each rate (s = 8, resp. s = 16 at rate 1/16) reaches t = k + n/8 - 1 or t = k+n/8.


#### Rate 1/2 (k = 536,870,912)

| h | s | agreement window t - k | errors e | family | list size (exact) | log2 |
|---:|---:|---|---|---|---:|---:|
| 2^20 | 1024 | 1048576 | 535,822,336 | U(1024) unreserved | 4.3677 x 10^303 | 1008.67 |
| 2^20 | 1024 | 1048577 .. 2097151 | 534,773,761 .. 535,822,335 | R(1024) reserved (Al Kindi) | 2.1796 x 10^303 | 1007.67 |
| 2^21 | 512 | 2097152 | 534,773,760 | U(512) unreserved | 9.1936 x 10^149 | 498.17 |
| 2^21 | 512 | 2097153 .. 4194303 | 532,676,609 .. 534,773,759 | R(512) reserved (Al Kindi) | 4.5789 x 10^149 | 497.16 |
| 2^22 | 256 | 4194304 | 532,676,608 | U(256) unreserved | 2.2359 x 10^73 | 243.66 |
| 2^22 | 256 | 4194305 .. 8388607 | 528,482,305 .. 532,676,607 | R(256) reserved (Al Kindi) | 1.1092 x 10^73 | 242.65 |
| 2^23 | 128 | 8388608 | 528,482,304 | U(128) unreserved | 184,239,584,937,908,329,739,504,521,356,773,475 | 117.15 |
| 2^23 | 128 | 8388609 .. 16777215 | 520,093,697 .. 528,482,303 | R(128) reserved (Al Kindi) | 90,680,420,711,626,756,050,821,069,655,843,939 | 116.13 |
| 2^24 | 64 | 16777216 | 520,093,696 | U(64) unreserved | 27,767,032,438,524,099 | 54.62 |
| 2^24 | 64 | 16777217 .. 33554431 | 503,316,481 .. 520,093,695 | R(64) reserved (Al Kindi) | 13,449,656,342,106,051 | 53.58 |
| 2^25 | 32 | 33554432 | 503,316,480 | U(32) unreserved | 17,678,835 | 24.08 |
| 2^25 | 32 | 33554433 .. 67108863 | 469,762,049 .. 503,316,479 | R(32) reserved (Al Kindi) | 8,287,155 | 22.98 |
| 2^26 | 16 | 67108864 | 469,762,048 | U(16) unreserved | 715 | 9.48 |
| 2^26 | 16 | 67108865 .. 134217727 | 402,653,185 .. 469,762,047 | R(16) reserved (Al Kindi) | 315 | 8.30 |
| 2^27 | 8 | 134217728 | 402,653,184 | U(8) unreserved | 7 | 2.81 |
| 2^27 | 8 | 134217729 .. 268435455 | 268,435,457 .. 402,653,183 | R(8) reserved (Al Kindi) | 3 | 1.58 |

#### Rate 1/4 (k = 268,435,456)

| h | s | agreement window t - k | errors e | family | list size (exact) | log2 |
|---:|---:|---|---|---|---:|---:|
| 2^20 | 1024 | 1048576 | 804,257,792 | U(1024) unreserved | 1.0105 x 10^246 | 817.21 |
| 2^20 | 1024 | 1048577 .. 2097151 | 803,209,217 .. 804,257,791 | R(1024) reserved (Al Kindi) | 7.5690 x 10^245 | 816.79 |
| 2^21 | 512 | 2097152 | 803,209,216 | U(512) unreserved | 2.5947 x 10^121 | 403.33 |
| 2^21 | 512 | 2097153 .. 4194303 | 801,112,065 .. 803,209,215 | R(512) reserved (Al Kindi) | 1.9410 x 10^121 | 402.91 |
| 2^22 | 256 | 4194304 | 801,112,064 | U(256) unreserved | 2.1974 x 10^59 | 197.13 |
| 2^22 | 256 | 4194305 .. 8388607 | 796,917,761 .. 801,112,063 | R(256) reserved (Al Kindi) | 1.6394 x 10^59 | 196.71 |
| 2^23 | 128 | 8388608 | 796,917,760 | U(128) unreserved | 33,586,520,943,233,651,515,510,790,325 | 94.76 |
| 2^23 | 128 | 8388609 .. 16777215 | 788,529,153 .. 796,917,759 | R(128) reserved (Al Kindi) | 24,927,496,012,556,228,596,630,686,645 | 94.33 |
| 2^24 | 64 | 16777216 | 788,529,152 | U(64) unreserved | 21,552,658,988,805 | 44.29 |
| 2^24 | 64 | 16777217 .. 33554431 | 771,751,937 .. 788,529,151 | R(64) reserved (Al Kindi) | 15,827,734,068,165 | 43.85 |
| 2^25 | 32 | 33554432 | 771,751,936 | U(32) unreserved | 876,525 | 19.74 |
| 2^25 | 32 | 33554433 .. 67108863 | 738,197,505 .. 771,751,935 | R(32) reserved (Al Kindi) | 630,045 | 19.27 |
| 2^26 | 16 | 67108864 | 738,197,504 | U(16) unreserved | 273 | 8.09 |
| 2^26 | 16 | 67108865 .. 134217727 | 671,088,641 .. 738,197,503 | R(16) reserved (Al Kindi) | 189 | 7.56 |
| 2^27 | 8 | 134217728 | 671,088,640 | U(8) unreserved | 7 | 2.81 |
| 2^27 | 8 | 134217729 .. 268435455 | 536,870,913 .. 671,088,639 | R(8) reserved (Al Kindi) | 5 | 2.32 |

#### Rate 1/8 (k = 134,217,728)

| h | s | agreement window t - k | errors e | family | list size (exact) | log2 |
|---:|---:|---|---|---|---:|---:|
| 2^20 | 1024 | 1048576 | 938,475,520 | U(1024) unreserved | 9.1989 x 10^163 | 544.68 |
| 2^20 | 1024 | 1048577 .. 2097151 | 937,426,945 .. 938,475,519 | R(1024) reserved (Al Kindi) | 8.0400 x 10^163 | 544.48 |
| 2^21 | 512 | 2097152 | 937,426,944 | U(512) unreserved | 4.3002 x 10^80 | 267.86 |
| 2^21 | 512 | 2097153 .. 4194303 | 935,329,793 .. 937,426,943 | R(512) reserved (Al Kindi) | 3.7543 x 10^80 | 267.66 |
| 2^22 | 256 | 4194304 | 935,329,792 | U(256) unreserved | 1,544,364,235,623,542,792,536,478,250,736,605,959,625 | 130.18 |
| 2^22 | 256 | 4194305 .. 8388607 | 931,135,489 .. 935,329,791 | R(256) reserved (Al Kindi) | 1,345,286,033,375,195,479,436,391,894,757,086,849,225 | 129.98 |
| 2^23 | 128 | 8388608 | 931,135,488 | U(128) unreserved | 4,804,420,208,888,494,425 | 62.06 |
| 2^23 | 128 | 8388609 .. 16777215 | 922,746,881 .. 931,135,487 | R(128) reserved (Al Kindi) | 4,166,333,149,925,748,249 | 61.85 |
| 2^24 | 64 | 16777216 | 922,746,880 | U(64) unreserved | 430,321,633 | 28.68 |
| 2^24 | 64 | 16777217 .. 33554431 | 905,969,665 .. 922,746,879 | R(64) reserved (Al Kindi) | 369,808,145 | 28.46 |
| 2^25 | 32 | 33554432 | 905,969,664 | U(32) unreserved | 6,293 | 12.62 |
| 2^25 | 32 | 33554433 .. 67108863 | 872,415,233 .. 905,969,663 | R(32) reserved (Al Kindi) | 5,313 | 12.38 |
| 2^26 | 16 | 67108864 | 872,415,232 | U(16) unreserved | 35 | 5.13 |
| 2^26 | 16 | 67108865 .. 134217727 | 805,306,369 .. 872,415,231 | R(16) reserved (Al Kindi) | 29 | 4.86 |
| 2^27 | 8 | 134217728 | 805,306,368 | U(8) unreserved | 4 | 2.00 |
| 2^27 | 8 | 134217729 .. 268435455 | 671,088,641 .. 805,306,367 | R(8) reserved (Al Kindi) | 3 | 1.58 |

#### Rate 1/16 (k = 67,108,864)

| h | s | agreement window t - k | errors e | family | list size (exact) | log2 |
|---:|---:|---|---|---|---:|---:|
| 2^20 | 1024 | 1048576 | 1,005,584,384 | U(1024) unreserved | 6.9435 x 10^100 | 334.99 |
| 2^20 | 1024 | 1048577 .. 2097151 | 1,004,535,809 .. 1,005,584,383 | R(1024) reserved (Al Kindi) | 6.5027 x 10^100 | 334.89 |
| 2^21 | 512 | 2097152 | 1,004,535,808 | U(512) unreserved | 1.9966 x 10^49 | 163.77 |
| 2^21 | 512 | 2097153 .. 4194303 | 1,002,438,657 .. 1,004,535,807 | R(512) reserved (Al Kindi) | 1.8679 x 10^49 | 163.68 |
| 2^22 | 256 | 4194304 | 1,002,438,656 | U(256) unreserved | 555,813,507,464,465,838,674,625 | 78.88 |
| 2^22 | 256 | 4194305 .. 8388607 | 998,244,353 .. 1,002,438,655 | R(256) reserved (Al Kindi) | 518,904,016,734,408,889,802,625 | 78.78 |
| 2^23 | 128 | 8388608 | 998,244,352 | U(128) unreserved | 148,927,359,625 | 37.12 |
| 2^23 | 128 | 8388609 .. 16777215 | 989,855,745 .. 998,244,351 | R(128) reserved (Al Kindi) | 138,455,909,305 | 37.01 |
| 2^24 | 64 | 16777216 | 989,855,744 | U(64) unreserved | 119,133 | 16.86 |
| 2^24 | 64 | 16777217 .. 33554431 | 973,078,529 .. 989,855,743 | R(64) reserved (Al Kindi) | 109,833 | 16.74 |
| 2^25 | 32 | 33554432 | 973,078,528 | U(32) unreserved | 155 | 7.28 |
| 2^25 | 32 | 33554433 .. 67108863 | 939,524,097 .. 973,078,527 | R(32) reserved (Al Kindi) | 141 | 7.14 |
| 2^26 | 16 | 67108864 | 939,524,096 | U(16) unreserved | 8 | 3.00 |
| 2^26 | 16 | 67108865 .. 134217727 | 872,415,233 .. 939,524,095 | R(16) reserved (Al Kindi) | 7 | 2.81 |

Remarks. (i) At t = k + n/8 the plain value equals the exact maximum over rational centres proved in `low-degree-center-list-rigidity.md` (7, 7, 4 at rates 1/2, 1/4, 1/8; at rate 1/16, t = k+n/8 = 3n/16 is not a dyadic step, and the trivial disjoint-support bound floor(n/t) = 5 dominates there). (ii) Near t = k + n/8 the lists are single digits, so trivial constructions (disjoint agreement sets, floor(n/t) words; pair-overlap constructions such as the in-tree cubic lists) compete; they are irrelevant for budgets >= 2^30.

### 1.2 Refined sub-steps inside the budget-relevant window (in tree, B = 2^30 and 2^31)

Inside the window of the crossing level s*, the in-tree constructions trade list size for extra agreements g by reserving R anchor fibres and allotting floor(h/K) sites to each of K signed locator modes (a mode fixes L_T(y) at the anchor y in every field containing mu_n, by the norm-tree identity). The words keep the common constant c, so the centre is "rational (product type) plus anchor values". Agreement k + 2h - 1 + g.

| Rate | s*, h | plain R(s*) at g = 0 | P1 (B = 2^30): words, gain g, errors | P2 (B = 2^31): words, gain g, errors | source / evidence |
|---|---|---:|---|---|---|
| 1/2 | 64, 2^24 | 13,449,656,342,106,051 | 1,083,512,160; 2,796,202; **500,520,279** | 2,198,117,102; 1,290,555; **502,025,926** | two anchors +-1, `oriented-fiber-list-bounds.md`; [P]+[C], Lean allocation lemmas `ReciprocalFiberLists`, `TwoAnchorListWitness` |
| 1/4 | 64, 2^24 | 15,827,734,068,165 | 1,073,978,526; 23,280; **771,728,657** | 2,147,640,054; 10,553; **771,741,384** | four anchors, 2,162 / 4,769 modes, `quarter-locator-reweighting.md`; [P]+[C] |
| 1/8 | 128, 2^23 | 4,166,333,149,925,748,249 | 1,078,794,742; 1,935,832; **920,811,049** | 2,158,985,328; 920,700; **921,826,181** | ten serving fibres, `staggered-locator-anchors.md`; [P]+[C] |
| 1/16 | 128, 2^23 | 138,455,909,305 | 1,075,401,692; 11; **989,855,734** | 2,183,380,672; 4; **989,855,741** | fifteen anchors, signed modes, `sixteenth-locator-union.md`; [P]+[C]; at P2 a family-internal cap shows gain 5 impossible for the product-one dictionary |

Single-anchor intermediate points (same notes): rate 1/2 P1 (K = 7 labels, g = 2,396,745, e = 500,919,736), P2 (K = 14, g = 1,198,372, e = 502,118,109); rate 1/8 third-fibre variant P1 g = 645,277 (e = 922,101,604). The staircase inside the window is therefore a decreasing step function of g whose exact shape is known only at these budget-specific points.


### 1.3 The anchored staircase inside a window (new computation)

The plain table undercounts the left part of every window: the reserved family of the next finer level, refined by one anchor, keeps far more words than the coarser plain family. With the in-tree exact mode counter (copied unchanged to `intree_copy/`, driver `anchor_profile.py`), rate 1/2, level s = 64 (h = 2^24), T avoiding the fibres +-1, H on the fibre -1, the K most populated signed modes of one product class at the anchor 1, each with floor(h/K) sites:

| modes K | gain g | errors e | words (exact count of the K-mode union) |
|---:|---:|---:|---:|
| 1 | 16,777,216 | 486,539,265 | 191,125,343 |
| 2 | 8,388,608 | 494,927,873 | 381,857,882 |
| 4 | 4,194,304 | 499,122,177 | 709,069,502 |
| 6 | 2,796,202 | 500,520,279 | 1,035,864,384 (two anchors reach 1,083,512,160, the P1 witness) |
| 7 | 2,396,745 | 500,919,736 | 1,193,490,135 (= in-tree single-anchor P1 witness) |
| 14 | 1,198,372 | 502,118,109 | 2,295,961,316 (= in-tree single-anchor P2 witness) |
| 32 | 524,288 | 502,792,193 | 4,954,020,024 |
| 64 | 262,144 | 503,054,337 | 9,136,503,960 |
| 256 | 65,536 | 503,250,945 | 30,879,344,924 |

[C] counts (exact integers from a pool of the 400 most populated unsigned leaf vectors, so each entry is a lower bound for the true top-K sum); [P]+[L] construction (`oriented-fiber-list-bounds.md`, Lean allocation lemmas). Consequences: (i) at e = 486,539,265, inside the plain window of R(32), the best known list is at least 191,125,343, not R(32) = 8,287,155; (ii) the best-known staircase is the upper envelope of {plain R(s), U(s)} and the anchored curves of each finer level; the plain value is attained only in the right part of each window. How far left the anchored curve dominates depends on the rate: a single mode at level 64 holds 191,125,343 words (rate 1/2) and 1,478,515 (rate 1/4), more than R(32) = 8,287,155 and 630,045, so it dominates the whole first anchor fibre; at rate 1/8 the level-128 top mode (68,393,606) is below R(64) = 369,808,145 and eight modes are needed (gain h/8); at rate 1/16 the level-128 top mode has 2,383 words against R(64) = 109,833 (`anchor_profile_*.out`). Profiles for the other rates: `anchor_profile_{quarter,eighth,sixteenth}.out` (Section 6).

## 2. Task 2: first-failure upper bounds for six budgets

For budget B the plain bound is e <= min over s of { n-k-h if U(s) > B ; n-k-2h+1 if R(s) > B } (`budget_sweep.py`, exact counts). All plain entries are **[L]** by the general Lean lemmas of Section 1.1 (the numerical hypothesis s*B < C(s-1, m+1) holds in every row; it is a decidable inequality checked here by Python, kernel-instantiated in tree only for the 2^128 row). "Excess" = log2(list/B) at the plain step; it measures how much room anchor refinements have.

| Rate | B = 2^30 | B = 2^31 | B = 2^40 | B = 2^64 | B = 2^96 | B = 2^128 |
|---|---:|---:|---:|---:|---:|---:|
| 1/2 | 503,316,481 (R64, +23.6) | 503,316,481 (R64, +22.6) | 503,316,481 (R64, +13.6) | 520,093,697 (R128, +52.1) | 520,093,697 (R128, +20.1) | 528,482,305 (R256, +114.6) |
| 1/4 | 771,751,937 (R64, +13.9) | 771,751,937 (R64, +12.9) | 771,751,937 (R64, +3.9) | 788,529,153 (R128, +30.3) | 796,917,761 (R256, +100.7) | 796,917,761 (R256, +68.7) |
| 1/8 | 922,746,881 (R128, +31.9) | 922,746,881 (R128, +30.9) | 922,746,881 (R128, +21.9) | 931,135,489 (R256, +66.0) | 931,135,489 (R256, +34.0) | 931,135,489 (R256, +2.0) |
| 1/16 | 989,855,745 (R128, +7.0) | 989,855,745 (R128, +6.0) | 998,244,353 (R256, +38.8) | 998,244,353 (R256, +14.8) | 1,002,438,657 (R512, +67.7) | 1,002,438,657 (R512, +35.7) |

Comparison with the table endpoints (the refined in-tree witnesses, Section 1.2):

| Rate | plain at 2^30 | table P1 upper endpoint | gain | plain at 2^31 | table P2 upper endpoint | gain |
|---|---:|---:|---:|---:|---:|---:|
| 1/2 | 503,316,481 | 500,520,279 | 2,796,202 (= floor((h+1)/6)) | 503,316,481 | 502,025,926 | 1,290,555 |
| 1/4 | 771,751,937 | 771,728,657 | 23,280 | 771,751,937 | 771,741,384 | 10,553 |
| 1/8 | 922,746,881 | 920,811,049 | 1,935,832 | 922,746,881 | 921,826,181 | 920,700 |
| 1/16 | 989,855,745 | 989,855,734 | 11 | 989,855,745 | 989,855,741 | 4 |

### 2.1 New: one-anchor refinements at the large budgets

The same one-anchor construction as Section 1.3, applied at the crossing level or one level finer, with exact signed-mode populations from the in-tree counter (`top_modes.py`, `budget_anchor.py`; outputs `top_modes_256.out`, `top_modes_h256.out`, `top_modes_s512.out`). Largest signed mode populations found (constant leaf vector, one product class, one sign; T avoiding the fibres +-1):

| level s | rate 1/2 | rate 1/4 | rate 1/8 | rate 1/16 |
|---:|---:|---:|---:|---:|
| 64 | 191,125,343 (2^27.51) | 1,478,515 (2^20.50) | - | - |
| 128 | 24,245,023,563,005,688,558 (2^64.39) | 298,626,809,273,223 (2^48.09) | 68,393,606 (2^26.03) | 2,383 (2^11.22) |
| 256 | 1,036,916,539,272,643,897,680,862,578,388,568,333,149,286 (2^139.57) | 39,352,947,892,451,167,340,313,179,224,158 (2^104.96) | 873,538,215,060,205,910 (2^59.60) | 444,870,855 (2^28.73) |
| 512 | - | - | - | 62,501,637,965,108,381,815 (2^65.76) |

If one signed mode at level s holds more than B words, the whole anchor fibre (h sites) can serve it: the list exceeds B at e = n - k - 3h + 1. If the top K modes are needed, the gain is floor(h/K).

End-to-end control (`verify_one_anchor.py`, output `verify_one_anchor.out`): with the explicit centre (H on h-1 sites of the fibre -1, value H(x)(1 + c - v) on the whole fibre +1, v the locator value of the top signed mode) over F_97, for (s, |T|, h) = (16, 9, 2), (16, 9, 3), (16, 5, 2), (16, 5, 3), the number of codewords with at least k + 3h - 1 agreements equals the predicted top-mode population (6 in each case), and every member of the mode has the same L_T(1).

| Rate, budget | plain bound | one-anchor bound | how | evidence |
|---|---:|---:|---|---|
| 1/2, 2^64 | 520,093,697 | **511,705,089** | level 128, K = 1: 24,245,023,563,005,688,558 > 2^64 words at agreement k + 3h - 1 | [P] construction (`oriented-fiber-list-bounds.md`; Lean `TwoAnchorListWitness` allocation) + [C] exact count |
| 1/4, 2^96 | 796,917,761 | **792,723,457** | level 256, K = 1: 3.935 x 10^31 > 2^96 words | [P]+[C] |
| 1/2, 2^128 | 528,482,305 | **524,288,001** (relative 0.48828) | level 256, K = 1: 1.037 x 10^42 = 2^139.57 > 2^128 words at agreement k + 3h - 1; valid over every field containing mu_n, so for every q < 2^256 | [P]+[C] (`top_modes_h256.out`) |
| 1/2, 2^40 | 503,316,481 | about 503,315,9xx [H] (more than 12,000 modes of one class needed: a pool of 6,000 leaf vectors gives only 4.96 x 10^11 < 2^40; gain a few hundred) | level 64 | [C] lower bound on K, [H] gain |
| 1/8, 2^64 | 931,135,489 | **930,995,679** | level 256, K = 30 modes of class 0 hold 18,615,833,887,964,322,742 > 2^64 words, gain 139,810 | [P]+[C] (`ba_eighth_64.out`) |
| 1/4, 2^40 | 771,751,937 | about 771,751,9xx [H] (K about 2^19.5 modes at level 64, gain about 20) | level 64 | [H] |
| 1/4, 2^64 | 788,529,153 | about 788,529,0xx [H] (K about 2^16 at level 128, gain about 100) | level 128 | [H] |
| 1/8, 2^40 | 922,746,881 | about 922,746,6xx [H] (K about 2^15 at level 128, gain about 250) | level 128 | [H] |
| 1/16, 2^40 | 998,244,353 | about 998,242,9xx [H] (K about 2,900 at level 256, gain about 1,400) | level 256 | [H] |
| 1/2, 2^96; 1/4, 2^128; 1/8, 2^96 and 2^128; 1/16, 2^64, 2^96, 2^128 | unchanged | no one-anchor gain | the top mode times h is below B, so K would exceed h; the finer level with K = 1 lands above the plain bound | [C] |

So every table upper endpoint is the plain reserved family at s* = 64 or 128 plus an anchor gain g < h. The gain is large when the excess is large (rates 1/2, 1/8: 2^24 to 2^32) and tiny when it is small (rate 1/16: excess 2^6 to 2^7). For B = 2^40 .. 2^128 no refined witness exists in tree; Section 2.1 supplies one-anchor refinements, including a full-fibre gain at rate 1/2, B = 2^128 (from 528,482,305 to 524,288,001). The 2^128 row reproduces `SmoothReservedMcaBoundary.production_counts` / `SmoothReservedListBoundary` (528,482,305; 796,917,761; 931,135,489; 1,002,438,657).


## 3. Task 3: exhaustive search on small quotients (h = 1, n = s, k = m)

### 3.1 Method for agreement k+1 (r = 1): exhaustive enumeration of rich syndrome functionals

A received word modulo the code is a nonzero functional Phi on F[X]_{<=e}, e = N-1, N = s-k (Phi(P) = sum_i P_i sigma_{i+1}, sigma the syndrome). A codeword at agreement >= k+1 is an error support T, |T| <= e, with Phi(Z_T) = 0 (minimal support). The **raw count** c(Phi) = #{T : |T| = e, Phi(Z_T) = 0} bounds the list.

*Recursion.* If c(H) >= rho at degree d on a point set Omega, some y in Omega lies in at least ceil(d*rho/|Omega|) counted sets; their restrictions form H' = H((X-y).), a hyperplane at degree d-1 on Omega - {y}, with that many points. H lies in the pencil psi'' + lam*ev_y with psi''_j = sum_{i<j} psi'_i y^{j-1-i}, and each set R not containing y fixes lam_R = -psi''(Z_R)/Z_R(y), so the rich H are read off a histogram. Base: degree 1, where the only hyperplanes with a point are evaluations. By rotation the top-level y is 0.

*Degenerate functionals.* If H is in the span of at most d-1 evaluations (support W), every R containing W is a member, whole pencils become rich and the enumeration would be incomplete. Weight is monotone under restriction (weight(H') >= weight(H) - 1), so I count only **unforced** members (R not containing W): for a degenerate top-level centre, list <= 1 + unforced; for a non-degenerate one, list <= raw. A lift is incomplete only if some kept H' already has unforced count >= the next threshold ("rich-pencil flag"); the programme counts these flags. With rho = (best known) the search is complete for lists exceeding the best known whenever the flag count is 0.

Programs: `rich_hyperplanes.py` (Python, mod P1; used for s = 8 and as a reference), `richc.c` -> `richc2.c` (degenerate filter) -> `richc3.c` (unforced counts; the one whose results are reported). Arithmetic is exact modulo p62 = 4611685941117976577 and p61 = 2305842979148922881 (both = 1 mod 2^32). All lists of the reported extremal centres were recomputed exactly.

*Transfer.* The statements below are exact for F_p61 and F_p62 (assuming the programmes are correct; they reproduce the Python reference and the hand counts at s = 8). Reduction from characteristic 0 can only create incidences, so a characteristic-0 centre with a longer list would reduce to a rich functional modulo p unless its evaluation support or a non-degeneracy minor vanished modulo both primes. I did not bound those norms, so the characteristic-0 (and P1/P2) versions are [C] with this stated caveat.

### 3.2 Results

| s | rate | k | t (r) | e | exact maximum list | best structured family | extremal centres | rational type? | evidence |
|---:|---|---:|---|---:|---:|---|---|---|---|
| 8 | 1/2 | 4 | 5 (1) | 3 | **7** | U(8): product classes, C(8,5)/8 = 7 | all 5 normal forms have Phi supported on {0,3} | **yes, all** | [C] exhaustive (Python mod P1 and C mod p62) |
| 8 | 1/2 | 4 | 6, 7 (2, 3) | 2, 1 | 1 | - | unique decoding (2e <= N) | - | [P] |
| 8 | 1/4 | 2 | 3 (1) | 5 | **7** | U(8): 3-subsets with fixed product, 7 | 49 normal forms: 3 rational, 46 not (e.g. lines {0,2,4,6} (4-rich), {0,1,5}, {1,2,7}, {1,3,6}, {2,3,5}, {3,4,7}, {5,6,7}) | **no** (ties) | [C] exhaustive |
| 8 | 1/4 | 2 | 4 (2) | 4 | **2** | U(4) = 2 | packing: three 4-rich lines need >= 12 - 3 = 9 > 8 points | - | [P] |
| 8 | 1/4 | 2 | 5 (3) | 3 | 1 | - | unique decoding | - | [P] |
| 8 | 1/8 | 1 | 2, 3, 4 | 6, 5, 4 | 4, 2, 2 | floor(s/t) | constants on disjoint level sets | - | [P] trivial |
| 16 | 1/2 | 8 | 9 (1) | 7 | **715** | U(16) = C(16,9)/16 = 715 | exactly the product-class centres X^8 + c/X (Phi on {0,7}); 8 normal forms at both primes | **yes, all** | [C] exhaustive, both primes, 0 pencil flags |
| 16 | 1/2 | 8 | 10 (2) | 6 | >= 8 (exact value open) | rational max 7 (U(8), bottom 1 + top 2 or bottom 2 + top 1); anchored 8 | anchored: product class + 2 spike sites | no (anchored beats rational) | [C] lower bound |
| 16 | 1/2 | 8 | 11 (3) | 5 | **3** | R(8) = 3 | - | rational (2,2) attains it | [P]+[C] in tree (`mu16-septic-list-large-characteristic.md`) |
| 16 | 1/4 | 4 | 5 (1) | 11 | **273** among centres not within N-2 = 10 errors of a codeword; >= 273 overall | U(16) = 273 | best known: product classes (rational); the maximisers at 273 were not enumerated | - | [C] non-degenerate part exhaustive (p62, 0 pencil flags: no functional with raw count >= 274); degenerate part **not certified** (the unforced run raised 65 rich-pencil flags at level 6 and was stopped at level 7) |
| 16 | 1/4 | 4 | 6 (2) | 10 | >= 8 | rational 7; anchored 8 | - | no | [C] lower bound |
| 16 | 1/4 | 4 | 7 (3) | 9 | >= 5 | rational (2,2) 5 = R(8) | - | - | [C] lower bound |
| 16 | 1/8 | 2 | 3 (1) | 13 | 35 .. 37 | U(16) = 35 | - | - | [C] lower; [P] upper (each point on <= 7 lines: 16*7/3) |
| 16 | 1/8 | 2 | 4 (2) | 12 | >= 7 | rational 4 (U(8)); anchored 7 | - | no | [C] lower bound |
| 16 | 1/8 | 2 | 5 (3) | 11 | >= 4 | rational 3 (R(8)); generic dimension count floor(13/3) = 4 | - | no | [P] lower bound |
| 16 | 1/16 | 1 | 2, 3, 4 | 14, 13, 12 | 8, 5, 4 | floor(s/t) | - | - | [P] trivial |

s = 32 was not attempted exhaustively: the C programme stores data for all 2^s subsets, so s = 32 needs a different implementation. Structured values there: U(32) = 17,678,835 (rate 1/2, agreement 17), 876,525 (1/4), 6,293 (1/8), 155 (1/16, lines with k = 2; the point-degree bound gives at most 32*15/3 = 160).

Rational-type test used: all list members' agreement locators (degree t) share their bottom a and top b coefficients with a + b = r + 1 (equivalently the syndrome is supported on its first a and last b coordinates; equivalently the centre is sum_{i<=a} alpha_i X^{-i} + sum_{i<b} beta_i X^{k+i} modulo the code). Class maxima for every (a,b): `rational_classes.py`.

Structural facts used and checked [C] (`mobius_cycles.py`, both P1 and P2): a Moebius involution of P^1 has either at most **3** two-cycles inside mu_s (s = 8, 16, 32), or is x -> c/x with c in mu_s, or x -> -x. At agreement k+1 the codewords containing a fixed (e-2)-set R are exactly the 2-cycles of the involution g_R(x) = (C - xB)/(B - xA), (A,B,C) = (Phi(Z_R), Phi(XZ_R), Phi(X^2 Z_R)); g_R is of type c/x for **every** R exactly when Phi is rational (Phi_1 = ... = Phi_{N-2} = 0). This is the local reason product classes are extremal at r = 1.


## 4. Task 4: the MCA analogue near capacity

### 4.1 Lower bounds on the bad scalars of one received pair

Let M(e) be the largest number of bad scalars of one pair at e errors. Three provable mechanisms near capacity (`mca_near_capacity.py`, output `mca_near_capacity.out`):

1. **Circuit endpoint, lifted** [L]. On the punctured quotient (s-1 labels, code RS[m]) a generic line has one bad scalar per (m+1)-subset; `ToleranceCircuitCriterion.endpoint_iff` turns this into: MCA fails at budget B iff B < C(s-1, m+1), given C(B+1,2) <= q. `Frontier/PuncturedSmoothMca.failure` lifts it to e = n-k-2h+1 on mu_n (`SmoothReservedMcaBoundary.failure` instantiates s = 256/512 for q < 2^256); `SmoothCapacityGap.mca_from_base` gives the unreserved version (B < C(s, m+1), e = n-k-h). So **M(n-k-2h+1) > B for every B < C(s-1, m+1) with C(B+1,2) <= q**: the MCA staircase is the list staircase with the class count C(s-1,m+1)/s replaced by C(s-1,m+1), i.e. **s times higher** at every plain step.
2. **From lists** [L]. `Frontier/SameDomainListMca.from_list`: (L+1)(q+1) <= #bad (q+1+L(k-1)), so M(e) >= (L+1)(q+1)/(q+1+L(k-1)), which is (L+1)(1 - O(Lk/q)): at q ~ 2^256 and L <= 2^200 the bad-scalar count is the list size up to a factor 1 - 2^{-27}. This transfers every anchored list refinement (Sections 1.2, 1.3, 2.1) to MCA at essentially the same budget. (The companion `budget` lemma needs B^2(k-1) < q+1 and therefore does not apply at q ~ 2^256 with B ~ 2^128; `from_list` does.)
3. **KKH subset-sum template** [P]. u0 = X^{(m+1)h}, u1 = -X^{mh}: every distinct (m+1)-subset sum lambda of mu_s is bad at agreement k+h (with a reserved fibre and H: (m+1)-subsets of mu_s minus a point, agreement k+2h-1). In characteristic 0 the number of distinct sums is the number of realisable signed vectors z in {-1,0,1}^{s/2}; modulo p they stay distinct if p > (2s)^{s/4} (AM-GM over the s/2 embeddings: a nonzero difference has |norm| <= (||z-z'||^2)^{s/4} <= (2s)^{s/4}). At q < 2^256 this covers s <= 64 (bound 2^112; s = 128 needs 2^256).

log2 of the counts at the reserved step e = n-k-2h+1 (C = circuits, R = list class, K = KKH reserved; characteristic 0 for K):

| s | rate 1/2: C / R / K | rate 1/4: C / R / K | rate 1/8: C / R / K | rate 1/16: C / R / K |
|---:|---|---|---|---|
| 32 | 27.98 / 22.98 / 23.77 | 24.26 / 19.27 / 22.38 | 17.37 / 12.38 / 16.90 | 12.13 / 7.14 / 12.00 |
| 64 | 59.58 / 53.58 / 49.13 | 49.85 / 43.85 / 46.02 | 34.46 / 28.46 / 33.57 | 22.74 / 16.74 / 22.51 |
| 128 | 123.13 / 116.13 / 99.85 | 101.33 / 94.33 / 93.59 | 68.85 / 61.85 / 67.13 | 44.01 / 37.01 / 43.58 |
| 256 | 250.65 / 242.65 / 201.29 | 204.71 / 196.71 / 189.13 | 137.98 / 129.98 / 134.60 | 86.78 / 78.78 / 85.97 |
| 512 | 506.16 / 497.16 / 404.17 | 411.91 / 402.91 / 380.65 | 276.66 / 267.66 / 269.97 | 172.68 / 163.68 / 171.09 |

So the circuit count dominates the KKH count at every prize rate and every s (asymptotically H(rho) s against (rho + H(2 rho)/2) s bits: 1 vs 0.79, 0.81 vs 0.75, 0.544 vs 0.531, 0.337 vs 0.334), and it is unconditional, whereas KKH needs p > (2s)^{s/4}. KKH templates therefore add nothing to the provable MCA lower bound at prize parameters. The best provable profile is M(e) >= max( C(s-1,m+1) on the reserved window of s [L], essentially the anchored list size at the refined points via `from_list` [L lemma + P/C witnesses] ), capped by the field.

### 4.2 Resulting MCA failure bounds versus budget at q ~ 2^256

Separation C(B+1, 2) <= q holds for all B <= 2^128 when q >= 2^255. Plain circuit bound versus plain list bound (first failure at or before):

| Rate | B = 2^30 | 2^40 | 2^64 | 2^96 | 2^120 | 2^128 (sponsor) |
|---|---|---|---|---|---|---|
| 1/2 | 503,316,481 (= list) | 503,316,481 (= list) | 520,093,697 (= list) | 520,093,697 (= list) | **520,093,697** (list 528,482,305) | 528,482,305 (= list) |
| 1/4 | 771,751,937 (= list) | 771,751,937 (= list) | 788,529,153 (= list) | **788,529,153** (list 796,917,761) | 796,917,761 (= list) | 796,917,761 (= list) |
| 1/8 | **905,969,665** (list 922,746,881) | 922,746,881 (= list) | **922,746,881** (list 931,135,489) | 931,135,489 (= list) | 931,135,489 (= list) | 931,135,489 (= list) |
| 1/16 | 989,855,745 (= list) | **989,855,745** (list 998,244,353) | 998,244,353 (= list) | 1,002,438,657 (= list) | 1,002,438,657 (= list) | 1,002,438,657 (= list) |

MCA is one dyadic level (h errors) earlier than lists exactly when R(s) <= B < C(s-1, m+1) at the crossing level (the bold entries). For the plain templates, **at the sponsor's budget B ~ 2^128 the two coincide at all four rates**: 528,482,305; 796,917,761; 931,135,489; 1,002,438,657 errors (`SmoothReservedMcaBoundary.production_counts` [L]).

**With the one-anchor lists of Section 2.1 and `from_list`, the rate-1/2 MCA bound at q ~ 2^256, B ~ 2^128 drops to 524,288,001 errors** (list 2^139.57 at that radius, L k ~ 2^168.6 << q, so more than 2^128 bad scalars) [P]+[C], with the lemma [L]. Final MCA failure bounds at q ~ 2^256 (best of circuits and anchored lists):

| Rate | B = 2^64 | B = 2^96 | B = 2^128 |
|---|---:|---:|---:|
| 1/2 | 511,705,089 (anchored list) | 520,093,697 (circuits = list) | **524,288,001** (anchored list; relative 0.48828) |
| 1/4 | 788,529,153 (circuits = list) | 788,529,153 (circuits) | 796,917,761 (relative 0.74219) |
| 1/8 | 922,746,881 (circuits) | 931,135,489 | 931,135,489 (relative 0.86719) |
| 1/16 | 998,244,353 | 1,002,438,657 | 1,002,438,657 (relative 0.93359) |

The proved safe MCA radii in this regime are 0.31 - o(1), 0.53, 0.68, 0.78 (theory note, Section 3), so the MCA window at q ~ 2^256 is (0.31, 0.4883], (0.53, 0.7422], (0.68, 0.8672], (0.78, 0.9336] (the same windows bound the list threshold).

Two caveats. (i) In the linear regime (B ~ n) MCA fails far earlier through few-head pencils (P1: 536,870,912 at rates 1/8 and 1/16), so these near-capacity templates matter only for B >= n^{O(1)}. (ii) An anchored MCA analogue would exploit the factor-s excess (at the 2^128 rate-1/8 step the circuit excess is 2^10 against 2^2 for lists), but no MCA anchor mechanism is known: at an anchor site the line can match two bad scalars' codewords, not a whole mode class, unless c_S(y) is affine in z_S, which fails for generic base lines. The heuristic "s codeword pairs at joint distance e+1 give s(e+1) bad scalars" does **not** apply to the structured families: their 2-interleaved versions u1 = A(X)u0 give the same error ratio -1/A(x) for every member, hence at most n distinct scalars.


## 5. Task 5: conjectured exact first failing list counts at the eight benchmark cells

### 5.1 Statement

Notation for a cell (rate rho, budget B in {2^30 (P1), 2^31 (P2)}): s* = the crossing level of Section 2 (64 at rates 1/2 and 1/4, 128 at rates 1/8 and 1/16), h* = n/s*, m* = rho s*, e_0 = n - k - 2h* + 1 the plain reserved step. An **anchored product centre at level s*** is any received word of the form

  w = H(X) (Y^{m*} + c/Y)   on the fibres x^{h*} = y not reserved,  arbitrary values on R reserved fibres,

with Y = X^{h*}, c a fixed root product, H monic of degree h*-1 vanishing on h*-1 reserved sites. Its candidate words are H(X)(Y^{m*+1} + c - L_T(Y))/Y for (m*+1)-subsets T of the unreserved labels with product c; a candidate gains one agreement at a reserved site x exactly when the received value there equals its value, which depends only on the signed locator mode of T at x^{h*}. Let g*(cell) be the largest g such that some anchored product centre at level s* has more than B candidates with at least k + 2h* - 1 + g agreements (a finite integer optimisation over modes, anchors and site allocations), and E_anch(cell) = e_0 - g*(cell).

**Conjecture E (attack-side tightness).** For each of the eight cells the first failing list count equals E_anch(cell). Equivalently: every closed ball containing more than B codewords at fewer errors than E_anch would have to contain more than B candidates of one anchored product centre at level s*, which by definition of g* is impossible; and no other centre does better.

**Numerical form.** The table witnesses are anchored product centres, so E_anch <= table upper endpoint in every cell. The precise numerical conjecture is that the table endpoints are the optimum (no allocation of the same family does better):

| Rate | Cell | e_0 (plain) | current gain g | **conjectured e*_list** | confidence / what is known inside the family |
|---|---|---:|---:|---:|---|
| 1/2 | P1, B = 2^30 | 503,316,481 | 2,796,202 = floor((h*+1)/6) | **500,520,279** | low: two anchors, six labels; more anchors or fractional allocations untested beyond the third-fibre variant |
| 1/2 | P2, B = 2^31 | 503,316,481 | 1,290,555 | **502,025,926** | low |
| 1/4 | P1 | 771,751,937 | 23,280 | **771,728,657** | low: the gain grew 3.3x over six refinements, the last one by 11 errors |
| 1/4 | P2 | 771,751,937 | 10,553 | **771,741,384** | low |
| 1/8 | P1 | 922,746,881 | 1,935,832 | **920,811,049** | lowest: the last refinement (ten serving fibres) moved it by 258,098 errors |
| 1/8 | P2 | 922,746,881 | 920,700 | **921,826,181** | lowest |
| 1/16 | P1 | 989,855,745 | 11 | **989,855,734** | medium: gain 12 fails for the computed palettes (1,021,595,368 words < 2^30); g* in {11, 12, 13} expected |
| 1/16 | P2 | 989,855,745 | 4 | **989,855,741** | high: in-tree cap shows gain 5 impossible for every allocation in the product-one signed dictionary (at most 2,053,061,200 words) |

So the conjecture has two layers. Conjecture E (the first failure is attained by anchored product centres at level s*) is the structural claim and determines each integer as the optimum E_anch of a finite problem. The integers above are the current best values of that optimum; at rates 1/2, 1/4 and 1/8 the allocation problem is clearly not solved (the improvement history is 2,263; 1,236; 258,098 errors for the latest steps), so the true E_anch may lie below the endpoint by a fraction of the current gain, but, heuristically [H], not below e_0 - h*: a gain of a whole fibre needs #served <= sum over the R anchors of the largest signed-mode population, and the populations computed in tree (e.g. at most 1.19 x 10^9 for the top seven modes together at rate 1/2) make R * P_max < B plausible for every R, although I did not check every R. At rate 1/16 the window is a few errors.

### 5.2 Reasoning: why this family

1. **No other mechanism produces over-budget lists here.** At these error counts the agreement excess t - k is 0.034n, 0.031n, 0.016n, 0.016n (rates 1/2 .. 1/16). Pigeonhole lists C(n,t)/q^{t-k} are below 1 for q >= 2^158, so any over-budget list needs algebraic structure; the full-field shifted-cube family (AGG26) is excluded on these subgroups by Corvaja-Zannier (in tree, `oriented-fiber-list-bounds.md`); generic dimension-count lists have size floor((N-1)/r) = O(1). Only dyadic coset structures give exponentially many words (Section 4 of the theory note).
2. **Among dyadic structures, product type is the extremal base, and anchors are the extremal refinement (quotient-level evidence, Section 3).** At agreement m+1 on mu_8 and mu_16 at rate 1/2 the exhaustive enumeration finds the product classes as the **only** maximisers (715 at s = 16), and at rate 1/4 on mu_16 no non-degenerate centre beats the product class (273). At agreement m+2 the product class plus anchor sites (8) beats every rational centre (7) at s = 16; anchors are exactly the refinement used by the table witnesses. The local reason (Section 3.2): a maximal list at r = 1 needs the involutions g_R to be dihedral for most R, which forces the functional to be rational; non-dihedral involutions carry at most three pairs.
3. **The crossing level is forced by the budget.** R(s*/2) < B < R(s*) in every cell (e.g. rate 1/8: R(64) = 369,808,145 < 2^30 < R(128) = 4.17 x 10^18), so the coarser level cannot reach B and level s* reaches it only with a gain g < h*. The next finer level 2s* with a whole anchor fibre (Section 2.1) lands above the table endpoints in every cell: 511,705,089 (rate 1/2), 780,140,545 (1/4), 926,941,185 (1/8); at rate 1/16 the level-256 top mode (444,870,855) is below 2^30.
4. **Mixed or multi-class centres cannot add classes.** A centre fixes the root product c through its value pattern on every unreserved fibre, so candidates from different product classes or different reserved fibres never share a centre; sum classes (top-type rational) are smaller by a factor 2^{Omega(s)}.

### 5.3 What a safety proof would need, and why it should reach E_anch

Safety through E_anch - 1 means: at agreement k + 2h* - 1 + g* + 1 every centre has at most B codewords. A proof in three steps:

- **(A) Inverse theorem at gap eta = 2/s*.** Over-budget lists at agreement k + eta n are, after discarding O(1) members, pullbacks of quotient lists at level s* with a reserved fibre and anchor sites (agreement sets equal unions of h*-fibres except on the reserved fibres). This is the programme's Step A with "rational" replaced by "product type plus anchors"; the quotient-level results above show the replacement is necessary (rational type alone is beaten at r = 2, and ties with non-rational configurations occur at s = 8, k = 2).
- **(B) Quotient rigidity at s*.** On mu_{s*} the relevant locator equalities must transfer from characteristic 0 to the named fields. For s* = 64 the crude bound (2s)^{s/4} = 2^112 < P1, P2 already suffices; for s* = 128 the crude bound 2^256 fails, but the tree already proves the needed single-anchor equivalence on both named fields (`mu128-unit-ellipsoid-transfer.md`), and the quotient-level list maxima are finite computations of the kind done in Section 3.
- **(C) Allocation optimality.** A finite integer programme over signed-mode populations; the tree's gain-five cap at rate 1/16 on P2 is a complete instance (it bounds every allocation within the product-one dictionary).

Steps (B) and (C) are finite and in range. Step (A) is the open part; no counting, moment, interpolation or set-system method can supply it (no-go survey, Section 8 filter: magnitude-only and pairwise-overlap methods stop at Johnson; first-order interpolation stops at 1 - a_1(rho) = 0.310, 0.531, 0.681, 0.782, far below the conjectured radii 0.4661, 0.7187, 0.8576, 0.9219). It must use the multiplicative structure of mu_n, as the local involution argument of Section 3.2 does at small s.

### 5.4 Falsifiers

- A centre that is not an anchored product centre at level s* with more than B codewords at fewer than E_anch errors (refutes Conjecture E).
- At the quotient level: a non-rational centre beating the product class at agreement m+1 on mu_32 or mu_64 at rate 1/2 or 1/4 (would undercut reason 2).
- An allocation of the same family beating a table endpoint refutes only the numerical form; Conjecture E then predicts the improved value.


## 6. Scripts and outputs (all in `scripts/probes/structured_list_profile/`)

| File | Purpose |
|---|---|
| `staircase.py`, `staircase_table.py`, `staircase_tables.md` | exact class counts (Ramanujan formula + DP self-check), full plain staircase for all h |
| `budget_sweep.py` | plain first-failure bounds for the six budgets, comparison with the table |
| `anchor_profile.py`, `anchor_profile_{half,quarter,eighth,sixteenth}.out` | one-anchor list profile inside a window (Section 1.3) |
| `top_modes.py`, `top_modes_256.out`, `top_modes_h256.out`, `top_modes_s512.out` | largest signed-mode populations at levels 128 / 256 / 512 (Section 2.1) |
| `budget_anchor.py`, `ba_eighth_64.out`, `ba_half_40.out` | smallest number of modes K exceeding a budget, resulting gain (Section 2.1) |
| `verify_one_anchor.py`, `verify_one_anchor.out` | end-to-end check of the one-anchor (K = 1) construction with explicit centres over F_97 |
| `intree_copy/` | unmodified copies of the in-tree counters `probe_oriented_fiber_lists.py`, `probe_reciprocal_fiber_lists.py`, `probe_quarter_coset_lists.py` (imported with bytecode writing disabled) |
| `smallq.py` | field set-up, exact list evaluator for small quotients |
| `rational_classes.py` | rational-type class maxima for every (a, b) and their verified lists |
| `anchored.py`, `anchored.out` | product class plus spike sites at h = 1 |
| `mobius_cycles.py` | 2-cycles of Moebius involutions inside mu_s (P_nd = 3) |
| `rich_hyperplanes.py`, `s8_lines.py` | Python exhaustive recursion (s = 8), analysis of the s = 8 maximisers |
| `richc.c`, `richc2.c`, `richc3.c` | C versions: plain / degenerate-filtered / unforced counts; outputs `rc2_e7.*`, `rc2_e11.*`, `rc3_e7_p61.*`, `rc3_e7_p62.*`, `rc3_e11_p62.*` |
| `closure_search.py`, `cs_*.out` | randomised closure search (weak; found only generic lists) |
| `mca_near_capacity.py`, `mca_near_capacity.out` | circuit, list and KKH counts; MCA versus list budget sweep |

Aborted runs (incomplete, not used for any claim): `rich_16_8.out`, `rich_16_2.out`, `richc_16_8_p62.*` (pre-fix versions missing rich pencils), `rc2_e13.*` (lines, s = 16: memory blow-up at level 4).
