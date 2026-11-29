# The cubic benefit bound over C: exact small cases, a refuted pointwise form, and an exact method for two full fibres

Report for the Proximity Prize campaign, 2026-11-29. Labels: **PROVED**, **CONDITIONAL (on ...)**,
**CONJECTURED**, **REFUTED**, **COMPUTED** (exact computation, certified in characteristic 0 as
described in section 2.1). Every script is in `scripts/probes/cubic_benefit_char0/` (section 8). Nothing here is
kernel-checked. Section 7 lists the runs that were still open when this version was written.

## 0. Verdict

**Outcome: partial.** The characteristic-zero cubic benefit bound is not decided in general. In
its natural pointwise generalisation (score form) it is false, with an explicit infinite family; in
the form the MCA cells need it holds at every quotient length that could be decided exactly
(rate 1/4: n0 <= 32; rate 1/8: n0 <= 64), and at n0 = 64 (rate 1/4) everything except profiles
with at most one full fibre is excluded. The obstruction to a proof is identified precisely
(item 7). Details:

1. **Formulation (section 1).** For coprime P, Q in C[X] of degree m = max(deg P, deg Q), let r be
   the number of points of mu_n (n = 2^nu) among the roots of P, Q, P - Q. Benefit beta = r - 2m,
   root score S = 2r - 3m. With F(n, M) = the largest d <= M with odd part 1 or 3 and 3d <= n
   (the largest full-fibre degree, by the in-tree classification), the MCA report needs, for
   k = n/4 and k = n/8 and every m <= M = k - 2,
   `beta <= 3k/4 = F(n, M)` and `S <= 9k/4 = 3F(n, M)`.
   The score form implies the benefit form at the same M (PROVED, 1.4). Via pullbacks
   x -> x^{n/n0}, the instance at length n contains, for every quotient length n0 < n, the
   statement "for m0 <= n0/4 - 1 (resp. n0/8 - 1): S <= 9n0/16, beta <= 3n0/16 (resp. 9n0/32,
   3n0/32)" (PROVED, 1.3). The natural extremal function is R(n, m) = max r at exact degree m.

2. **Exact maxima (section 2, COMPUTED).**
   * n = 8: R = 3, 6, 7 (m = 1, 2, 3).
   * n = 16 (exhaustive, two independent programs): R(16, m) = 3, 6, 9, 12, 12, 15, 16 (m = 1..7).
     Benefit maximum F(16, m), score maximum 3F(16, m) for every m.
   * n = 32: R(32, m) = 3, 6, 9, 12, **14**, 18, **18**, 24 for m = 1..8 (complete);
     22 <= R(32,9) <= 25, 24 <= R(32,10), 26 <= R(32,11), 30 <= R(32,12) (two-full lower bounds).
   * The benefit form (pointwise, r - 2m <= F(n, m)) holds for every n <= 32 and every m
     (one profile at n = 32, m = 11 pending, section 7). Maximum benefit over all m: 2, 4, 8
     at n = 8, 16, 32 (the power map x^{n/4}).
3. **REFUTED: the pointwise score form** `2r - 3m <= 3F(n, m)`. On mu_32 there are exactly six
   classes of degree-5 maps with fibre profile (5,5,4) (two full fibres), e.g.
   `{0,1,3,16,19}, {5,10,11,23,26}, {6,13,22,27}`: r = 14, S = 13 > 12 = 3F(32,5), beta = 4 = F.
   Pulling back by x -> x^{2^j} gives S = 13n/32 > 3F(n, m) = 12n/32 at every n = 2^j 32,
   m = 5n/32. These do **not** refute the MCA instance (13n/32 < 9n/16, and degree 5n/32 is above
   n/8 - 2), and the benefit form survives with equality. Consequence: there is **no uniform
   principle "partial fibres never beat full fibres"**; a proof of the MCA instance must use the
   specific gap above 3n/16 (resp. 3n/32).
4. **The MCA instance holds for n0 <= 32 (COMPUTED)**: on mu_32 every map of degree <= 7 has
   S <= 18 = 9·32/16 and beta <= 6; in particular no degree-7 map has r >= 19 (this subsumes the
   in-tree exclusion of the (7,7,6) profile). **At n0 = 64 the rate-1/8 instance holds and every
   two-full profile of the rate-1/4 instance is excluded (COMPUTED, section 2.4)**: no two-full map
   of odd degree on mu_64 has a third fibre with 6 or more grid points, and at degree 14 the largest
   third fibre has 8; so (13,13,12), (14,14,12), (14,14,13), (15,15,c >= 11) and (7,7,6) do not
   exist.
   Equality cases (COMPUTED): at n0 = 32 the bounds beta <= 6, S <= 18 for m <= 7 are attained only
   by the two Galois classes of the x^2-pullback of the mu_16 cubic (m = 6); at n0 = 64, among full
   and two-full configurations of degree <= 15, beta = 12 and S = 36 are attained only by the two
   cubic-pullback classes (m = 12), as the conjecture predicts.
5. **New exact method (section 4.3, PROVED + COMPUTED).** For two full fibres A1, A2 the third
   fibre is exactly a level set of an explicit integer vector: with h = 1_A1 - 1_A2,
   `e_j(u) = sum_{s<nu-1} [h(j + 2^s u) + h(j - 2^s u)] + 2 h(j + n/2)` (u odd, mod sign) and an
   explicit root-of-unity exponent, Z_A1/Z_A2 takes equal values at zeta^j and zeta^j' iff the data
   agree. This uses only the multiplicative independence of the cyclotomic numbers 1 - zeta^u
   (u odd, mod sign) -- the same input as the in-tree parity lemma -- and the distribution
   relation. It turns the two-full-fibre problem into exact integer linear algebra with no
   finite-field accidents. Validated against both F_p censuses. Two-full census of mu_32
   (complete, |A3| >= 4: 997 classes) and mu_64 (complete, |A3| >= 6: 2318 classes), section 2.4.
6. **Structural lemmas (section 4, PROVED).** Reality: every extremal map can be taken real on the
   unit circle (its fibres are symmetric under x -> 1/conj(x); defect-1 extra roots lie on the
   circle). Twist inequality: for every semilinear symmetry alpha of mu_n, either the map is
   alpha-invariant or sum_i |S_i cap alpha(S_i)| <= 2m.
7. **Obstruction (section 5).** The parity lemma needs a constant ratio of two *full* locators on
   the test set. With a partial fibre the ratio equals a low-degree rational function V/U there;
   its values are not cyclotomic units. The extra roots do satisfy an exact S-unit condition
   (PROVED, odd-prime lemma), but they need not be torsion: in the extremal (6,6,3) map on
   mu_16 the three extra roots of P - Q are unimodular and not roots of unity (COMPUTED), so no
   "extra roots are torsion" lemma can rescue the descent; even for a linear extra factor the root
   is a non-torsion unimodular element of Q(zeta_32) with an odd prime denominator (193, 1889, 113
   in three exact reconstructions), so "S-unit rigidity" is false too. Profiles with at most one
   full fibre are the open core; at the first open length n0 = 64 they are (14,13,13) at m = 14
   and (15,14,12), (15,13,13), (14,14,13), (15,14,13), (15,14,14), (14,14,14) at m = 15 (for the
   benefit form alone: (15,14,14)). Their ramified sub-cases (a defect-1 fibre whose extra root
   is a grid point) are excluded exactly (section 2.4b); the generic sub-cases are out of reach of
   exhaustive search (about 2.4e10 orbit representatives for the full fibre) and of every exact
   method found here.

## 1. Formulation

### 1.1 Objects

`n = 2^nu`, `mu_n` the complex n-th roots of unity, written as exponents i <-> zeta^i. For coprime
P, Q in C[X], not both constant, m = max(deg P, deg Q) is the degree of f = P/Q : P^1 -> P^1. The
three fibres over 0, infinity, 1 have grid parts S1 = Z(P) cap mu_n, S2 = Z(Q) cap mu_n,
S3 = Z(P - Q) cap mu_n (pairwise disjoint) and r = |S1| + |S2| + |S3|. A Moebius change of the
target preserves m and permutes any three values to 0, infinity, 1, so r is "the number of grid
points on three fibres". Defects: delta_i = m - |S_i| >= 0, delta = 3m - r; benefit
beta = r - 2m = m - delta, score S = 2r - 3m = 3m - 2 delta.

R(n, m) := max r over maps of exact degree m. F(n, M) := max{d <= M : d in {2^a, 3·2^a}, 3d <= n};
by the in-tree classification (dyadic-full-fiber-degree-spectrum.md) three disjoint full fibres
of degree d exist iff 3d <= n and the odd part of d is 1 or 3, so F(n, M) = max{m <= M :
R(n, m) = 3m}.

Linear-algebra form (used by all programs): (S1, S2, S3) is realised at degree <= m iff the
r = #S1 + #S2 + #S3 rows (x^i ; 0), (0 ; x^i), (x^i ; -x^i) (x in S1, S2, S3 respectively,
i <= m) have rank < 2m + 2.

### 1.2 Where the statement comes from

In mca-threshold-law.md section 5 the cubic benefit bound (CBB) has the pencil core: for
coprime P, Q of degree m <= k - 2, `r - 2m <= 3k/4` (3+1 benefit) and `2r - 3m <= 9k/4`
(three-collinear root score; quarter-three-head-root-score.md defines S exactly this way),
needed at k = n/4 (P1 and P2 rate 1/4) and k = n/8 (P2 rate 1/8). For k >= 8,
F(n, k - 2) = 3k/4, attained by the mu_16 cubic composed with x^{k/4} (degree 3k/4, r = 9k/4).

### 1.3 Three forms, and the quotient reduction

* **Pointwise form** P(n, m): every map of degree m has beta <= F(n, m) and S <= 3F(n, m).
* **Threshold form** T(n, M): every map of degree m <= M has beta <= F(n, M) and S <= 3F(n, M).
  T(n, M) for all M is equivalent to P(n, m) for all m; T(n, M) for one M is weaker.
* **MCA instance** T(n, k - 2), k = n/4, n/8.

Pullback (PROVED): if f has degree m0 and r0 grid points on three fibres on mu_{n0}, then
f(x^{n/n0}) has degree (n/n0) m0 and (n/n0) r0 grid points on mu_n; beta and S scale by n/n0.
Hence T(n, n/4 - 2) implies, for every n0 < n with n0 | n: every map on mu_{n0} of degree
m0 <= n0/4 - 1 has S <= 9n0/16 and beta <= 3n0/16 (because (n/n0) m0 <= n/4 - 2 iff
m0 <= n0/4 - 2n0/n). Same at rate 1/8 with m0 <= n0/8 - 1, S <= 9n0/32, beta <= 3n0/32.
Every quotient length is therefore a finite test of the production statement.

### 1.4 Elementary facts (all PROVED)

1. *gcd reduction.* If (P, Q) realises (S1, S2, S3) at degree m and G = gcd(P, Q) has degree g, the
   reduced pair has degree <= m - g and loses at most g grid points, so beta and S do not decrease.
   Hence every linear solution with P, Q, P - Q nonzero certifies its benefit after reduction.
2. *Nondegeneracy.* If |S1|+|S2|+|S3| >= 2m + 2 and each |S_i| <= m, every nonzero solution has
   P, Q, P - Q nonzero.
3. *Generic value.* R(n, m) >= 2m + 1 when 2m + 1 <= n (dimension count plus 1 and 2).
4. *Score implies benefit.* If S <= 3F at threshold M then beta <= F at threshold M: for m >= F,
   r <= (3F + 3m)/2 gives r - 2m <= F + (F - m)/2 <= F; for m < F, beta <= m < F.
5. *Trivial ranges.* beta <= min(m, n - 2m), S <= min(3m, 2n - 3m). In the threshold form at the
   quotient level (bound F(n0, n0/4 - 1) = 3n0/16, resp. 3n0/32) every degree m <= F is trivial,
   so at n0 = 32 only m = 7 is nontrivial (rate 1/4), at n0 = 64 only m = 13, 14, 15 (rate 1/4)
   and m = 7 (rate 1/8). The pointwise form is nontrivial at every m strictly between two
   consecutive full degrees (at n = 64 and m <= 15: m = 5, 7, 9, 10, 11, 13, 14, 15).

## 2. Exact computations

### 2.1 Methods and certification

* **F_p search (`cbsearch3.c`, `search_small.py`).** WLOG fibre sizes a1 >= a2 >= a3 (Moebius).
  Write P = Z_A1 U, Q = Z_A2 V with deg U <= m - a1, deg V <= m - a2; the third fibre is the set
  of x outside A1 u A2 with Z_A1(x) U(x) = Z_A2(x) V(x), a hyperplane-incidence problem for the
  vectors (Z_A1(x) x^i | -Z_A2(x) x^j); with rho = Z_A1/Z_A2 maintained incrementally it is
  "rho constant", "rho on a line", "rho on a parabola", or a general hyperplane pencil, solved by
  anchoring (pigeonhole: at most s - a3min points lie off a solution). A1 runs over orbit
  representatives of the affine group i -> t i + b (t odd), which acts on characteristic-0
  configurations (rotation and Galois); A2 over all subsets of the complement. The prime is
  p = 2013265921. Every characteristic-0 configuration reduces to a valid F_p configuration, so
  the search is complete for characteristic 0.
* **Certification (`cb_lib.char0_rank`).** Each candidate is gcd-reduced and recounted, then its
  rank is computed at all n/2 Galois conjugates modulo a prime p' > 2H (H = Hadamard bound of
  the maximal minors under every complex embedding). Rank < 2m + 2 at every conjugate means
  every maximal minor lies in all primes above p', i.e. in p' Z[zeta_n], hence is 0 (its
  power-basis coordinates are bounded by H). Conversely a nonzero minor modulo one prime above
  p' is nonzero in Z[zeta_n]. No F_p-only candidate occurred at p = 2013265921 in any run.
  Completeness argument: a characteristic-0 configuration with r >= rmin has a conjugate with
  A1 a representative; at the leaf (A1, A2) its reduction lies on a reported hyperplane whose point
  set contains A3; every element of that F_p solution space vanishes on the reported points, so the
  post-processed class contains the original configuration; since every post-processed class was
  certified in characteristic 0, the maximum over certified classes is the characteristic-0
  maximum (an F_p accident absorbing a genuine configuration would have shown up as a failed
  certification).
* **Two-full lattice method (`twofull_lattice*.py`)**, section 4.3: exact, field-free.
* **Cross-validation.** At n = 16 the Python census and the C search give identical class lists
  for every m (73, 2+527, 7+245, 5+574, 1+12 classes for m = 3..7); the C search and the lattice
  method give identical two-full lists at n = 16 and n = 32 (10 and 997 classes).
  `certificates_cbb.py` re-certifies the quoted configurations independently (exact rank, a
  floating-point ratio check, and invalidity at degree m - 1).

### 2.2 Tables (COMPUTED)

R(n, m), the maximum number of grid points on three fibres of a degree-m map:

| m | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| n = 8 | 3 | 6 | 7 | 8 | | | | | | | | |
| n = 16 | 3 | 6 | 9 | 12 | 12 | 15 | 16 | 16 | | | | |
| n = 32 | 3 | 6 | 9 | 12 | 14 | 18 | 18 | 24 | 22-25 | >= 24 | >= 26 | >= 30 |

(For m = 9..12 at n = 32 the lower bounds are two-full configurations from the lattice census;
the upper bound at m = 9 is the counting bound 9+8+8 for profiles with at most one full fibre,
since the lattice census excludes (9,9,c) for c >= 5.)

Benefit r - 2m at each exact degree (the normalisation of the task), b(n, m) = R(n, m) - 2m:

| m | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| n = 16 | 1 | 2 | 3 | 4 | 2 | 3 | 2 | 0 | | | | |
| n = 32 | 1 | 2 | 3 | 4 | 4 | 6 | 4 | 8 | 4-7 | 4-8 | 4-8 (9 iff (11,10,10)) | 6-8 |

Maximum benefit over all degrees: 2 (n = 8), 4 (n = 16), 8 (n = 32, unless (11,10,10) exists),
each attained by the power map x^{n/4}. At n = 64 the maximum over m <= 15 is 12 (cubic pullback,
m = 12) unless the one-full profile (15,14,14) exists (benefit 13); every other way to exceed 12
is excluded by the two-full census and the full-fibre classification.

Maxima over m' <= m (threshold forms), with F = F(n, m):

| n | m | max beta | F | max S | 3F |
|---|---|---|---|---|---|
| 16 | 1..7 | F | | 3F | |
| 32 | 4 | 4 | 4 | 12 | 12 |
| 32 | **5** | 4 | 4 | **13** | **12** |
| 32 | 6, 7 | 6 | 6 | 18 | 18 |
| 32 | 8, 9 | 8 | 8 | 24 | 24 |
| 32 | 10 | 8 | 8 | 24 (pending (10,9,9)) | 24 |

### 2.3 The extremal configurations

* **n = 16, m = 6, r = 15**: one class, (6,6,3) `{0,1,2,4,9,12}, {3,7,8,10,11,15}, {5,13,14}`,
  score 12 = 3F, stabiliser {id, i -> 9i}. The three non-grid roots of P - lambda Q are on the
  unit circle (arguments 2.8927, 8.9586, 13.5998 in units of 2 pi/16) and are not roots of unity.
* **n = 16, m = 7, r = 16 = n**: 12 classes, profiles (7,5,4) (3) and (7,6,3) (9).
* **n = 32, m = 5, r = 14**: exactly six classes, all (5,5,4) with stabiliser of order 2
  generated by i -> 17i + 16 (Galois sigma: zeta -> -zeta, composed with negation):
  `{0,1,3,16,19},{5,10,11,23,26},{6,13,22,27}`; `{0,1,3,16,27},{2,5,18,21,25},{9,10,13,26}`;
  `{0,1,2,4,17},{5,6,14,21,22},{8,9,18,25}`; `{0,1,2,6,17},{7,11,12,23,27},{9,14,25,26}`;
  `{0,1,4,6,17},{12,15,26,28,31},{13,14,24,29}`; `{0,1,2,10,17},{7,8,13,23,29},{6,9,14,25}`.
  At r = 13 there are 328 classes ((5,5,3): 273, (5,4,4): 55).
* In all six (5,5,4) classes the fifth point of the third fibre is on the unit circle and not a
  grid point (arguments 6.16265, 2.05281, 4.83735, 7.16265, 30.94719, 28.56020 in units of
  2 pi/32). The same few fractional parts (.16265/.83735, .05281/.94719, .56020/.43980) recur
  as extra roots of the (5,4,4) classes: a handful of special unimodular numbers, up to rotation
  and conjugation, serve as the non-grid fibre points of many configurations.
* **n = 32, m = 7**: no class with r >= 19; r = 18 is attained by 15 two-full (7,7,4) classes, e.g.
  `{0,1,3,8,9,16,24}, {2,5,10,18,21,26,27}, {11,13,14,30}`.
* Every extremal (maximum-r) class above except some at (16, 7) has the sigma-type symmetry
  i -> (1 + n/2) i + b, b even, i.e. after a rotation the map is defined over Q(zeta_{n/2})
  (COMPUTED observation; it fails for many non-extremal excess classes).

### 2.4 Two-full census of mu_64 (COMPUTED, exact)

`twofull_lattice5.py 64 6 12` in 8 parallel parts, merged by `merge_twofull.py`
(`runs/twofull64_summary.txt`): all two-full configurations on mu_64 with |A3| >= 6, 2318 classes.
The 8 test sets whose kernel exceeded the enumeration dimension 12 (dimension 13 each; all built
from cosets of the order-4 subgroup {0,16,32,48}, e.g. {0,1,16,32,33,48}) were closed separately by an
exhaustive chunked enumeration (`extended_leaves.py`, `runs/extended64.log`): they contribute only
even degrees, with |A3| <= 16, and add degrees 26 and 28 with |A3| = 6; nothing of odd degree.
So the census is **complete for |A3| >= 6**:

| m | a3 = size of A3 (classes) | max r | two-full score | 3F(64, m) |
|---|---|---|---|---|
| 6 | 6 (10, cubic pullbacks) | 18 | 18 | 18 |
| 8 | 8 (45 full), 6 (20) | 24 | 24 | 24 |
| 10 | 8 (6), 6 (99) | 28 | **26** | 24 |
| 12 | 12 (2 full), 8 (111), 6 (230) | 36 | 36 | 36 |
| 14 | 8 (15), 6 (203) | 36 | 30 | 36 |
| 16 | 16 (5), 12 (2), 8 (442), 6 (322) | 48 | 48 | 48 |
| 18, 20, 22, 24 | max 8, 8, 8, 12 | 44, 48, 52, 60 | 34, 36, 38, 48 | 48 |
| 26, 28 | max 6 (extended test sets only) | 58, 62 | 38, 40 | 48 |

**No two-full configuration of odd degree has |A3| >= 6.** Every class with |A3| >= 8 is an
x^2-pullback (antipodally closed); no third fibre of size 7 occurs; primitive classes occur only
with |A3| = 6 (in the main census 3 at m = 10, 1 at m = 14, 3 at m = 16, 4 at m = 18, all with a
sigma-type element in their stabiliser; the |A3| = 6 classes found only at the 8 extended test sets
were not classified further). Among classes with |A3| >= 6 the only ones beating 3F(64, m) are the
six (10,10,8) x^2-pullbacks of the (5,5,4) family (section 3). (Two-full classes with |A3| <= 5 are
not enumerated at n = 64; they can beat 3F(64, m) only at m = 5, as the embedded (5,5,4) family
does.)

Independent re-certification: 14 census classes (all six (10,10,8), a primitive (10,10,6) and
seven (14,14,8)) were re-checked with the rank-at-all-conjugates certificate of 2.1; all valid.
Consistency between the two censuses: the x^2-pullback classes on mu_64 with |A3| = 2c match the
mu_32 classes with |A3| = c one for one: (8,8,8) 45 = (4,4,4) 45; (10,10,8) 6 = (5,5,4) 6;
(12,12,8) 111 = (6,6,4) 111; (12,12,12) 2 = (6,6,6) 2; (14,14,8) 15 = (7,7,4) 15;
(16,16,8) 442 = (8,8,4) 442; (16,16,12) 2 = (8,8,6) 2; (16,16,16) 5 = (8,8,8) 5;
(18,18,8) 10 = (9,9,4) 10; (20,20,8) 165 = (10,10,4) 165; (22,22,8) 3 = (11,11,4) 3;
(24,24,8) 190 = (12,12,4) 190; (24,24,12) 1 = (12,12,6) 1.

Cross-check with the tree: quarter-three-head-root-score.md reports, for the order-64 "prefix"
family (two monic degree-15 endpoints whose root sets are unions of exponent cosets of sizes
8, 4, 2, 1, i.e. two full fibres of odd degree 15), a largest third fibre of four points over the
first production prime. Our census says every odd-degree two-full configuration on mu_64 has a
third fibre of at most 5 grid points over C, consistent with that finite-field value.

Consequences for the MCA instance at quotient length 64 (COMPUTED):
* every two-full profile in the open list is excluded: (13,13,12), (14,14,12), (14,14,13),
  (15,15,c) for c >= 11 do not exist; at rate 1/8 (m <= 7) the profile (7,7,6) does not exist;
* hence **the rate-1/8 instance holds at n0 = 64** (m <= 7: S <= 18, beta <= 6; profiles with
  r >= 20 at m = 7 are two-full or full);
* at rate 1/4 the benefit form reduces to the single one-full profile (15,14,14), and the score
  form to the one-full and zero-full profiles (14,13,13) at m = 14 and (15,14,12), (15,13,13),
  (15,14,13), (15,14,14), (14,14,13), (14,14,14) at m = 15 -- all OPEN (no exact method; an F_p
  search would need about 2.4e10 orbit representatives for A1).

### 2.4b Ramified one-full configurations (COMPUTED, exact)

The linearisation of 4.3 holds verbatim for multisets: if a fibre of defect 1 has its extra root
at a grid point (a double root, i.e. the fibre is ramified there), then P = Z_A1 and
Q = c Z_A2 (X - b) with b in A2 is again a pair of "full" locators, h = 1_A1 - 1_A2 - delta_b has one
entry -2, and the third fibre is a class of the integer data. `twofull_ramified.py` enumerates
these (same DFS, leaves accept exactly one entry -2). Validation: at n = 32 (|A3| >= 4) it finds
exactly 7 classes at m = 5, profile (5,4,4) with a double root in a 4-fibre, and they are exactly
the 7 of the 55 one-full (5,4,4) classes of the F_p census whose extra root is a grid point
(section 5.1). On mu_32 ramified classes with |A3| >= 4 exist for every m = 4..13, always with
|A3| = 4.

Doubly ramified variant (`twofull_ramified2.py`: two double grid roots, one in each of the first
two fibres, profile (m-1, m-1, .), or both in the second, profile (m, m-2, .)): validated at n = 16
(30 classes, all certified in characteristic 0 by the rank method; the 6 with benefit >= 2 are
exactly census classes). On mu_32 (|A3| >= 4) the third fibre has 4 points at every odd degree
and at most 6 (8 at m = 8) at even degree.

**mu_64, |A3| >= 10 (COMPUTED, complete): there is no ramified configuration.** The DFS visited
about 1.4e7 nodes and 6,564,225 test sets of size >= 10 with nonzero kernel (dimension <= 5), and
no kernel vector of the required shape exists (`runs/ram64_t10_p*.log`, `summarize_ramified.py`).
Consequence: in the open profiles (14,13,13), (15,14,12), (15,14,13), (15,14,14) on mu_64 the
extra root of every defect-1 fibre must be a non-grid point; the ramified sub-case is excluded.
The doubly ramified variant at mu_64 (covering (15,13,13) with two double grid roots in one fibre
and (14,14,13), (14,14,14) at m = 15 with a double grid root in each 14-fibre):
`runs/ram2_64_t10_p*.log` (result in section 7).

### 2.5 Consistency with the tree

* Full fibres: every full configuration found has degree 2^a or 3·2^a with 3d <= n, as the
  in-tree classification requires (n = 16: degrees 1-4; n = 32: 1, 2, 3, 4, 6, 8; n = 64 census:
  6, 8, 12, 16 among |A3| >= 6). The census at n = 16 reproduces the in-tree counts of cubic
  classes (two Galois classes).
* quarter-three-heads-32-fibers.md excludes the (7,7,6) profile on mu_32 by a septic census in
  characteristic > 2^118; here no degree-7 map on mu_32 has r >= 19 at all (characteristic 0).
* mca-threshold-law.md section 2.2 lists as the open finite test on mu_64 "no map of degree
  <= 15 with 2r - 3m >= 37" and says two-full profiles are excluded while "profiles with at most one
  full fibre: (14,13,13), (15,14,12), (15,13,13), (14,14,13), ..." remain. The census of 2.4 confirms
  the two-full exclusion independently (exact, field-free) and identifies the complete remaining
  list (section 0, item 7).
* quarter-three-head-root-score.md (order-64 prefix family): see 2.4.

## 3. The refutation and what it does not refute

REFUTED: the pointwise score form P(n, m) at (n, m) = (32, 5), hence the threshold form
T(32, 5), and by pullback T(2^j 32, 5·2^j) for every j >= 0 (score 13·2^j against 12·2^j).

**Field-free certificate.** For A1 = {0,1,3,16,19}, A2 = {5,10,11,23,26} on mu_32 the identity of
section 4.3 gives, at each of the four points j = 6, 13, 22, 27, the same data
e_j = (-2, 1, 0, -1, -1, 0, 1, -2) on the generators 1 - zeta^u, u = 1, 3, 5, ..., 15, and
w_j = 30, i.e.

    Z_A1/Z_A2 (zeta^j) = zeta^30 (1-z)^-2 (1-z^3) (1-z^7)^-1 (1-z^9)^-1 (1-z^13) (1-z^15)^-2,  z = zeta_32,

for all four j. This direction uses only the distribution and sign identities (no independence
theorem), so the existence of the degree-5 map Z_A1 - lambda Z_A2 with grid fibres of sizes 5, 5, 4
is verified by integer arithmetic alone; the exact rank certificate and a floating-point check
(`certificates_cbb.py`) agree. The other points have different data (e.g. j = 2:
(1, -3, -2, -1, -2, -3, -2, 0), w = 1).

Not refuted, and why: in the threshold form at M = n/4 - 2 the cubic pullback gives
S = 18n/32, above the family's 13n/32; at the rate-1/8 instance the family's degree 5n/32 exceeds
n/8 - 2. The benefit form survives everywhere tested (equality beta = 4 = F at (32, 5)).

What it shows: the excess of the (5,5,4) family over the full-fibre score at its degree is one
unit at the bottom level. It is a two-full configuration with a defect-1 third fibre at a degree
just above a full degree (5 = 4 + 1, with 4 = n/8). The MCA-critical analogue is the profile
(3n0/16 + 1, 3n0/16 + 1, 3n0/16) just above the cubic degree: (7,7,6) on mu_32 does not exist
(section 2.2), and (13,13,12) on mu_64 does not exist (section 2.4: no odd-degree two-full map on
mu_64 has a third fibre of size >= 6). The (5,5,4) family is sporadic at its own level: there is no
(9,9,8) on mu_64 either.

## 4. Structural results

### 4.1 Reality lemma (PROVED)

For a polynomial P of degree <= m put P#(X) = X^m conj(P)(1/X). For |x| = 1, P#(x) = x^m conj(P(x)),
so P# vanishes on the same grid points as P. Hence the solution space V of a configuration is
stable under the conjugate-linear involution (P, Q) -> (P#, Q#), so V is the complexification of
its fixed real form. A fixed pair satisfies f(x) = conj(f(x)) for |x| = 1: **f is real on the unit
circle**. Choosing a fixed element (and gcd-reducing) loses no benefit, so every extremal map may
be taken real on the circle. Consequences: each fibre over a real value is invariant under
x -> 1/conj(x); non-grid fibre points lie on the circle or come in inversion pairs; for a fibre of
defect 1 the extra point lies on the unit circle; for two full fibres of equal size m on the circle,
Z_A1(x)/Z_A2(x) has constant argument (mod pi) on the circle, since x - a = -x a conj(x - a).
Check (`check_reality.py`): all 1,825 certified maps at n = 16 and n = 32 (m = 5 run) have
one-dimensional solution spaces and are real on the circle (|Im f| <= 5e-10 at random points);
the off-circle extra roots found always come in pairs t, 1/conj(t).

### 4.2 Twist inequality (PROVED)

Let alpha be a semilinear symmetry of mu_n (composition of x -> cx and a Galois automorphism
sigma_t). For a map f = P/Q put N = P Q^alpha - P^alpha Q (degree <= 2m). N vanishes on
S1 cap alpha S1, S2 cap alpha S2, S3 cap alpha S3. Hence either f^alpha = f (and then
alpha(S_i) = S_i for each i), or `sum_i |S_i cap alpha(S_i)| <= 2m`. For alpha = sigma
(zeta -> -zeta) this reads r_E + 2 pi_O <= 2m (r_E = grid points of even exponent, pi_O = antipodal
pairs of odd exponent inside one fibre). Averaged over alpha the left side is sum |S_i|^2/n, far
below 2m, so only alpha with many fixed points bite; the inequalities are compatible with every
profile in the open list (checked by hand for (14,13,13) on mu_64).

### 4.3 Exact linearisation of two full fibres (PROVED, given the independence theorem)

Let A1, A2 be disjoint, |A1| = |A2| = m, h = 1_A1 - 1_A2, and j outside A1 u A2. Then
Z_A1(zeta^j)/Z_A2(zeta^j) = prod_a (1 - zeta^{a-j})^{h(a)} (the factors zeta^j cancel since
sum h = 0). Distribution: for k = 2^s w (w odd), 1 - zeta^k = prod_{u : 2^s u = k} (1 - zeta^u), all
u odd. Sign: 1 - zeta^{-u} = -zeta^{-u}(1 - zeta^u). Hence

    Z_A1/Z_A2 (zeta^j) = zeta^{w_j} prod_{u odd mod sign} (1 - zeta^u)^{e_j(u)},
    e_j(u) = sum_{0 <= s <= nu-2} [h(j + 2^s u) + h(j - 2^s u)] + 2 h(j + n/2),

with an explicit w_j mod n (`twofull_lattice.setup`: rho). **Theorem (independence)**: the n/4
numbers 1 - zeta^u (u odd mod sign) are multiplicatively independent modulo roots of unity (the
log-sine matrix is invertible: nonvanishing of L(1, chi); this is exactly the input of the in-tree
parity lemma, production-ratio-lifting.md). Therefore

    Z_A1/Z_A2 (zeta^j) = Z_A1/Z_A2 (zeta^j')   <=>   e_j = e_j' and w_j = w_j' (mod n).

So the third fibre of a two-full map is a class of integer "ray sums" of h (the sum of h over the
2-adic ray j + {+-2^s u}). The search fixes a test set T inside A3, computes the rational kernel
of the integer conditions on h (incrementally, modulo a prime for pruning: rank mod p <= rank
over Q), and enumerates the {0, +-1} vectors of the kernel; such a vector is an exact solution
because |A h| is far below the prime. Normalisation of T: rotate and multiply so that 0 and 2^s
lie in A3 and A3 lies in 2^s Z/n, s the least 2-adic valuation of a difference in A3.

### 4.4 What the in-tree parity lemma gives for two full fibres (PROVED, from the in-tree lemma)

If A3 has >= 3 points of one exponent parity, A1 and A2 are antipodally closed on the other
parity; if it has >= 3 of each, A1, A2 (hence A3) are globally antipodal and the map is a pullback
by x^2. For odd m the second case is impossible, so one parity class of A3 has <= 2 points; with
>= 5 test points in one class mod 4 the odd parts of A1, A2 are unions of quarter-rotation orbits.
One further level works with sigma_{1+n/4}, which fixes the class 0 mod 4, negates 2 mod 4 and
maps quarter-orbits of odd points to themselves; below that the required invariance of the higher
parts is not available, which is why the in-tree full-fibre proof needs all three fibres as testers.

## 5. Proof attempts and the obstruction

### 5.1 Dyadic descent with partial fibres

Write P = Z_S1 U, Q = Z_S2 V with u = deg U, v = deg V small. On the test set S3,
Z_S1/Z_S2 = V/U. Applying sigma at an even test point gives Phi(x) = Psi(x), where
Phi = R/R^sigma is a product over odd grid points of (x - a)^{w(a)} (w = antisymmetrised
indicator: the failure of antipodal closure) and Psi = (V U^sigma)/(U V^sigma) has degree
<= u + v. Neither has a pole on S3 cap E. The degree count gives: either Phi = Psi identically --
then deg Phi <= u + v, i.e. the odd parts of S1, S2 are antipodally closed up to u + v pairs -- or
`|S3 cap E| <= deg Phi + u + v`, where deg Phi = (1/2) sum_odd |h(a) - h(a + n/2)| counts the
antipodal failures of h = 1_S1 - 1_S2 (PROVED; checked on every certified configuration at n = 16
and n = 32, all orderings of the fibres and both parity classes, 21,900 checks, no violation,
`check_partial_parity.py`). This is the adaptation of the parity lemma to partial fibres asked for
in the task ("antipodal failures cost benefit"). It is far weaker than the multiplicative version
(three test points suffice there): for (14,13,13) on mu_64 the right side can be about 13 + 1
against |S3 cap E| about 6, no contradiction. The multiplicative version fails because
Psi(x)/Psi(y) is not a cyclotomic unit. The twist inequality of 4.2 was checked in the same way
on every certified configuration and every alpha (`check_twist.py`, no violation).

**Odd-prime lemma (PROVED).** If V(x) lies in one coset c O_S^* (S = the prime above 2) for all x
in a test set T with |T| >= deg V + 1, then for every root beta of V and every x in T the ideal
(x - beta) has odd part equal to the inverse of the odd denominator of beta. Proof: distinct
2-power roots of unity are distinct modulo every odd prime, so each integral root is congruent to
at most one test point, and a test point congruent to a root would have strictly larger valuation
than the others. Thus the extra roots have S-unit differences with all test points. Exact check
(`check_oddprime.py`) for the reconstructed beta below: the odd part of N(x - beta) is 1/193 at
all four test points; it is also 1/193 at 12 further grid points, while squares of other split
primes (31, 97, 127, 257, 353) appear at the rest, so the lemma's conclusion is sharp but carries
no rigidity.

**No torsion rescue (COMPUTED).** One would like "extra roots are roots of unity", which would turn
a partial configuration into a full one on a larger grid. It is false: in the (6,6,3) map on mu_16
the extra roots of P - Q satisfy the odd-prime conclusion at all 12 points of S1 u S2 and are
unimodular non-roots of unity (no root of unity of order <= 5000).

**No S-unit rigidity for linear defects either (REFUTED, COMPUTED).** The weaker hope "if V is
linear (beta in K) and x - beta lies in one coset of the S-units for >= 4 test points, then beta is
0 or a root of unity" is false: in 48 of the 55 one-full (5,4,4) classes on mu_32 (degree 5,
r = 13) the extra roots of the two defect-1 fibres are unimodular and not torsion (in the other 7
one extra root is a grid point, i.e. a ramified grid fibre). Non-torsion is rigorous here: the
solution spaces are one-dimensional, so the map and the root of the linear factor V lie in
K = Q(zeta_32), whose roots of unity are exactly mu_32, i.e. the grid. Exact reconstruction from all Galois
conjugates modulo a 121-bit prime, verified modulo a second prime (`beta_exact.py`), gives, e.g.,
for `{0,1,2,10,23}, {4,8,20,29}, {6,16,25,30}`

    beta = (1/193)(-40 + 58 z + 51 z^2 - 45 z^3 + 17 z^4 - 15 z^5 + 70 z^6 - 5 z^7 - 41 z^8
                   - 66 z^9 - 78 z^10 - 22 z^11 - 26 z^12 + 57 z^13 - 73 z^14 + 19 z^15),  z = zeta_32,

and denominators 1889 and 113 for two other classes; the extra root gamma of the other defect-1
fibre has denominators 257, 4481, 257 in the same three classes. All denominators are primes
q = 1 mod 16, split in K. Since |sigma(beta)| = 1 for every embedding, beta is infinity modulo some
prime above its q, so modulo that prime the defect-1 fibre of Q becomes a full fibre through the
point infinity: the partial fibres are governed by primes of moderate size (the same range where
finite-field accidents are abundant, transfer-identities.md), not by the cyclotomic units that
control full fibres.

### 5.2 abc, Mason-Stothers, Wronskians

Mason-Stothers bounds the degree by the number of distinct roots of PQ(P - Q) minus one: a lower
bound on roots, not an upper bound on grid roots. The Wronskian identity
x Z_C Z_D W(P,Q) = -n UV on S1, +n UV on S2, 0 elsewhere (Z_D the locator of the unused grid
points) is an interpolation identity on mu_n only when deg(x Z_C Z_D W) <= n - 1, i.e. when
#S1 + #S2 >= 2m: it degenerates exactly when S1 or S2 is partial, so it carries no power-sum
information. Every such identity holds in F_p, where accidents exist in profusion
(transfer-identities.md), so no characteristic-free argument can prove the bound; the arithmetic
input (independence of cyclotomic units, used in 4.3) is exactly what partial fibres destroy.

### 5.3 Consequences for a proof

The refutation of section 3 shows that partial configurations do beat full ones at some degrees,
so any proof of the MCA instance must be specific to the range above 3n/16 (resp. 3n/32). For
two-full profiles the problem is now decidable at each n by section 4.3; the open core consists of
profiles with at most one full fibre, where no exact linearisation is known.

## 6. The right extremal function, and the corrected conjecture

**What the data say (COMPUTED).** Write B*(n, M) = max_{m <= M} (R(n, m) - 2m) and
S*(n, M) = max_{m <= M} (2R(n, m) - 3m).

* Benefit: B*(n, M) = F(n, M) for every n <= 32 and every M (pending the one-full profile
  (11,10,10) at n = 32, which would give 9 > 8 = F). So the normalisation asked for is right:
  **c(n) = F(n, M), i.e. 3n/16 at M = n/4 - 2** (attained by the cubic pullback). B* = F is
  attained by full fibres at every M, and for 5n/32 <= M < 3n/16 also, with equality but not
  more, by the (5,5,4) pullbacks.
  At n = 64 and m <= 15 the pointwise benefit bound is reduced (two-full census) to the two
  one-full profiles (11,10,10) and (15,14,14).
* Score: S*(n, M) = 3F(n, M) except on 5n/32 <= M < 3n/16 at n >= 32, where S* >= 13n/32 =
  3F + n/32 (pullbacks of the (5,5,4) family). No other exception for n <= 32 at any M
  computed (M <= 10 at n = 32 pending (10,9,9)); none among two-full configurations at n = 64.
  The (5,5,4) family is sporadic at its level: on mu_64 no odd-degree two-full map has
  |A3| >= 6, so there is no (9,9,8) or (13,13,12).

**Two-full fibres (CONJECTURED from n <= 64).** For odd m a two-full configuration has |A3| <= 5
(<= 4 at n <= 32); every two-full configuration with |A3| >= 7 is an x^2-pullback or full (no third
fibre of size 7 occurs at all, and every one of size >= 8 is a pullback, at n = 32 and n = 64).
Under this statement two-full configurations never beat the cubic in the MCA range.

## 6b. Corrected conjecture

**CBB-MCA (CONJECTURED, open for n0 >= 64).** For every n0 = 2^nu and every map of degree
m0 <= n0/4 - 1 on mu_{n0}: S <= 9n0/16 and beta <= 3n0/16, with equality in the score only for the
cubic pullback; for m0 <= n0/8 - 1: S <= 9n0/32, beta <= 3n0/32.

**Pointwise benefit (CONJECTURED; true for n <= 32 up to one pending profile):**
r - 2m <= F(n, m) for every map of degree m on mu_n.

**Pointwise score, corrected (CONJECTURED, data n <= 32):** 2r - 3m <= 3F(n, m), except that for
5n/32 <= m < 3n/16 the right side is 13n/32 (the (5,5,4) pullbacks); further exceptions would show
up first in the n = 64 census.

## 6c. Recommendations for the campaign

1. TR+ of mca-threshold-law.md (section 2.0) is stated at the threshold M = k - 2 and is not
   affected. But the heuristic behind it ("CBB extends the full-fibre spectrum to partial fibres")
   is false as a general principle: at the threshold M = 5 on mu_32 (and its pullbacks) partial
   fibres beat the best full fibres in the score. Any proof strategy for TR+ that would apply
   equally at every threshold is therefore wrong; it must use M = k - 2 (the gap above 3k/4).
2. The cyclotomic-unit linearisation (section 4.3) decides every two-full-fibre question exactly
   and cheaply in characteristic 0 (mu_64 in about 3 minutes on 8 cores). It applies verbatim to
   any question about locator ratios of grid sets being constant on a test set, e.g. the
   two-endpoint families of quarter-three-head-root-score.md and the full-fibre censuses, and
   replaces finite-field searches plus norm transfer for those.
3. The open core of CBB at the first nontrivial length is the seven one-full / zero-full profiles
   listed in section 0, item 7. A useful next step is an exact method for one full fibre: the
   defect-1 extra roots are unimodular elements of Q(zeta_n) with split odd prime denominators,
   so a search organised by the denominator prime q (equivalently, by full configurations through
   infinity modulo q) is the natural candidate.

## 7. Runs still open at the time of writing, and runs not done

* `runs/i32m10r28_c*.txt` (cbsearch4, 12 chunks): n = 32, m = 10, profile (10,9,9)
  (score 26 > 24 = 3F if it exists; the only profile with r >= 28 at m = 10 not excluded by the
  two-full census).
* `runs/i32m11r31_c*.txt` (cbsearch4, 12 chunks): n = 32, m = 11, profile (11,10,10)
  (benefit 9 > 8 = F if it exists; the only profile with r >= 31 at m = 11 not excluded).
* Not done: a two-full census of mu_128 (`twofull_lattice6.py 128 7`) was started and stopped:
  at n = 128 many test sets of size 5 keep kernels of dimension 10-12 (test sets concentrated in
  one parity class, where the parity lemma leaves the other class free), and the estimated cost
  was about 4 hours on 10 cores. Pruning by the parity lemma (configurations whose third fibre has
  >= 3 points of each parity are x^2-pullbacks, already classified at n = 64) would make it
  feasible, at the price of depending on the descent lemma and not only on the independence
  theorem.
* Not done: exact R(32, 9) and R(32, 10) (only bounds are given); the one-full and zero-full
  profiles at n0 = 64 (section 2.4).
* Not completed: the mu_64 two-full census with |A3| >= 5 (`twofull_lattice5.py 64 5`, stopped
  to free CPU; 40 test sets of size 5-6 have kernels of dimension > 12). It would decide whether
  an odd-degree two-full map on mu_64 can have exactly 5 third-fibre grid points; 7 of the 40 large
  test sets were enumerated and gave none (`runs/extended64_t5.log`).

## 8. Scripts and reproduction

All exact; no floating point is used for any claim except the cross-checks named as such.
Typical commands (from this directory):

    python3 search_small.py 16                       # n = 8, 16 census (about 70 s)
    gcc -O3 -march=native -o reps reps.c && gcc -O3 -march=native -o cbsearch3 cbsearch3.c
    ./reps 32 7 > reps_32_7.txt                      # affine-orbit representatives
    ./run_chunks.sh 32 7 19 reps_32_7.txt 12 g32m7r19   # m = 7, r >= 19 (12 x ~10 min)
    python3 post.py 32 7 2013265921 <g> runs/g32m7r19_c*.txt
    python3 twofull_lattice3.py 32 4                 # two-full census mu_32 (~35 s)
    for p in 0..7: python3 twofull_lattice5.py 64 6 12 8 $p ; python3 merge_twofull.py 64 6 8
    python3 extended_leaves.py 64 6 12               # closes the 8 extended test sets
    python3 -I certificates_cbb.py                   # re-certify quoted configurations
    python3 check_twist.py 16 6 runs/f16_m6.txt      # lemma checks (also check_partial_parity.py)
    python3 beta_exact.py "$(cat sel544.json)"       # exact extra roots of (5,4,4) maps

| File | Purpose |
|---|---|
| `cb_lib.py` | primes, F_p linear algebra, configuration matrices, characteristic-0 rank certificate, canonical forms, F(n, M) |
| `search_small.py` | exhaustive Python census (n = 8, 16) |
| `reps.c` | orbit representatives of k-subsets of Z/n under i -> t i + b |
| `cbsearch.c`, `cbsearch2.c`, `cbsearch3.c`, `cbsearch4.c` | F_p search (four versions, identical output on all test cases; v4 adds pigeonhole rejection at D = 2, 3 leaves, about 5x faster) |
| `run_chunks.sh`, `run_chunks4.sh` | parallel drivers for cbsearch3 / cbsearch4 |
| `post.py` | reconstruct, gcd-reduce, canonicalise and certify cbsearch hits |
| `twofull_lattice.py` ... `twofull_lattice6.py` | exact two-full census (cyclotomic-unit linearisation); v1-v3 serial, v4-v6 parallel; identical results where compared (n = 16, 32) |
| `merge_twofull.py`, `merge_twofull6.py` | merge parallel parts, summaries, MCA-instance checks |
| `extended_leaves.py` | exhaustive {0,+-1} enumeration at test sets with large kernels |
| `twofull_ramified.py`, `twofull_ramified2.py`, `summarize_ramified.py` | exact census of ramified configurations (one, resp. two, double grid roots) |
| `symm.py`, `analyze_m5.py`, `analyze_stab.py`, `byfull.py` | symmetry groups, statistics |
| `explore_166.py`, `extra_roots.py`, `beta_exact.py` | extra (non-grid) roots: numerics and exact reconstruction |
| `check_twist.py`, `check_partial_parity.py`, `check_reality.py`, `check_oddprime.py` | verification of the lemmas of 4.1, 4.2, 5.1 and the odd-prime lemma |
| `certificates_cbb.py` | standalone re-certification of the quoted configurations |
| `certificates_554_integer.json` | integer (field-free) certificates (e-vector, w) for all six (5,5,4) classes |
| `cbb_results_summary.json` | machine-readable summary of the main numbers |
| `runs/` | raw outputs and logs |

Not treated: the planar-quartet form of CBB (meeting excess <= 3D + 3k/4) -- nothing here bears
on it beyond the general remarks of section 5.
