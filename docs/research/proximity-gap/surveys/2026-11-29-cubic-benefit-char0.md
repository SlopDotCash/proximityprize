# The cubic benefit bound over C: exact small cases, a refuted pointwise form, and an exact method for two full fibres

Report for the Proximity Prize campaign, 2026-11-29. Labels: **PROVED**, **CONDITIONAL (on ...)**,
**CONJECTURED**, **REFUTED**, **COMPUTED** (exact computation, certified in characteristic 0 as
described in section 2.1). Every script is in `scripts/probes/cubic_benefit_char0/` (section 8). Nothing here is
kernel-checked. Section 7 lists the runs that were still open when the first pass was written;
all runs of the second pass have finished or were stopped (section 9).

## 0. Verdict

**Outcome: partial.** The characteristic-zero cubic benefit bound is not decided in general. In
its natural pointwise generalisation (score form) it is false, with an explicit infinite family; in
the form the MCA cells need it holds at every quotient length that could be decided exactly
(rate 1/4: n0 <= 32; rate 1/8: n0 <= 64), and at n0 = 64 (rate 1/4) everything except profiles
with at most one full fibre is excluded. The obstruction to a proof is identified precisely
(item 7). A second pass (section 9) adds: the production-form statement at n = 64 reduces to the
single profile (14,13,13) and its benefit part holds exactly (max benefit 12 for m <= 14); a
level-1 parity lemma for two full fibres (PROVED, verified, sharp); a reduction lemma for
defect-1 extra roots (PROVED, verified exactly); and the explicit form b = zeta^k conj(pi)/pi of
the extra roots. Details:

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
     22 <= R(32,9) <= 24, 24 <= R(32,10) <= 27, 26 <= R(32,11) <= 30, 30 <= R(32,12)
     (lower bounds from two-full configurations; the upper bounds at m = 9, 10, 11 come from
     complete searches, see section 7 and 9.8).
   * The benefit form (pointwise, r - 2m <= F(n, m)) holds for every n <= 32 and every m
     (COMPUTED; the last open case, the one-full profile (11,10,10) on mu_32, was excluded by a
     complete search of 9.0e10 leaves). Maximum benefit over all m: 2, 4, 8 at n = 8, 16, 32
     (the power map x^{n/4}).
3. **REFUTED: the pointwise score form** `2r - 3m <= 3F(n, m)`. On mu_32 there are exactly six
   classes of degree-5 maps with fibre profile (5,5,4) (two full fibres), e.g.
   `{0,1,3,16,19}, {5,10,11,23,26}, {6,13,22,27}`: r = 14, S = 13 > 12 = 3F(32,5), beta = 4 = F.
   Pulling back by x -> x^{2^j} gives S = 13n/32 > 3F(n, m) = 12n/32 at every n = 2^j 32,
   m = 5n/32. Since mu_{n'} lies in mu_n, the same holds at m = 5·2^j on every n >= 2^{j+5};
   see section 6, which corrects the first-pass range. These do **not** refute the MCA instance (13n/32 < 9n/16, and degree 5n/32 is above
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
   benefit form alone: (15,14,14)). Their ramified sub-cases (defect fibres whose extra roots are
   double grid points: one or two of them) are excluded exactly (section 2.4b); the generic
   sub-cases (an extra root off the grid) are out of reach of exhaustive search (about 2.4e10
   orbit representatives for the full fibre) and of every exact method found here.
8. **(Second pass) The statement at n = 64 itself (section 9.5, COMPUTED).** For
   m <= n/4 - 2 = 14 on mu_64, the maximum of r - 2m is **exactly 12**. It is attained by the two
   cubic-pullback classes, so the benefit part of T(64, 14) holds. The score part
   2r - 3m <= 36 holds unless a map with profile **(14,13,13)** exists. That is the only open
   profile at the production degree bound on mu_64; the quotient form (m0 <= 15) adds the m = 15
   profiles of item 7.
9. **(Second pass) Two full fibres (sections 9.1, 9.4).**
   * PROVED: a level-1 parity lemma. Five test points in one class mod 4 force the odd parts of
     A1 and A2 to be unions of quarter-rotation orbits, and the other even class to be antipodal.
   * The lemma was verified with no violation on 7,952 instances in the censuses, and the
     threshold 5 is sharp.
   * Consequence: a two-full map of odd degree has its third fibre inside one class mod 4,
     apart from at most 6 points.
   * COMPUTED: the 11 primitive two-full classes on mu_64 are Galois descents (ten to
     Q(zeta_16), one to Q(zeta_32)), not power pullbacks.
10. **(Second pass) Why the descent stops for partial fibres (sections 9.2, 9.3, 9.7, PROVED and
    verified exactly).**
    * Take a full fibre A1 next to defect-1 fibres A2 + b and A3 + g. In the monic normalisation
      the fibre values satisfy lam + mu = 1, with (lam)_odd = d_b and (mu)_odd = d_g, the
      denominator ideals of b and g; these are coprime.
    * Modulo each prime of d_b the configuration *is* a two-full configuration of P^1(F_q), with
      infinity in the second fibre. So one-full configurations over C are lifts of
      finite-field accidents at the denominator primes. Over mu_32 these primes lie above 17, 7,
      97, ..., 4481.
    * When d_b = (pi) is principal, b = zeta^k conj(pi)/pi. The test fibre lies in the explicit
      set X0(b) = {x : x pi - zeta^k conj(pi) is an S-unit}. Given b, the rest is an exact
      inhomogeneous lattice problem, but nothing bounds the norm of pi. This is the precise
      obstruction.
    * The in-tree parity descent survives for partial fibres in exactly one case (9.9). With
      >= 3 even test points, the full-fibre side is antipodal on the odd class iff the extra root
      lies in Q(zeta_{n/2}). This was verified with no exception on 576 rotated instances.
    * The task's "antipodal failures cost benefit" holds exactly: beta <= phi_O unless the map is
      sigma-symmetric. The bound is sharp, but too weak to give CBB.
    * Every abc, Mason-Stothers or Wronskian identity also holds over F_p for p > n, where the
      bound is false (in-tree degree-5 and degree-7 accidents). So no characteristic-free
      argument can prove CBB.

**By task step.**

* (1) Formulation: item 1 and section 1. The normalisation c(n) = F(n, M), equal to 3n/16 at
  M = n/4 - 2, is the right extremal function for the benefit.
* (2) Exact maxima: items 2, 4 and 8, with sections 2 and 9.5. n = 8, 16 are complete; n = 32 is
  complete for m <= 8 and for every threshold M <= 10; n = 64 has the exact benefit maximum 12
  for m <= 14.
* (3) Proof attempts: items 5-7, 9 and 10, with sections 4, 5 and 9. Two full fibres are
  linearised exactly and descend by the level-0/level-1 parity lemmas. Partial fibres descend
  exactly when their extra roots lie in Q(zeta_{n/2}). abc-type identities cannot work.
* (4) Failure and correction: item 3 and section 6b. The pointwise score form fails along the
  (5,5,4)·2^j family, embedded in every larger grid. The MCA forms (benefit, and score at
  M = n/4 - 2, n/8 - 2) survive every test and remain CONJECTURED.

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
| n = 32 | 3 | 6 | 9 | 12 | 14 | 18 | 18 | 24 | 22-24 | 24-27 | 26-30 | 30-32 |

(For m = 9..12 at n = 32 the lower bounds are two-full configurations from the lattice census.
The upper bound at m = 9 is 24: the lattice census excludes (9,9,c) for c >= 5, and section
9.8 excludes the one-full (9,8,c), c >= 6; (9,7,7) and the zero-full (8,8,7), (8,8,8) remain.)

Benefit r - 2m at each exact degree (the normalisation of the task), b(n, m) = R(n, m) - 2m:

| m | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| n = 16 | 1 | 2 | 3 | 4 | 2 | 3 | 2 | 0 | | | | |
| n = 32 | 1 | 2 | 3 | 4 | 4 | 6 | 4 | 8 | 4-6 | 4-7 | 4-8 | 6-8 |

Maximum benefit over all degrees: 2 (n = 8), 4 (n = 16), 8 (n = 32), each attained by the power
map x^{n/4} (at n = 32 the profile (11,10,10), the only way to reach 9, does not exist). At n = 64 the maximum over m <= 15 is 12 (cubic pullback,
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
| 32 | 10 | 8 | 8 | 24 | 24 |
| 32 | 11, 12 | 8 | 8 | open (r = 29, 30 at m = 11 or r = 31, 32 at m = 12 would give 25-28) | 24 |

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
**The doubly ramified variant at mu_64, |A3| >= 10, is empty as well (COMPUTED, complete):**
6,564,225 test sets with nonzero kernel, no vector with two double roots (`runs/ram2_64_t10_p*.log`).
This excludes (15,13,13) with two double grid roots in one 13-fibre, and the zero-full profiles
(14,14,13), (14,14,14) at m = 15 when each 14-fibre has its extra root at a grid point.
What remains of the seven open profiles at n0 = 64 are exactly their non-ramified versions (at
least one defect fibre with an extra root off the grid, as in 48 of the 55 (5,4,4) classes on
mu_32).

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

* Benefit: B*(n, M) = F(n, M) for every n <= 32 and every M (COMPUTED; at n = 32 the last case,
  the one-full profile (11,10,10), was excluded by a complete search). So the normalisation asked for is right:
  **c(n) = F(n, M), i.e. 3n/16 at M = n/4 - 2** (attained by the cubic pullback). B* = F is
  attained by full fibres at every M, and for 5n/32 <= M < 3n/16 also, with equality but not
  more, by the (5,5,4) pullbacks.
  At n = 64 and m <= 15 the pointwise benefit bound is reduced (two-full census) to the two
  one-full profiles (11,10,10) and (15,14,14).
* Score: S*(n, M) = 3F(n, M) except where the (5,5,4) family is present. **Correction (second
  pass):** the first pass placed the exceptions at 5n/32 <= M < 3n/16 only, but mu_{n'} is
  contained in mu_n for n' < n, so a configuration on mu_{n'} is also one on mu_n with the same m
  and r. The x^{2^j}-pullback of the (5,5,4) family lives on mu_{2^{j+5}}. It therefore gives
  S* >= 13·2^j > 12·2^j = 3F(n, M) for **every** n >= 2^{j+5} and 5·2^j <= M < 6·2^j. For
  example, S*(64, 5) >= 13 > 12. No other exception exists for n <= 32 at any M computed (all
  M <= 10 at n = 32), and none among two-full configurations at n = 64.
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

**Pointwise benefit (CONJECTURED; COMPUTED true for n <= 32):**
r - 2m <= F(n, m) for every map of degree m on mu_n.

**Pointwise score, corrected (CONJECTURED; second-pass correction).** It is checked on mu_16 at
every m, on mu_32 for m <= 10 (open there at m = 11, 12, 13, where r >= 29, 31, 32 would exceed
it), and on the mu_64 two-full census.

    2r - 3m <= 3F(n, m) + 2^j  when 5·2^j <= m < 6·2^j and n >= 2^{j+5},
    2r - 3m <= 3F(n, m)        otherwise.

Here 3F(n, m) + 2^j = 13·2^j, which the (5,5,4) family pulled back by x^{2^j} attains at
m = 5·2^j, on mu_{2^{j+5}} and, by embedding, on every larger grid. The first-pass version
(exception only at m in [5n/32, 3n/16)) was wrong: it missed the embedded copies. Further
exceptions would show up first among the one-full profiles on mu_64. The MCA instances are not
affected. If 5·2^j <= n/4 - 2 then 2^j <= n/32, so 13·2^j <= 13n/32 < 9n/16. If
5·2^j <= n/8 - 2 then 2^j <= n/64, so 13·2^j <= 13n/64 < 9n/32.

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

* DONE: `runs/i32m10r28_c*.txt` (cbsearch4, 12 chunks): n = 32, m = 10, profile (10,9,9)
  (score 26 > 24 = 3F if it existed; the only profile with r >= 28 at m = 10 not excluded by the
  two-full census): all 128,225 representatives, 63,781,679,500 leaves (= 128,225 x C(22,9),
  complete), **no hit**. Hence R(32, 10) <= 27 and the threshold score form holds at n = 32 for
  every M <= 10.
* DONE: `runs/i32m11r31_c*.txt` (cbsearch4, 12 chunks): n = 32, m = 11, profile (11,10,10)
  (benefit 9 > 8 = F if it existed; the only profile with r >= 31 at m = 11 not excluded): all
  255,196 representatives, 90,011,712,336 leaves (= 255,196 x C(21,10), complete), **no hit**.
  Hence R(32, 11) <= 30. Hits are printed as soon as they are found; the (10,9,9) run can be
  completed with `./run_chunks4.sh 32 10 28 reps_32_10.txt 12 tag 9 9`.
* Not done: a two-full census of mu_128 (`twofull_lattice6.py 128 7`) was started and stopped:
  at n = 128 many test sets of size 5 keep kernels of dimension 10-12 (test sets concentrated in
  one parity class, where the parity lemma leaves the other class free), and the estimated cost
  was about 4 hours on 10 cores. Pruning by the parity lemma (configurations whose third fibre has
  >= 3 points of each parity are x^2-pullbacks, already classified at n = 64) would make it
  feasible, at the price of depending on the descent lemma and not only on the independence
  theorem.
* Not done: exact R(32, 9) and R(32, 10) (only bounds are given); the one-full and zero-full
  profiles at n0 = 64 (section 2.4).
* Second pass, R(32, 9). Profiles with r >= 23 at m = 9 that the two-full census does not
  exclude:
  * one-full: (9,8,6), (9,8,7), (9,8,8) and (9,7,7);
  * zero-full: (8,8,7) and (8,8,8).

  Timing tests with cbsearch4 on 20 representatives:
  * |A2| = 8: 0.42 s per representative, about 6.5 CPU-hours for all 56,011;
  * |A2| = 7, profile (9,7,7): 5.3 s per representative, about 82 CPU-hours;
  * zero-full (|A1| = |A2| = 8, a general hyperplane pencil with D = 4): more than 30 s per
    representative, over 170 CPU-hours.

  Only the |A2| = 8 branch was run (`run_m9.sh`, `runs/j32m9a8_c*.txt`): complete, all hits
  degenerate (9.8), so R(32, 9) <= 24.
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
| **second pass** | |
| `run_m9.sh` | driver for the exact n = 32, m = 9, r >= 23 search (cbsearch4; `runs/j32m9r23{a,b}_c*.txt`) |
| `check_level1.py` (`.out`) | exhaustive check of the level-0 / level-1 parity lemmas on both two-full censuses, and sharpness of the threshold 5 (9.1) |
| `analyze_twofull_structure.py` (`.out`), `twofull_symmetry_stats.py` | structure, stabilisers and sigma-symmetry of the two-full classes (9.4) |
| `twofull_lattice7.py` | v6 plus parity-lemma pruning at s = 0 and an s selector (`SLIST`); used only for the mu_128 cost probes in `runs128/` (9.6) |
| `check_modq.py` (`.out`) | exact check of the defect-1 reduction lemma: lam + mu = 1, norms, denominators, the degenerate F_q systems (9.2) |
| `explore_pi.py` (`.out`), `explore_pi_all.py` (`.out`) | LLL generators pi of the denominator primes, b = zeta^k conj(pi)/pi, the sets X0(b), for 3 and for all 55 (5,4,4) classes (9.3) |
| `check_coprime_ideals.py` | lemma 9.2 (iii) at the level of prime ideals, including residue degree 2 and 4 (Cantor-Zassenhaus over F_p) |
| `check_failure_bound.py` (`.out`) | beta <= phi_O / phi_E unless sigma / tau-stable, on 1,825 certified classes (9.7) |
| `check_onefull_sigma.py` (`.out`) | one-full sigma-descent: antipodality iff sigma(b) = b, on 3,072 rotated (root, test fibre) pairs (9.9) |
| `run128_s0.sh`, `merge128_s0.py` | driver and merge script for the s = 0 part of the mu_128 two-full census (run started and stopped, 9.6; logs in `runs128/`) |

Not treated: the planar-quartet form of CBB (meeting excess <= 3D + 3k/4) -- nothing here bears
on it beyond the general remarks of section 5.

## 9. Second pass (continuation of this report)

This section records the results of a second pass over the same question. Sections 0-8 are the
first pass; where this section supersedes them it says so.

### 9.0 New results

1. **COMPUTED: the profile (10,9,9) does not exist on mu_32** (complete search, section 7).
   Hence R(32, 10) <= 27, and the threshold score form holds on mu_32 for every M <= 10.
2. **COMPUTED (exact): the production-form statement at n = 64 reduces to one profile.** For
   m <= n/4 - 2 = 14 on mu_64 the maximum benefit r - 2m is exactly 12 (section 9.5). The score
   bound 2r - 3m <= 36 holds unless a map with profile (14,13,13) exists. That profile is the only
   open case of T(64, 14), and the only possible extremal configuration besides the two
   cubic-pullback classes.
3. **PROVED: a level-1 parity lemma for two full fibres** (9.1). It was verified on every
   rotation of every class of both two-full censuses, with no violation, and its threshold 5 is
   sharp. Consequence: a two-full configuration of odd degree has its third fibre inside one class
   mod 4, apart from at most 6 points.
4. **PROVED: a reduction lemma for defect-1 extra roots next to a full fibre** (9.2). In the
   monic normalisation the two fibre values satisfy lam + mu = 1. The odd parts of (lam) and (mu)
   are the denominator ideals of the two extra roots, so the denominators are coprime. Modulo each
   prime of the denominator of b, the configuration becomes a two-full configuration of
   P^1(F_q) with the point at infinity in a full fibre. All four parts were verified exactly on
   the (5,4,4) classes of mu_32.
5. **PROVED (class number 1) + COMPUTED: extra roots have the form b = zeta^k conj(pi)/pi** with
   pi a generator of the denominator ideal (9.3). The grid part of the test fibre lies in the
   computable set X0(b) = {x : x pi - zeta^k conj(pi) is an S-unit}. In the first (5,4,4) class of
   mu_32, pi = 1 - zeta^4 + zeta^7 (q = 193) and X0(b) has 17 of the 32 grid points.
6. **COMPUTED: the primitive two-full classes of mu_64 are Galois descents** (9.4). All 11 are
   sigma-stable. Ten are fixed by a twisted element of Gal(Q(zeta_64)/Q(zeta_16)), with the third
   fibre in its fixed-point set; the eleventh descends only to Q(zeta_32).
7. **Costs** (9.6). An exact two-full census of mu_128 costs well over a day of CPU (the s = 0
   part alone about 24 CPU-hours); it was started and stopped.
   The one-full profiles on mu_64 remain out of reach of every exact method found.
8. **PROVED + verified: the "antipodal failures cost benefit" bound** beta <= phi_O unless the
   map is sigma-stable (9.7). It is sharp, but it does not give CBB. The abc, Mason-Stothers and
   Wronskian routes are provably insufficient.
9. **PROVED + verified: one-full sigma-descent** (9.9). The parity descent works for partial
   fibres exactly when the extra root lies in Q(zeta_{n/2}).
10. **Correction to the first pass** (section 6, 6b). The (5,5,4) exceptions to the pointwise
    score form occur at m = 5·2^j on every n >= 2^{j+5}, not only at m = 5n/32.
11. **COMPUTED: R(32, 9) <= 24** (9.8). No exact-degree-9 map on mu_32 has profile (9,8,c) with
    c >= 6; all 371 raw hits reduce to degree 8. (9,7,7) and the zero-full profiles were not
    searched, for cost reasons.

### 9.1 Level-1 parity lemma for two full fibres (PROVED)

**Lemma.** Let n = 2^nu >= 16. Let A1, A2 be disjoint subsets of Z/n with |A1| = |A2|, let
h = 1_A1 - 1_A2 and rho = Z_A1/Z_A2. Let T be a set of exponents outside A1 u A2 on which
rho(zeta^j) is constant.

* (a) [in-tree parity lemma] If T has >= 3 even exponents, then h(a + n/2) = h(a) for every odd a.
* (b) Suppose also that T has >= 5 exponents in one class c mod 4 (c in {0, 2}). Then
  h(a + n/2) = h(a) for every a = c + 2 mod 4, and h(a + n/4) = h(a) for every odd a. In words,
  the odd parts of A1 and A2 are unions of quarter-rotation orbits.

*Proof of (b).* Take c = 0; the rotation x -> zeta^2 x gives c = 2. Let sigma' : zeta -> zeta^{1+n/4}.
On exponents it is the permutation a -> a(1 + n/4):

* the identity on 4Z;
* a -> a + n/2 on 2 + 4Z;
* a -> a + chi(a) n/4 on odd a, with chi(a) = +-1 according to a mod 4.

Residues mod 4 are preserved because n/4 = 0 mod 4. For j in T n 4Z the point zeta^j is
sigma'-fixed. So rho(zeta^j)/sigma'(rho(zeta^j)) = prod_a (zeta^j - zeta^a)^{w(a)} is constant
there, with w = h - h o sigma'^{-1}. Write zeta^j - zeta^a = zeta^j (1 - zeta^{a-j}) and use
1 - zeta^{2u} = (1 - zeta^u)(1 - zeta^{u+n/2}) for a - j = 2u, u odd. By the multiplicative
independence of the 1 - zeta^t (t odd, mod sign) modulo roots of unity, the exponent at the
generator t is

    F_j(t) = W1(j+t) + W1(j-t) + W2(j+2t) + W2(j-2t),

where W1 and W2 are the restrictions of w to the odd class and to 2 + 4Z. This exponent must be
independent of j in T n 4Z, and it vanishes for even t. By (a), h is antipodal on the odd class.
Two facts follow:

* W1 has period n/2 and W1(a + n/4) = -W1(a), because on a sigma'-orbit h takes the values
  h(a), h(a+n/4), h(a), h(a+n/4). So the transform W1^ vanishes off 2 mod 4.
* W2(a + n/2) = -W2(a), so W2^ vanishes off the odd frequencies.

Take the transform in t. Every odd frequency gives 0. At the frequency b = 2c with c odd,

    F_j^(2c) = 2 Re(W1^(2c) z^2) + 4 Re(W2^(c) z),   z = zeta^{cj}.

The values z are distinct for distinct j. A real trigonometric polynomial of degree <= 2 that
takes one value at 5 points of the circle is constant. Hence W1^(2c) = W2^(c) = 0 for every odd
c. The remaining frequencies vanish by the two facts above, so W1 = W2 = 0, as claimed. QED.

**Verification (COMPUTED, `check_level1.py`, `check_level1.out`).** Every rotation of every class
of both censuses was checked: 997 classes on mu_32 and 2318 on mu_64, i.e. 31,904 + 148,352 rotated
classes. Part (a) had 6,688 + 92,960 instances meeting its hypothesis and part (b) had 16 + 7,936;
there were no violations. **The threshold 5 is sharp.** With exactly 4 test points in the class
0 mod 4, the conclusion of (b) fails in 1,784 (mu_32) and 11,584 (mu_64) rotated classes, e.g.
A1 = {2,3,6,19}, A2 = {11,18,22,27}, A3 = {12,16,20,28} on mu_32.

**Corollaries (PROVED).** Three consequences:

* If the third fibre of a two-full map has >= 5 points in each of the classes 0 and 2 mod 4, or
  >= 3 in each parity class, then A1 and A2 are globally antipodal and the map is an
  x^2-pullback.
* For odd m, global antipodality is impossible. So after a rotation the third fibre has <= 2 odd
  points, and (if it has >= 3 even points) <= 4 points in one of the two even classes mod 4.
  That is, |A3| <= 6 + |A3 n (one coset of mu_{n/4})|.
* The lemma is also a rigorous pruning rule for two-full searches: test sets meeting both
  classes mod 4 in >= 5 points can be skipped as pullbacks.

The pattern continues to level j (test points in one class mod 2^{j+1}), but the trigonometric
polynomial has frequencies 1, 2, ..., 2^j, so the threshold becomes 2^{j+1} + 1. That growth is
why this descent alone does not bound |A3| by a constant.

### 9.2 Reduction lemma for defect-1 extra roots (PROVED)

**Setting.** f = P/Q has degree m with three fibres:

* zero fibre A1, full: P = Z_A1;
* pole fibre A2 u {b}, with |A2| = m - 1 >= 2 and b a finite non-grid point;
* third fibre A3 u {g}, with |A3| = m - 1 >= 2 and g finite and non-grid.

Normalise Q = Z_A2 (X - b) and R = Z_A3 (X - g) monic, with P - lam Q = mu R. Assume everything
is defined over K = Q(zeta_n); this holds when the solution space is one-dimensional. Let C be the
group generated by roots of unity and the 1 - zeta^t (the cyclotomic S-units, S = {prime above 2}),
and let d_b, d_g be the odd parts of the denominator ideals of b and g.

**Lemma.**

* (i) lam + mu = 1.
* (ii) The odd part of (lam) is d_b and the odd part of (mu) is d_g.
* (iii) d_b and d_g are coprime.
* (iv) Let q | d_b. Modulo q we have lam = 0 and mu = 1, and with c = lam b (a q-unit),
  Z_A1 + c Z_A2 = Z_A3 (X - g) mod q. So the reduction is a two-full configuration of
  P^1(O_K/q) in which A2 u {infinity} is a full fibre. The same holds for q | d_g, with
  A3 u {infinity} full.
* (v) A3 lies in X0(b) = {x in mu_n : (x - b) d_b is a power of the prime above 2}, and A2 lies
  in X0(g).

*Proof.* (i) Compare the leading coefficients of P - lam Q = mu R.

(ii) For x in A3 we have lam (x - b) = Z_A1(x)/Z_A2(x), which lies in C. Take an odd prime p.
If v_p(b) < 0, then v_p(x - b) = v_p(b) and so v_p(lam) = -v_p(b). Otherwise b is congruent mod
p to at most one grid point, because distinct 2-power roots of unity stay distinct modulo odd
primes. Since |A3| >= 2, some x in A3 has v_p(x - b) = 0, so v_p(lam) = 0, and then
v_p(x - b) = 0 for every x in A3. This proves (ii) and (v). The same argument on A2 handles mu.

(iii) A common prime would put lam and mu in it, which contradicts (i).

(iv) We have 1/b in q, so Q/b = Z_A2 (X/b - 1) = -Z_A2 mod q and lam Q = c (Q/b). Also
mu = 1 - lam = 1 mod q, and g is q-integral by (iii). QED.

**Verification (exact, `check_modq.py`, `check_modq.out`).** The test classes are the three
(5,4,4) classes of `sel544.json`. For each, b, g and lam were reconstructed in Q(zeta_32) from all
16 conjugates modulo a 121-bit prime and checked modulo a second prime. Norms are exact
determinants.

| class | lam + mu = 1 | N(b), N(g) | denominators of b, g | odd part of N(lam), N(mu) | (iv) |
|---|---|---|---|---|---|
| {0,1,2,10,23},{4,8,20,29},{6,16,25,30} | exact | 1, 1 | 193, 257 | 193, 257 | at exactly the 1 of 16 primes above 193 (resp. 257) where b (resp. g) is infinite |
| {0,1,2,4,9},{7,12,22,23},{10,13,20,24} | exact | 1, 1 | 1889, 4481 | 1889, 4481 | same, 1 of 16 each |
| {0,2,4,12,14},{5,6,10,21},{8,9,25,26} | exact | 1, 1 | 113, 257 | 113^2, 257^2 | 113 = 17 mod 32 has residue degree 2 (skipped); 257: at exactly the 2 primes where g is infinite |

Test (iv) asks whether the degenerate F_q system has a nonzero solution. That system is
deg P <= 5, deg Q <= 4, P = 0 on A1, Q = 0 on A2, P = Q on A3, or deg(P - Q) <= 4 for g. At every
one of the 16 primes above q, the system is solvable exactly where the extra root is infinite.

**All 55 one-full (5,4,4) classes** (`explore_pi_all.py`, `explore_pi_all.out`,
`check_coprime_ideals.py`) were checked as well:

* 7 classes are ramified (an extra root is a grid point) and 48 are not.
* In all 48, N(b) = N(g) = 1.
* In every class, the odd part of N(lam) (resp. N(mu)) is the norm of one prime ideal above the
  rational denominator of b (resp. g), as (ii) predicts. The rational denominators are:
  * 17 (residue degree 2, norm 289) for both roots in 26 classes (in 2 of them one root has
    denominator 17^2), and for one root in 12 more classes; 64 of the 96 roots in all;
  * 7 (residue degree 4, norm 2401) for 13 roots;
  * 113 (residue degree 2) once;
  * degree-1 primes 97, 193, 257, 353, 449, 769, 1249, 1889, 2273, 4481 for the rest.
* (iii) at the level of prime ideals: in the 27 cases where b and g share a rational prime of
  their denominators (always 17 or 7), b and g are infinite at different primes above it.
  There is no violation.

So the one-full classes of mu_32 are governed by the residue fields F_289, F_2401 and F_q for
q = 97, ..., 4481. All of these contain mu_32, and the small ones are where finite-field
accidents are most frequent.

**Meaning.** A one-full configuration over C is the same thing as a family of finite-field
"two-full with infinity" configurations, one for each prime of the denominators, that lift
together. Finite-field accidents of exactly this shape are abundant for small q
(transfer-identities.md). This is the precise sense in which partial fibres are governed by
moderate primes rather than by cyclotomic units, and it is why the lattice method of 4.3 does
not extend.

### 9.3 Extra roots are zeta^k conj(pi)/pi (PROVED for principal d_b; COMPUTED examples)

Suppose b is unimodular at every embedding (the real model of 4.1) and not a root of unity.
Write (b) = a/d with a, d coprime and integral. Since conj(b) = 1/b, we get conj(a) = d, i.e.
(b) = conj(d)/d. If d = (pi) is principal, then b = eps conj(pi)/pi with eps a unit of absolute
value 1 at every embedding. By Kronecker eps is a root of unity, so **b = zeta^k conj(pi)/pi**.
The class number of Q(zeta_32) is 1, so on mu_32 this always holds; on mu_64 (class number 17)
it holds whenever d_b is principal. Then (x - b) d_b = (x pi - zeta^k conj(pi)), and so

    X0(b) = {x in mu_n : x pi - zeta^k conj(pi) is an S-unit},

a finite computation once pi and k are known.

`explore_pi.py` (`explore_pi.out`) finds pi by LLL on the ideal lattice. In a 2-power cyclotomic
field the power-basis coordinates are orthogonal for the canonical norm. It then verifies
b pi = zeta^k conj(pi) exactly:

| class | root | q | pi | k | X0 (size) |
|---|---|---|---|---|---|
| 1 | b | 193 | 1 - z^4 + z^7 | 1 | 17 of 32, contains A3 |
| 1 | g | 257 | -1 - z + z^8 | 1 | 18 of 32, contains A2 |
| 2 | b | 1889 | 7-term element | 30 | 13 of 32, contains A3 |
| 2 | g | 4481 | 5-term element | 21 | 12 of 32, contains A2 |

(Class 3 has d_b over a degree-2 prime, and d_g is a product of two primes. The one-prime script
does not apply there.) Over all 48 non-ramified (5,4,4) classes, 16 of the 96 extra roots have a
single degree-1 prime as denominator. For each of these 16, b = zeta^k conj(pi)/pi was verified
exactly. The generator pi has 3 nonzero coefficients in 10 cases, 5 in 5 and 7 in 1, so it is
always a short cyclotomic integer. |X0(b)| lies between 12 and 20 (of 32), and the test fibre
lies in X0(b) in all 16 cases.

So an extra root is pinned down by one prime element and one root of unity. Its test fibre then
lies in an explicit set X0(b), which is much larger than the test fibre (17 versus 4). Given b,
the remaining condition on h = 1_A1 - 1_A2 is the lattice condition of 4.3 with an
inhomogeneous right-hand side: e_x(h) - e_x0(h) must equal the exponent vector of
(x pi - zeta^k conj(pi))/(x0 pi - zeta^k conj(pi)) for x in A3. That is exact integer linear
algebra, exactly as in the two-full case. **This is an exact method for each fixed b, and a
structured search space for one-full configurations organised by pi.** It is not a decision
procedure, because nothing bounds the norm of the denominator prime usefully. The coordinates
of b are ratios of maximal minors of the (2m+2)-column system. By Hadamard these minors have
norm at most (2m+2)^{(2m+2) n/4}, i.e. exp(O(m n log m)), and any prime of that size could occur.

### 9.4 Structure of the primitive two-full classes of mu_64 (COMPUTED)

`analyze_twofull_structure.py` (`analyze_twofull_structure.out`) and `twofull_symmetry_stats.py`
examine these classes. Of the 2318 classes with |A3| >= 6, 11 are primitive (not
x^2-pullbacks). All 11 contain sigma (i -> 33 i) in their stabiliser; Lemma 9.1(a) forces this,
since each third fibre has >= 3 even points. Ten of the 11 also share the following structure:

* the stabiliser contains i -> 17 i + b with b in {0, 32}, an element of
  Gal(Q(zeta_64)/Q(zeta_16)) twisted by a rotation;
* A3 lies in the fixed-point set of that element, a class mod 4 of size 16;
* A3 consists of 4 points in one class mod 8 and 2 in the other;
* the odd parts of A1 and A2 are unions of quarter-rotation orbits, and the other even class
  mod 4 is antipodal. This is exactly what Lemma 9.1(b) predicts, since 6 >= 5 test points lie in
  one class mod 4.

The eleventh class (m = 16, parity split 4/2: A3 = {15,36,42,47,52,58}) has stabiliser
{i -> i, i -> 33 i, i -> 31 i + 30, i -> 63 i + 30}. Its test fibre has only 2 + 2 points in the
even classes mod 4, so Lemma 9.1(b) does not apply, and it descends only to Q(zeta_32).

So after a rotation these maps are defined over Q(zeta_16) (ten classes) or Q(zeta_32) (one):
they are *Galois descents*, not power pullbacks. On mu_32, every class whose third fibre has >= 3 points in a parity class has a
sigma-type symmetry, as the lemma forces. Of the 161 primitive classes with a 2/2 parity split,
26 have none, so symmetry is not forced below the lemma's threshold.

For the one-full classes on mu_32 at m = 5 with r = 13, 67 of the 328 classes have trivial
stabiliser (`analyze_stab.py`). Partial configurations need not be symmetric either.

### 9.5 The production form at n = 64 (COMPUTED, exact)

T(64, 14) asks for beta <= 12 and S <= 36 for all maps of degree m <= 14 on mu_64.

* **beta >= 13** needs m >= 13 and r >= 2m + 13. At m = 13, r = 39 means three full fibres of
  degree 13, which is excluded (odd part 13). At m = 14, r >= 41 means (14,14,13), a two-full
  profile, and the mu_64 census gives |A3| <= 8 at m = 14. So **the maximum benefit for
  m <= 14 is exactly 12.** The benefit part of T(64,14) holds.
* **S >= 37** needs r >= 38 at m = 13, which forces (13,13,12): two-full of odd degree, excluded
  since |A3| <= 5. At m = 14 it needs r >= 40, i.e. (14,14,12), which is excluded, or
  **(14,13,13), which is open.** For m <= 12, S <= 3m <= 36.
* **Extremal configurations of benefit 12:** the two cubic-pullback classes (m = 12, full),
  together with any (14,13,13) maps, if they exist. Explicitly, take the mu_16 cubic with fibres
  {0,1,8}, {2,9,10}, {3,5,7} (and its Galois conjugate class). Composed with x^4, it has the
  three fibres {0,1,8} + 16Z, {2,9,10} + 16Z, {3,5,7} + 16Z of 12 points each on mu_64, so r = 36,
  beta = 12 and S = 36.
* For completeness, the smaller extremal configurations are:
  * n = 8: the maximum benefit 2 is attained by x^2 (m = 2), with fibres {0,4}, {2,6}, {1,5}
    (or any three of its four fibres);
  * n = 16: benefit 4 by x^4 (m = 4), and in the MCA range m <= 2 benefit 2 by x^2;
  * n = 32: benefit 8 by x^8, and in the MCA range m <= 6 benefit 6 by the x^2-pullback of the
    cubic (section 2.3).

At the quotient level (m0 <= 15, section 1.3), the m = 15 profiles of section 0, item 7 come in
addition.

### 9.6 What was attempted and what remains

* **mu_128 two-full census.** `twofull_lattice7.py` is v6 plus parity pruning at s = 0 and a
  selector for s.
  * The probe of the s = 0 part covered one branch group, 1/64 of the branches. It contained a
    single branch, third test point j3 = 65, which took 197 s and 1.26e6 nodes. This is **not
    representative**. Branches with small j3 have subtrees larger by a factor of roughly
    C(127 - j3, d)/C(62, d), so the s = 0 part totals about 430 times the probe, i.e. about
    24 CPU-hours.
  * A full s = 0 run (`run128_s0.sh`, 12 processes, threshold |A3| >= 11, on a machine at load
    about 35) had not finished after 43 minutes and was stopped. It produced no output.
  * The s >= 1 parts, where the third fibre lies in a proper subgroup coset, keep large kernels:
    a single s = 1 branch did not finish in 400 s, and there are 62 such branches plus the
    deeper s.
  * Total estimate: well over a day of CPU; not completed. Lemma 9.1 gives a valid extra pruning
    rule for s = 1, but it only removes pullback-type branches, not the concentrated ones that
    dominate the cost.
* **(14,13,13) and the m = 15 profiles on mu_64.** Exhaustive F_p search would need about 2.4e10
  orbit representatives for the full fibre, times C(50,13) ~ 3.5e11 choices of the second fibre.
  Symmetric (sigma-stable) restriction still leaves about 1e16 leaves. There is no exact
  linearisation (9.2 explains why). The organised search of 9.3 (enumerate pi of small norm,
  then the inhomogeneous lattice step) could find a counterexample but cannot exclude one.
* **Heuristic expectation (CONJECTURED).** For (14,13,13) the inhomogeneous lattice step needs
  13 test points. That is 12 x 16 = 192 integer conditions on the 51 unknown values of h, with a
  right-hand side that must lie in the column space. In the two-full census, consistent systems
  of this size occur only for structured (pullback or Galois-descended) test sets, and those
  give |A3| <= 8 at m = 14. So I expect (14,13,13) not to exist, but this is not a proof.

### 9.7 "Antipodal failures cost benefit": the exact form, and why it does not close the gap

For a configuration (S1, S2, S3) of degree m on mu_n, let phi_O (resp. phi_E) be the number of odd
(resp. even) grid points x in some S_i with -x not in S_i.

**Lemma (PROVED; equivalent to the twist inequality 4.2 for alpha = sigma, tau).**
beta = r - 2m <= phi_O unless the configuration is sigma-stable (i -> (1 + n/2) i fixes every
S_i, i.e. f = f^sigma). Likewise beta <= phi_E unless it is tau-stable
(i -> (1 + n/2) i + n/2). If it is both, f(-X) = f(X) and f is an x^2-pullback.

*Proof.* Normalise f to the values 0, infinity, 1, so that f^sigma has the fibres sigma(S_i) over
the same three values. Then N = P Q^sigma - P^sigma Q has degree <= 2m. It vanishes on
S_i n sigma(S_i) for every i, and sum_i |S_i n sigma(S_i)| = r_E + (r_O - phi_O). So either
N = 0, or r_E + r_O - phi_O <= 2m, which is the claim. For tau use f^tau(X) = f^sigma(-X). If
f = f^sigma = f^tau, then f(-X) = f(X). QED.

**Verification (`check_failure_bound.py`, `check_failure_bound.out`).** All certified classes of
the mu_16 census (m <= 7) and of the mu_32 run (m = 5, r >= 13) were checked, 1,825 classes in
all. There were no violations, and equality beta = phi_O or beta = phi_E holds in 426 cases, so
the lemma is sharp.

**Why it does not prove CBB.** The lemma confines large benefit to configurations with many
antipodal failures, or to sigma- or tau-symmetric ones. But phi_O <= r_O, so it gives only
beta <= min(r_O, r_E) <= r/2, i.e. r <= 4m, which is trivial. The rotated versions (classes mod 4)
are no better. For full fibres the multiplicative version (three test points force phi = 0) comes
from the independence of cyclotomic units, and that is exactly what 9.2 shows is unavailable for
partial fibres.

**The abc, Mason-Stothers and Wronskian routes are provably insufficient (PROVED,
meta-argument).** Every polynomial identity among P, Q, P - Q, their Wronskian and X^n - 1 also
holds over F_p for p > n. Over such fields the bound fails:

* three full fibres of degree 5 on mu_32 exist over F_p for p = 97, ..., 4801 (beta = 5 > F = 4);
* degree-7 full pencils on mu_32 exist over F_193, F_257 and F_353 (beta = 7 > 6 = 3·32/16 and
  S = 21 > 18, which violates the MCA instance at n0 = 32);

(transfer-identities.md, 3.2-3.3.) So any argument whose steps hold in every field of
characteristic 0 or > n fails. A proof must use characteristic-0 arithmetic, or the size of p
quantitatively. In this report the only such input that works is the multiplicative independence
of the 1 - zeta^t, and it covers exactly the two-full case.

### 9.8 R(32, 9): the one-full profiles (9,8,c) do not exist (COMPUTED)

`run_m9.sh` ran cbsearch4 on n = 32, m = 9, r >= 23 with |A1| = 9 (full) and |A2| = 8. That covers
the profiles (9,8,6), (9,8,7) and (9,8,8). The search visited all 56,011 orbit representatives
and 27,462,977,454 leaves (= 56,011 x C(23,8), complete) and reported 371 raw hits, all in the
last chunk (`runs/j32m9a8_c*.txt`).

`post.py` (`runs/j32m9a8_post.txt`) reconstructs, gcd-reduces and certifies the hits. **Every
hit is degenerate.** P and Q share a root, and the reduced maps have degree 8. They fall into 7
characteristic-0 classes: six full (8,8,8) configurations, one of them the power map x^8 with
the cosets of 4Z as fibres, and one (8,8,6) class with r = 22. So no map of exact degree 9 on mu_32 has profile (9,8,c)
with c >= 6.

Consequences:

* r = 25 at m = 9 would need (9,8,8), which is excluded.
* r = 24 would need (9,8,7) (excluded) or the zero-full (8,8,8) at degree 9 (not searched).
* Hence **22 <= R(32, 9) <= 24**, and the benefit at exact degree 9 lies in [4, 6].

The remaining candidates are (9,7,7) and the zero-full (8,8,7), (8,8,8). The timing tests of
section 7 put them at about 82 and more than 170 CPU-hours; they were not run.

### 9.9 One-full sigma-descent: the multiplicative descent works exactly when the extra root is defined over Q(zeta_{n/2}) (PROVED)

**Lemma.** Take the setting of 9.2 (A1 full, A2 + b, A3 + g), and suppose A3 has >= 3 even
points. Then A1 and A2 are antipodal on the odd class if and only if sigma(b) = b, i.e.
b lies in Q(zeta_{n/2}). The same holds with the roles of (A2, b) and (A3, g) exchanged.

*Proof.* For an even x in A3, sigma fixes x and rho(x) = lam (x - b), so

    prod_{a odd} (x - a)^{v(a)} = rho(x)/sigma(rho(x)) = (lam/sigma(lam)) (x - b)/(x - sigma b),

with v(a) = h(a) - h(a + n/2).

* If sigma(b) = b, the right side is constant on the even points of A3. The in-tree parity
  lemma (production-ratio-lifting.md, whose proof uses only this constancy at three even
  points) gives v = 0.
* Conversely, if v = 0 then (x - b)/(x - sigma b) is constant on >= 2 points, so sigma(b) = b.
  QED.

**Verification (`check_onefull_sigma.py`, `check_onefull_sigma.out`).** The check covers the 48
non-ramified (5,4,4) classes of mu_32 under all 32 rotations (a rotation by zeta^c multiplies b by
zeta^c), giving 3,072 (root, test fibre) pairs:

* 256 pairs have a sigma-fixed root and >= 3 even test points, and all 256 are antipodal on the
  odd class;
* 320 pairs have a non-fixed root and >= 3 even test points, and none of them is antipodal.

There are no exceptions in either direction.

**Meaning.** For partial fibres the in-tree parity descent is not lost outright. It is
**conditioned on the field of definition of the extra roots**:

* if b is in Q(zeta_{n/2}), the configuration is sigma-stable on the full-fibre side and descends
  one Galois level;
* if not, the twisted ratio is a non-constant Moebius function of x on the test points, and only
  the weak linear bound of 5.1 survives.

By 9.3, b = zeta^k conj(pi)/pi. So the condition is a condition on the denominator prime pi,
namely sigma(b) = b. A proof of CBB along these lines would need either a reason why large
benefit forces sigma-fixed extra roots, or a separate bound for configurations whose extra roots
generate the full field Q(zeta_n). Neither is available.
