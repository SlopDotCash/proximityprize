# A characteristic-free parity lemma for split pencils? Identities, counterexamples, obstruction

Approach assigned: replace the dyadic parity lemma (Galois automorphism zeta -> -zeta plus
multiplicative independence of 1 - zeta^r) by polynomial identities valid in every field of
characteristic p > n, so that three full fibres of degree d force antipodal closure in F_p and
the characteristic-zero descent runs at n = 2^30, p ~ 2^158.

Status of this file: final for this pass (section 7 lists what was still running).

## 0. Verdict

**Outcome: sharp obstruction.** The approach cannot work in the form proposed, and the reason
can be stated exactly.

1. **REFUTED, by explicit certificates (section 3).** For p > n, three disjoint full fibres of
   a degree-d pencil on mu_n in F_p need not be antipodal or lie in one coset of mu_{n/2}, even
   for d >= 11 and d > n/6, and even at the two production shapes d = n/4 - 1 and d = n/4 - 2.
   Certificates: (n, d, p) = (64, 11, 193), (64, 11, 257), (64, 11, 449), (64, 14, 193),
   (32, 7, 193), (32, 7, 257), (32, 7, 353), (32, 6, 97). Over C none of these degrees admits any pencil
   (11, 14, 7), or every pencil is antipodal (6). They are checked by a standalone script
   (`certificates.py`).
2. **PROVED (logical consequence of 1).** Every identity named in the brief, and every other
   statement that follows from the pencil equations over all fields of characteristic 0 or
   greater than n, holds for these examples. All of them were also checked numerically
   ((I1), (I2), the odd cross-Wronskian Omega, resultants and discriminants, the quadratic
   character of (I1), the cyclotomic form of the pencil weights). Hence no argument whose steps
   are valid in every such field can prove antipodal closure under hypotheses that one of the
   examples satisfies. Examples of such hypothesis sets:
   {d >= 11, d > n/6, d odd, p > 7n} (64, 11, 449);
   {d >= 11, d = n/4 - 2, d = 2 mod 4, p > 3n} (64, 14, 193);
   {d = n/4 - 1, d odd, p > 11n} (32, 7, 353).
   A valid transfer must use the size of p (or of n) quantitatively. With a hypothesis
   "p > n^C" this forces C > log 449 / log 64 = 1.47 already under "d >= 11, d > n/6".
3. **PROVED (computation) / explained.** The accidental pencils are unramified at 0 and
   infinity (e_0 = e_inf = 1), except for a fraction of about 1/p with index 2, which is the
   rate of one extra random condition. All accidents at n = 64, at (32, 7, 193/257/353),
   and at (32, 5, p >= 1153) are unramified. Almost all have Galois stabiliser
   T = {1, -1}; the few exceptions are listed in 3.4. They have no power-sum coincidences
   beyond trivial or random ones. The Galois input (G) therefore has no F_p substitute for
   these objects. Where (G) does happen to hold (three classes at (32, 5, 97)), the pencil is
   still not antipodal, so (U) fails as well.
4. **The obstruction for quantitative arguments (section 5).** Norm transfer needs one cyclotomic
   integer of polynomial height lying in many distinct degree-one primes above p. The pencil's
   own data (minors, coefficient equations, ratio comparisons) have height exp(Theta(d)) and lie
   only in the |T| <= 2 primes indexed by the Galois stabiliser. Even if they lay in all n/2
   primes, the middle coefficient equations would need p > 6 binom(d, d/2), and the minors
   p > 2^{2d+3}. The only linear elements of polynomial height that we could extract from the
   pencil equations are the power-sum relations of (I2). For an unramified pencil these are
   confined to j = 1 and j = -1. In the canonical normalisation found here, their weights are
   cyclotomic but not rational. Such weights give no conjugate family. So nothing we could
   extract from the pencil equations is something norm transfer applies to.
5. **CONJECTURED (first-moment heuristic, consistent with all data).** Accidents disappear once
   p exceeds a constant: with theta = d/n, the expected number of accidental pencils is about
   exp(n H(theta)) p^{-(d-1)}, H(t) = -3t ln t - (1-3t) ln(1-3t). The threshold is
   p_crit(theta) = exp(H(theta)/theta): 1728 at theta = 1/6, 256 at theta = 1/4, independent of n.
   For n >= 512 the least admissible prime (7681 at n = 512) already exceeds p_crit(1/6). So
   the classification should transfer, for d >= n/6, at every admissible prime once n >= 512.
   At production size the exponent margin is a factor of about 20. The statement is very
   probably true. Its truth is a counting phenomenon in F_p, which no characteristic-free
   identity can see, and the only quantitative mechanism in tree does not reach it.
6. **The one quantitative tool left, with its exact requirement (section 6).** Point counting
   on phi(x) = phi(y) with a bound #(W cap mu_n^2) <= (kappa n^2 r^2 chi)^{1/3} excludes all
   production-degree pencils as soon as kappa < 27/32 = 0.84. Corvaja–Zannier have kappa = 54.
   The characteristic-zero pullbacks of the mu_16 cubic force kappa >= 0.712 for any valid
   bound of this shape. They are irreducible, have chi = 2r^2 and carry 4.5 r^2 points. Such a
   bound would therefore have to be sharp to within a factor of 1.19 of an explicit
   characteristic-zero family.

## 1. Setting and notation

p prime, n = 2^nu, n | p - 1, G = mu_n = <g> in F_p^*, exponent labels i <-> g^i. A split pencil
with three full fibres of degree d is a triple of pairwise disjoint d-sets A, B, C in G with
Z_C = alpha Z_A + beta Z_B, alpha + beta = 1 (monic locators). Put D = G \ (A u B u C),
|D| = n - 3d, phi = Z_A/Z_B, W = Z_A Z_B' - Z_A' Z_B (degree <= 2d - 2), Pi(S) = prod of S, and
p_j(S) = sum_{x in S} x^j.

Characteristic-zero dichotomy (`dyadic-three-fiber-descent.md`): for d >= 11 three full fibres
lie in one coset of mu_{N/2} or are all globally antipodal; with the base degrees 5, 7, 9, 10
this gives the classification "3d <= N and odd part of d in {1, 3}". It uses
(G) sigma: zeta -> zeta^{1+N/2} maps a pencil (A, B, C) to the pencil (sigma A, sigma B, sigma C),
and (U) the factors 1 - zeta^r (r odd, mod sign) are multiplicatively independent.
In F_p, sigma acts on mu_n as the permutation x -> x^{1+n/2} (identity on squares, negation on
non-squares), which is not a field automorphism.

## 2. The identities: what each gives, and why none can give parity

All are PROVED (short proofs indicated) and were verified by exact computation on every pencil
found: char-0 reductions at p ~ 10^9 and mod-p-only pencils at (16,3,449), (16,4,337),
(32,5,1153), (32,5,2593), (32,7,193), (64,11,193), (64,11,449), (64,14,193)
(`verify_identities.py`, `cyclotomic_weights.py`, `span_U.py`, `powersum_coincidences.py`).

**(I1) Wronskian/derivative identity.** Differentiate X^n - 1 = Z_A Z_B Z_C Z_D at a root, using
W(Z_A, Z_C) = beta W and W(Z_B, Z_C) = -alpha W: for x in A, x W(x) Z_B(x) Z_D(x) = -n/beta; for
x in C it is +n/beta; it vanishes on B u D. So X W Z_B Z_D (degree n - 1) is exactly the
interpolant on mu_n of (n/beta)(1_C - 1_A). Its X^j coefficient is
(p_{-j}(C) - p_{-j}(A))/beta. Similarly X W Z_A Z_D = interp((n/alpha)(1_B - 1_C)).
*Why it gives nothing new:* for any disjoint equal-size A, C the interpolant of 1_C - 1_A equals
X W(Z_A, Z_C) Z_{G \ (A u C)}/n. The pencil content of (I1) is only the proportionality of the
three pairwise Wronskians, which is equivalent to the pencil equations
(W(Z_A, Z_C - cZ_B) = 0 forces Z_C - cZ_B proportional to Z_A when p > d). (I1) is a
reformulation of the hypothesis, valid verbatim for the accidents.

**(I2) Power sums along the pencil, and a canonical cyclotomic normalisation (new form).**
Evaluating Z_C = alpha Z_A + beta Z_B at X = 0 gives Pi(C) = alpha Pi(A) + beta Pi(B). Hence
(PROVED) either Pi(A), Pi(B), Pi(C) are pairwise distinct and

  alpha = (Pi C - Pi B)/(Pi A - Pi B),  beta = (Pi A - Pi C)/(Pi A - Pi B),

or all three products are equal. The two-equal case is already in
`dyadic-full-fiber-degree-spectrum.md`. In the distinct case the map

  psi = (Pi(B) Z_A - Pi(A) Z_B)/(Z_A - Z_B)

fixes 0 and infinity and sends each full fibre S to the root of unity Pi(S). Its fibre
polynomials are monic-affine in the value v, so Newton's identities give: p_j of the fibre over
v is a polynomial in v of degree <= floor(j/e_inf). This yields the (I2) relations with
cyclotomic Lagrange weights:

  V_j := (Pi B - Pi C) p_j(A) + (Pi C - Pi A) p_j(B) + (Pi A - Pi B) p_j(C) = 0,  1 <= j < 2 e_inf,
  and p_j(A) = p_j(B) = p_j(C) for j < e_inf; the mirror statement at 0 holds with Pi^{-1}.

Verified, including psi(0) = 0 and psi(S) = Pi(S), on every pencil of the census files and
certificates (`cyclotomic_weights.py`: 14373 + 12 + 3 + 2 + 4 pencils). The first failure of
(I2) is exactly j = 2 e_inf in every example checked with `verify_identities.py`
(e_inf = 1, 2, 4).
*Why it gives nothing for unramified pencils:* with e_0 = e_inf = 1 only j = 1 and j = -1
survive. These are the X^{d-1} and X^1 coefficient equations. The weights are cyclotomic, not
rational, so V_j and V_{tj} are not Galois conjugates (sigma_t also moves the weights). The
in-tree norm descent needs integer weights such as (1, -1, 0) (section 5).

**(Omega) The antipodal comparison.** Omega(X) = Z_A(X) Z_B(-X) - Z_A(-X) Z_B(X) is odd, of
degree <= 2d - 1, and Omega_{AC} = beta Omega, Omega_{BC} = -alpha Omega (one cross-Wronskian for
the whole pencil). Either Omega = 0 (phi is even and every fibre is antipodal) or
#{x : x and -x in the same full fibre} <= 2d - 2. This is the translation inequality at a = -1
of `production-ratio-lifting.md`. On mu_n, Omega equals -Z_A(-x)Z_B(x) on A, Z_A(x)Z_B(-x) on B
and -(1/alpha) Z_B(x) Z_C(-x) on C.
*Span lemma (PROVED, elementary).* Let U = span{Z_A(X), Z_B(X), Z_A(-X), Z_B(-X)}. Then
dim U = 2 iff x -> -x preserves the pencil, and dim U = 3 iff exactly one member of the pencil
(up to scale) is an even or an odd polynomial (V and its image meet in a negation-stable line).
Otherwise dim U = 4. The brief's pencils <F_i(X), F_i(-X)> are the two-fibre pencils
(A_i, -A_i). They meet the three-fibre pencil only through U.
*Data* (`span_U.py`): every accidental pencil at (32,5,193) (1003 classes), (32,7,193),
(32,7,257), (32,7,353), (64,11,193) and (64,14,193) has dim U = 4, with between 0 and 16 antipodal
coincidences, well below 2d - 2. At (32, 6, 97), 3521 of the 3562 accidents have dim U = 4 and
29 have dim U = 3. Nine have dim U = 2 with x -> -x exchanging two fibres and fixing the
third, which is antipodal; this type does not occur over C at this degree. The remaining
3 are fully antipodal (Omega = 0). The comparison of phi(X) and phi(-X) therefore cannot
force Omega = 0. The dihedral comparisons (all rotations and reflections) are the complete
list of characteristic-free symmetries of the problem. The full family of their translation inequalities is satisfiable
by explicit F_4-coloured triples (`production-ratio-lifting.md`).

**(Res) Resultants and discriminants.** Res(Z_A, Z_C) = beta^d Res(Z_A, Z_B),
Res(Z_B, Z_C) = +-alpha^d Res(Z_A, Z_B), and for any S in G,
disc(Z_S) Res(Z_S, Z_{G\S}) = +- n^{|S|}/Pi(S) (complementary divisor). In char 0 these make
alpha and beta S-units (S = primes above 2) with alpha + beta = 1, and they feed (U). In F_p
every nonzero element is a unit and F_p^* is cyclic, so the identities restate the pencil
equations. By pigeonhole F_p^*/mu_n has nontrivial relations with exponents in {-2, ..., 2}
among the 1 - g^r once 3^{n/4} > (p - 1)/n, i.e. for n >= 512 at p ~ 2^158.

**(chi) Characters.** From (I1), chi_2(x Z_F'(x) Z_D(x)) is constant on each full fibre F
(chi_2 is the quadratic character of F_p). Only order 2 works, because the cofactor is
Z_B(x)^2. This is about d bits per fibre against (d - 1) log_2 p bits of pencil conditions.

**(parity of d).** Odd d only forbids phi from being even. d = 2 mod 4 enters the in-tree
local-index arguments, which assume a source symmetry (Möbius progressions, two reflections).
The accidents include odd d (5, 7, 11) and d = 2 mod 4 (6, 14) without such symmetries.

**(dyadic uncertainty, in tree).** On a 2-power cyclic group, |supp f| |supp f^| >= n holds in
every field (`DyadicMomentSupport.lean`). It is characteristic-free and true, but the pencil
gives no function of small support with small Fourier support. Both supports here have size of
order n.

## 3. Counterexamples: F_p pencils with p > n that violate the characteristic-zero structure

### 3.1 Methods (all exact; every reported pencil re-verified independently)

* `enum_pencils.cpp`: exhaustive enumeration of all dihedral classes. For each canonical A,
  hash the projective direction of Z_S - Z_A over all d-subsets S of the complement and report
  disjoint collisions. Exact F_p arithmetic. Cross-checked against a first naive version (same
  counts). Char-0 controls at p ~ 10^9 return exactly the char-0 classes: 3 at (16, 3) and
  0 at (32, 5).
* `mitm_inv.cpp`, `mitm_inv2.cpp`: meet-in-the-middle search for pencils with B = A^{-1},
  C = C^{-1}. For odd d, C contains exactly one of +-1 and m = (d - 1)/2 inversion pairs. With
  g_c(a) = (c - a)/(ac - 1) the pencil condition is exactly
  prod_{a in A} g_c(a) = -eps for one c in each pair of C, where eps = +1 if 1 in C and -1 if
  -1 in C. (From phi(1/x) phi(x) = Z_A(0)^2 and phi(+-1) = +-Z_A(0).) For even d with
  +-1 in C the target is +1. Discrete logs turn this into a subset sum in (Z/(p-1))^m. The
  symmetric family has about half as many conditions as a general triple and about the
  square root as many configurations.
* `verify_sol.py`, `classify_raw.py`, `certificates.py` (standalone, standard library only):
  pencil test in F_p and dependence test over Z[zeta_n] = Z[x]/(x^{n/2}+1).

### 3.2 Census

Exhaustive (all dihedral classes; "modp" = not a reduction of a char-0 pencil):

| n | d | role | p (classes total / modp-only) |
|---|---|---|---|
| 16 | 5 | exotic | 17 (1/1); none at the 11 primes 97 <= p <= 577 |
| 16 | 3 | char-0 cubic | 97 (6/3), 113 (9/6), 193 (5/2), 337 (5/2), 353 (4/1), 449 (4/1); 3 char-0 classes |
| 16 | 4 | power map | 97 (10/2), 113 (10/2), 337 (12/4); 8 char-0 classes |
| 32 | 5 | exotic | 97 (14373), 193 (1003), 257 (323), 353 (95), 449 (41), 577 (21), 641 (14), 673 (3), 769 (6), 929 (4), 1153 (5), 1249 (2), 1601 (2), 1697 (1), 2081 (1), 2593 (1), 4801 (1); 0 at the other 29 primes <= 5953 (all modp-only) |
| 32 | 6 | n/4 - 2; char 0: only antipodal | 97: 3565 classes, 3 char-0 (antipodal), 3562 modp-only, of which 3286 have no antipodal fibre; 193: 253 classes, 3 char-0, 250 modp-only, 207 with no antipodal and no one-parity fibre; 257: 92 classes, 3 char-0, 89 modp-only, 77 with no antipodal and no one-parity fibre; 353: 50 classes, 3 char-0, 47 modp-only, 37 with no antipodal and no one-parity fibre; 449: 40 classes, 3 char-0, 37 modp-only, 29 with no antipodal and no one-parity fibre |
| 32 | 7 | n/4 - 1, exotic | 193: 4 classes; 257: 1 class (a reflection exchanges two fibres; the third lies in the even class); 353: 1 class (reflection-symmetric, no antipodal coincidence at all); 449: none; all modp-only, unramified, \|T\| = 2. First moment (generic / inversion family): 0.07 / 1.05 at 353, 0.016 / 0.51 at 449 |

Symmetric (inversion) searches, n = 64 (no char-0 pencils exist at these degrees):

| d | role | p with pencils found |
|---|---|---|
| 11 | d >= 11, d > n/6, odd | 193 (2 classes), 257 (1), 449 (1). At 577, 7200 further symmetric trials gave no hit (expected about 0.9 pencils, so P(0) = 0.4); a short run at 641 gave none |
| 14 | n/4 - 2, odd part 7 | 193 (2 classes). At 257 there was no hit in the time spent |
| 13 | d >= 11 | No hit at 193 in about 5000 symmetric trials, where about 2 pencils were expected (P(0) = 0.14), nor in a short run at 257. The generic first moment at 193 is 1.7e4, but only the symmetric family is searchable |
| 15 | n/4 - 1 | Not attempted: the symmetric search needs about 10^6 trials at 193 (first moment: 6 generic, 11 symmetric) |

First-moment comparison (`first_moment.py`): at (32, 5) the generic prediction
T/(2n) p^{-4} is 12593, 804 and 27 at p = 97, 193, 449, against 14373, 1003 and 41 observed.
The tail at large p (5 at 1153, 1 at 4801) is heavier than the generic prediction (0.63 and
0.002). It is fed by symmetric families, which carry about half as many conditions: 6 of the
13 pencils found at p >= 1153 have a reflection exchanging two fibres, and the
inversion-symmetric family alone predicts 3.3, 0.6 and 0.2 at p = 1153, 2593, 4801. The
single pencil at p = 4801 has no symmetry. Instead it has Pi A = Pi B = Pi C (exponent sums
13, 13, 13 mod 32). That is the degenerate case of the cyclotomic-weight lemma, where the
constant-coefficient equation holds for free. Two integer congruences mod n (probability
n^{-2}) then replace one F_p condition. This family's expected count, T/(2n) n^{-2} p^{-(d-2)},
is about 0.01 per prime near 4800 and about 0.5 summed over the primes tested above 2593.
At (32, 7, 193) the prediction is 2.6 generic plus about 3 symmetric, against 4 observed. At
(32, 6) the even-d inversion-symmetric family with +-1 in C dominates, because it carries
only (d - 2)/2 = 2 conditions. Predictions are generic + symmetric against observed
mod-p-only counts:

| p | 97 | 193 | 257 | 353 | 449 |
|---|---|---|---|---|---|
| predicted | 2450 + 613 | 79 + 155 | 19 + 87 | 4 + 46 | 1 + 29 |
| observed | 3562 | 250 | 89 | 47 | 37 |

Calibration in the language of W7 of the no-go survey. A pencil imposes d - 1 conditions,
i.e. (d - 1) log_2 p / n bits per site. The counting threshold is log_2(T/2n)/n. For the
certificates, (bits, threshold) = (1.19, 1.53) at (64, 11, 193), (1.38, 1.53) at
(64, 11, 449), (1.54, 1.68) at (64, 14, 193), (1.42, 1.47) at (32, 7, 193) and (1.03, 1.38) at
(32, 6, 97). All of these sit below the generic threshold. (32, 7, 257) at (1.50, 1.47) and
(32, 7, 353) at (1.59, 1.47) lie above it. Both pencils are reflection-symmetric, so they
belong to a family with about half the conditions, and the outlier at (32, 5, 4801) belongs to
the equal-product family described above. At production the figures are 39.5 against 2.0, at
both d = 2^28 - 1 and 2^28 - 2.

Pullbacks (`pullback_check.py`): composing the (64, 11, 257) certificate with x -> x^2 and
x -> x^4 gives F_257 split pencils with three full fibres of degree 22 on mu_128 and 44 on
mu_256 = F_257^*. Both have d/n = 0.172 and odd part 11, so over C there are none. Both are
globally antipodal, so they descend and do not bear on parity. They show that the
classification itself already fails in F_p at n = 256, p = n + 1.

### 3.3 Certificates (exponent sets; point i is g^i; run `python3 -I certificates.py`)

* n = 64, p = 193, g = 125 (= 5^3), d = 11:
  A = {6,14,18,20,27,36,38,41,45,49,62}, B = {2,15,19,23,26,28,37,44,46,50,58},
  C = {0,4,10,11,13,30,34,51,53,54,60}; Z_C = 49 Z_A + 145 Z_B.
* n = 64, p = 257, g = 81, d = 11: A = {1,11,15,28,39,40,43,44,47,51,52},
  B = {12,13,17,20,21,24,25,36,49,53,63}, C = {0,2,6,7,18,23,41,46,57,58,62}.
* n = 64, p = 449, g = 391, d = 11: A = {5,16,19,20,21,26,27,49,53,55,62},
  B = {2,9,11,15,37,38,43,44,45,48,59}, C = {1,8,12,25,29,32,35,39,52,56,63}.
* n = 64, p = 193, g = 125, d = 14 = n/4 - 2 (odd part 7, the quarter-rate shape):
  A = {1,6,11,18,19,20,21,27,28,35,50,55,60,62}, B = {2,4,9,14,29,36,37,43,44,45,46,53,58,63},
  C = {0,3,8,13,16,23,24,32,40,41,48,51,56,61}; Z_C = 177 Z_A + 17 Z_B.
* n = 32, p = 193, g = 185, d = 7 = n/4 - 1 (the half-rate shape):
  A = {0,3,7,10,11,12,16}, B = {14,18,19,20,23,27,30}, C = {1,2,9,21,28,29,31}.
* n = 32, p = 257, g = 136, d = 7: A = {0,4,6,8,10,12,16}, B = {2,5,7,15,17,19,26},
  C = {1,9,11,14,22,29,31}. Here A lies in the even class but B and C do not, so the three
  fibres do not lie in one coset.
* n = 32, p = 353, g = 294, d = 7: A = {0,2,4,12,15,21,24}, B = {1,6,9,13,20,26,28},
  C = {3,8,10,16,23,27,30}. Here no point has its antipode in its own fibre.
* n = 32, p = 97, g = 28, d = 6 = n/4 - 2: A = {6,8,10,13,15,27}, B = {5,17,19,22,24,26},
  C = {0,1,4,16,28,31}.

In each case no fibre is antipodal, the three fibres do not lie in one coset of mu_{n/2}, and
the same exponent sets are not dependent over Z[zeta_n]. Except for (32, 7, 257), no fibre
lies in a single parity class.

### 3.4 What the accidents look like

* Ramification (`ram_census.py`): (e_0, e_inf) = (1, 1) for 14087 of the 14373 pencils at
  (32, 5, 97). The rest are (2,1): 142, (1,2): 141 and (3,1): 3, which is the 1/p and 1/p^2 rate
  of extra random coincidences. At (32, 5, 193) the count is 995 of 1003. At (32, 6, 97) it is
  3504 of 3565. At (32, 6, 193) it is 248 of 253, and the five exceptions are the antipodal
  pencils, where e = 2 is forced. Every accident at n = 64, at (32, 7, 193/257/353) and at
  (32, 5, p >= 1153) is unramified.
* Galois stabiliser T = {t odd : (tA, tB, tC) is an F_p-pencil} (`galois_stab_census.py`, all
  classes): at (32, 5, 97), 14370 of 14373 have T = {1, -1}. The remaining 3 have
  T = {1, 15, 17, 31} = <-1, sigma>, a subgroup containing sigma = 1 + n/2. They are not
  antipodal (d = 5 is odd). At (32, 6, 97), 3557 of 3562 accidents have |T| = 2. Of the other
  five, three are antipodal pullbacks with T = <-1, sigma>, since sigma fixes antipodal sets.
  The other two are not antipodal and have T = {1, 3, 29, 31} and {1, 11, 21, 31}; neither is
  a group and neither contains sigma. At (32, 6, 193), 248 of 250 have |T| = 2 and 2 antipodal
  ones have T = <-1, sigma>. All certificates at n = 64 and (32, 7, 193/257/353) have |T| = 2.
  Char-0 reductions have T = all odd residues.
  Consequence: input (G) fails for almost all accidents. The three sigma-stable accidents at
  (32, 5, 97) are the interesting ones. For them (G) holds in F_p, and so does its rotated
  form (sigma composed with x -> -x). For the pencil
  A = {0,4,8,10,16}, B = {3,5,19,21,22}, C = {6,15,24,26,31} (generator 28), the three-centre
  parity lemma itself fails when B (4 odd points) is the tester: A and C are not antipodal on
  the even class. That is a direct failure of (U) in F_97. For the other two, every
  parity-lemma conclusion holds, and only the degree-5 base computation (also unit and
  vanishing-sum identities) excludes them over C. Both inputs fail independently, so a
  substitute for one of them alone would not suffice.
* Power sums: J_XY = {j : p_j(X) = p_j(Y)} contains only j = n/2 (an integer identity, forced by
  B = A^{-1}) and isolated random coincidences. The weighted relation V_j = 0 holds at j = 1,
  sometimes at j = -1 (exactly when Pi A = Pi C), and at isolated j (`powersum_coincidences.py`).
* Symmetry: trivial or a single reflection exchanging two fibres.

## 4. Consequences, with status

* **REFUTED** (certificates): "for p > n [even p > 7n], three full fibres of degree d >= 11 with
  d > n/6 are antipodal, or lie in a coset of mu_{n/2}" (64, 11, 193/257/449). The same for
  d = n/4 - 2 (64, 14, 193) and for d = n/4 - 1 at n = 32 (32, 7, 193/257/353). The F_p analogue of the
  char-0 statement "every degree-6 pencil on mu_32 is antipodal" fails at p = 97 (3286 classes
  with no antipodal fibre).
* **REFUTED:** "the Galois-twisted triple (sigma A, sigma B, sigma C) of an F_p-pencil is an
  F_p-pencil". It fails for all but 3 of the 14373 accidents at (32, 5, 97), for all
  non-antipodal accidents at (32, 6, 97/193), and for every certificate. Input (G) has no
  characteristic-free replacement.
* **REFUTED:** "(G) together with the identities suffices". The three sigma-stable accidents
  at (32, 5, 97) are not antipodal, so (U) is indispensable too, and (U) fails in F_p by
  pigeonhole once 3^{n/4} > (p - 1)/n.
* **PROVED** (logic): any proof of a transfer theorem must use a hypothesis that fails at the
  certificate parameters. Characteristic-free identities plus degree counting are excluded.
  So are hypotheses of the form p > c n with c <= 7, or p > n^C with C <= 1.46, under
  {d >= 11, d > n/6} (64, 11, 449). Under {d = n/4 - 1} the bounds become c <= 11 and
  C <= 1.69 (32, 7, 353).
* **PROVED** (elementary, new form): the cyclotomic pencil weights and the canonical map psi of
  section 2. The span lemma for U. These are true but do not help (section 5).
* **CONJECTURED** (first moment plus data): p_crit(theta) = exp(H(theta)/theta) as in section 0.
  Concretely, for d >= n/6 with odd part > 3 and n >= 512 no admissible prime carries a split
  pencil with three full fibres. Expected numbers (generic / inversion-symmetric family) at the
  least admissible primes:

  | n | p | d = n/6 | d ~ n/5 | d = n/4 - 1 |
  |---|---|---|---|---|
  | 256 | 257 | 2.6e30 / 1.1e16 (d=43) | 2.4e20 / 1.0e11 (d=51) | 0.004 / 0.39 (d=63) |
  | 256 | 769 | 2.6e10 / 1.1e6 | 4e-4 / 0.13 | 1e-32 / 7e-16 |
  | 512 | 7681 | 5e-59 / 6e-29 (d=85) | 4e-105 (d=102) | 7e-190 / 2e-94 (d=127) |
  | 1024 | 12289 | 2e-151 / 4e-75 (d=171) | 1e-247 (d=204) | 0 / 3e-215 (d=255) |

  The pullback x -> x^k turns an accident at (n', d', p) into
  an antipodal accident at (n'k, d'k, p) whenever n'k | p - 1, for example
  (64, 11, 257) -> (256, 44, 257) (verified). Such pullbacks descend, so they do not affect
  the parity question, only the base of the descent. For n >= 512 they would need a base
  accident at p >= 7681, which the same count excludes. For the production degrees
  d = 2^28 - 1 (odd: no pullbacks) and 2^28 - 2 (pullback only from (2^29, 2^27 - 1), again
  theta ~ 1/4), the generic first moment is exp(-4.1 * 10^9) already at p ~ 2^30, the smallest
  admissible scale, and exp(-2.8 * 10^10) at p ~ 2^158. The inversion-symmetric families give
  exp(-2.0 * 10^9) and exp(-1.4 * 10^10): the odd family at d = 2^28 - 1, and the even family
  with +-1 in C at d = 2^28 - 2. The even family is the one that dominates the (32, 6) data.

## 5. The obstruction for quantitative (norm) arguments

Write P_t = (p, zeta - g^t) for the degree-one primes of Z[zeta_n] above p. Suppose the three
products are pairwise distinct; otherwise use the 2 x 2 minors throughout. An F_p-pencil with
exponent sets (A, B, C) relative to g means that the elements
mu_k = (Pi A - Pi B) e_k(C) - (Pi C - Pi B) e_k(A) - (Pi A - Pi C) e_k(B), 1 <= k <= d - 1, lie in
P_1, or equivalently that the 2 x 2 minors do. Together they lie in P_t exactly when t is in T.
A norm argument concludes mu = 0 from p^z | N(mu) with z = #{t : mu in P_t} > log|N(mu)| / log p.

* Heights: |sigma(e_k)| <= binom(d, k), so log|N(mu_k)| is about (n/2) log binom(d, k). For the
  middle k this is of order n d. With z <= |T| = 2 for an accident this is hopeless. Even with
  z = n/2 (full Galois stability) the conclusion mu_k = 0 needs p > 6 binom(d, k). At
  p ~ 2^158, d ~ 2^28 this holds only for k <= 5 (and for the 2 x 2 minors only if
  2^{2d+3} < p, i.e. d < 78). Multiplying many elements of the same prime gains nothing:
  p^z | N(prod mu_x) exactly balances the larger norm.
* Small elements (an observation, not a theorem): every element of polynomial height that we
  could derive from the pencil equations is a linear form in the indicator functions, i.e. a
  power-sum relation. By (I2) such relations exist beyond j = +-1 only with ramification. The
  elements mu_k with k or d - k bounded have height d^{O(1)}. They are not linear, but they too
  lie only in the |T| primes. With integer weights (1, -1, 0), the in-tree descent (`DyadicFoldedNorm.lean`,
  e_0 + e_inf <= 100,527,252) works because p_j(A) - p_j(B), j odd, are Galois conjugates of one
  element of height O(d) and so lie in z distinct primes. Unramified pencils, which is what every
  accident found is, have no such interval. With the cyclotomic weights of section 2 the family
  V_j is not conjugate-closed. sigma_t(V_j) involves the weights Pi(S)^t, so V_j in P_1 for many
  j gives many elements in one prime, not one element in many primes.
* Unit form of the same wall: even granting (G), the char-0 step (U) must show v = 0 for
  v in {-2..2}^{n/4}, given that the products prod_r (1 - zeta^{r-x})^{v(r)} are roots of unity
  at every test point x of the even part C_e of a fibre. In F_p this says that the
  convolution of v with the discrete logs ell_r = log(1 - g^r) mod (p - 1)/n vanishes on C_e.
  That is a short-vector question for an explicit lattice of index about p^{|C_e|} in
  Z^{n/4}. It is expected by counting when p^{|C_e|} >> 5^{n/4}. No structure of the ell_r is
  known that proves it, which is the formulation of the wall in `grand-challenge-theory.md`
  section 7B.

Precise statement of what is missing: **a mechanism producing, from an unramified split pencil
in F_p, a single cyclotomic integer of polynomial height (in n) that lies in at least
~ n log n / log p distinct primes P_t.** Nothing in the identities of section 2 does this. The
accidents show that, at least for n <= 64, such a mechanism cannot be characteristic-free. It
has to fail at the certificate primes.

## 6. What could still work (filter of the no-go survey section 8 applied)

* Not identities: section 4 excludes any p-uniform algebraic route at the certificate sizes.
* Not norm size: section 5.
* Counting or large-sieve over primes gives "most p" statements, not the two named primes. The
  bad-prime set B(n, d) is finite, but the union bound over 3^n triples is useless.
* The one p-quantitative structural tool that applies is point counting on the correspondence
  (Stepanov / Corvaja–Zannier). It needs p > 12 n^2 r^2, so it is silent at the small
  certificates. Its required strength can be computed exactly (`cubic_curve.py`, PROVED
  arithmetic):
  - Each off-diagonal component W of phi(x) = phi(y), of bidegree (r, r), carries at least
    3dr points of mu_n^2 (`production-fiber-correspondence.md`). Suppose a bound of
    Corvaja–Zannier shape #(W cap mu_n^2) <= (kappa n^2 r^2 chi)^{1/3} holds, with
    chi <= 2r^2 and p large. Then every component of a pencil of degree d is excluded once
    kappa < 27 d^3 / (2 n^2 (d - 1)). This is 27/32 = 0.84 up to O(1/n) at d = n/4, n/4 - 1 and
    n/4 - 2, and the bound is sharp for a one-component pencil with chi = 2r^2 (CONDITIONAL on
    the shape of the bound). Corvaja–Zannier have kappa = 54, a factor 64 away.
  - Lower limit from characteristic 0: the off-diagonal curve of the mu_16 cubic is an
    irreducible smooth (2,2)-curve of genus 1 with 18 points of mu_16^2. The zeros and poles of
    x and y are 8 distinct simple points, so x, y and xy are non-squares, and its preimage under
    (x, y) -> (x^k, y^k) is irreducible for every k = 2^m (Kummer theory with Nakayama at the
    prime 2). It has bidegree (2k, 2k), chi = 2r^2 and 18k^2 = 4.5 r^2 points of
    mu_{16k}^2. These curves reduce to F_p, so any valid bound of that shape needs
    kappa >= 4.5^3/2 (1/8)^2 = 0.712.
  - The window [0.712, 0.84) is narrow, and Stepanov constants are far from sharp. A bound of a
    different shape, or one that uses the primitivity of accidental pencils (monodromy
    A_d or S_d, no pullback structure), is not excluded by this comparison. This is the most
    promising direction left, and it is a problem in Diophantine geometry over finite fields,
    not an identity.
* The descent bookkeeping is not the bottleneck. If a p-quantitative theorem gave the
  dichotomy "coset or globally antipodal" for d > n/6 at p ~ 2^158, the production cases would
  follow at once: d = 2^28 - 1 is odd and 3d > n/2; d = 2^28 - 2 halves once to an odd degree
  with 3d' > n'/2. One application, respectively two, would suffice.

## 7. Scripts and reproduction (all in `scripts/probes/transfer_identities/`)

* `enum_pencils.cpp` (g++ -O3 -std=c++17 -pthread): exhaustive census, `./enum_pencils N d p threads`.
* `mitm_inv.cpp`, `mitm_inv2.cpp`: inversion-symmetric meet-in-the-middle searches
  (`./mitm_inv N d p trials seed [maxsol]`, `./mitm_inv2 N d p mode trials seed [maxsol]`).
* `pencil_lib.py` (shared exact arithmetic), `census.py`, `classify_raw.py`, `verify_sol.py`,
  `verify_identities.py`, `galois_stab_census.py`, `symmetry.py`, `powersum_coincidences.py`,
  `cyclotomic_weights.py`, `span_U.py`, `ram_census.py`, `parity_lemma_check.py`,
  `pullback_check.py`, `cubic_curve.py`, `first_moment.py`, `certificates.py` (standalone).
* Raw outputs: `raw_*.txt` (enum_pencils), `sol_*.txt`, `mitm*_*.txt` (searches),
  `census_32_5.jsonl`.
* Completed: (32, 6) at p = 97, 193, 257, 353, 449, and (32, 7) at 193, 257, 353, 449.
  Searches without hits: (64, 11) at 577 (7200 trials) and 641, (64, 13) at 193 (about 5000
  trials) and 257, and (64, 14) at 257. The (32, 7) runs at p >= 577 (first moment about 0.2
  each) were stopped unfinished at the final write-up. These runs can only add certificates,
  and none of the conclusions depends on them.
