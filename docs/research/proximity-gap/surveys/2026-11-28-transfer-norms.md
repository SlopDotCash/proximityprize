# Transfer wall: norm, lattice and Galois methods in Z[zeta_n]

Status: v4 (complete; all computations listed in Section 6 finished).
Scripts and data: `scripts/probes/transfer_norms/`
(file names below are relative to that directory).

Labels: **PROVED** (proof given here; every lemma was also checked by exact computation on small
cases), **CONDITIONAL**, **CONJECTURED**, **REFUTED**, **COMPUTED** (exact computation; no claim
beyond the cases computed), **HEURISTIC**.

## 0. Summary

**Outcome: a sharp obstruction.** For pencils unramified at 0 and infinity, no norm-size argument
can prove the transfer theorem at the production parameters. The obstruction is explicit:

* The pencil property at the prime P_g = (p, zeta - g) of Z[zeta_n] is equivalent to d - 1
  congruences E_i in P_g, i = 1..d-1, on explicit cyclotomic integers E_i whose coefficients grow
  like binom(d, i) (Proposition 2; Case I, and similarly with elements eps_i in Case II). Each congruence is automatically accompanied by its reflection
  (E_i in P_{g^{-1}}), because x -> 1/x preserves mu_n and maps pencils to pencils. Nothing else is
  formally forced: the only power maps of mu_n that are restrictions of Moebius maps are x -> x^{+-1}
  (Lemma 5), and the only forced linear relations among power sums of an unramified pencil sit at the
  frequencies 0, +-1 (Lemma 3, proved for the generic pencil; for split pencils supported by all
  data). In every accidental pencil computed, the forced elements lie in
  P_{g^{+-1}} and in further primes above p only at the random rate 1/p (one Galois pair at
  (n, d, p) = (32, 6, 97), where the single surviving level has norm 2^4 * 97^4, is the exception that
  Proposition 5' predicts).
* A norm certificate needs one element in many primes: at n = 2^30, p ~ 2^158 at least
  3.4 * 10^6 primes for any certificate on a folded indicator difference (pigeonhole), and at least
  5.0 * 10^7 for the AM-GM argument to close (Theorem 6). An unramified pencil supplies two.
* Even if the missing Galois input were restored in its strongest form (every pencil condition at
  all n/2 primes above p), norm size would lift only the Newton coefficient relations of degree at most
  5 (PROVED), and, for typical configurations, not one locator-ratio comparison: the 2-units involved
  have log-height per conjugate about 100 times log p at n = 2^30 (crossover near n ~ 2^17)
  (Proposition 7; computed on random configurations). So the characteristic-0
  proof (Galois automorphism zeta -> -zeta plus independence of the units 1 - zeta^r) cannot be
  transported by norm size even in principle; a transfer proof must bound lattice minima beyond
  AM-GM or use non-norm input.

Answers to the four tasks:

* **(a) PROVED.** The fibre products prod A, prod B, prod C (elements of mu_n) are either pairwise
  distinct (Case I) or all equal (Case II). In Case I the affine target coordinate
  tau = (-1)^d (constant term) sends each split fibre to its product, X = 0 to 0, X = infinity to
  infinity, so **lam = (prod A - prod C)/(prod B - prod C)**, the reduction of an explicit cyclotomic
  number that is never real in characteristic 0. "lam a small rational" therefore never occurs in
  Case I in characteristic 0 (it occurs in Case II: alpha in {-1, 2}, i.e. lam in {2, 1/2}, for 28 of the 748 Case-II
  characteristic-0 triples on mu_16). Eliminating lam gives one small element nu_+ (Case I) or
  theta (Case II) in exactly the two primes P_{g^{+-1}}. With ramification the (I2) doubling lands on a
  single element only at frequencies j = 1 mod n/2^a with 2^a = gcd(n, s_A - s_B, s_A - s_C) <= n/4.
  Bilinear elimination between pairs of frequencies (elements gamma_t) never beats the direct
  power-sum element. Exact forced prime counts: Proposition 4.
* **(b) PROVED + COMPUTED.** alpha(E) in P_{g^k} iff alpha(kE) in P_g. One element lands in many
  primes exactly when (i) many power-map images C^k of the configuration are again pencils, or (ii)
  the element is a power-sum statistic of a ramified pencil, or (iii) by accident. Only k = +-1 is
  formal. Exactly (Proposition 5'): in Case I, T(C) = {k : C^k is a pencil} is the intersection of
  the prime sets J(E_i) of the levels that do not vanish in characteristic 0, so
  |T| <= min log|N(E_i)|/log p. Computed: T = {+-1} for 4,879 of the 4,886 accidental classes found
  (n = 16, all p < 6000; n = 32, d = 5 at ten primes and d = 6 at p = 97, 193; n = 64, d = 11 at
  p = 257); the exceptions are five antipodal pull-backs (k = +-15 acts trivially) and one Galois pair
  {E, 3E} at (32, 6, 97), where three of the five levels vanish in characteristic 0 and the surviving
  level has norm exactly 2^4 * 97^4, i.e. lies in exactly four primes.
* **(c) PROVED (barrier, quantified).** Theorem 6 and Proposition 7 above. The best a two-prime
  certificate can do is exclude a given Case-I configuration when p^2 > |N(nu_+)|, which holds
  uniformly only for log2 p > (n/8) log2(36 d), about 4.5 * 10^9 at production (Corollary 6' gives
  the whole reach at p ~ 2^158: all pencils only for n <= 16, and n = 32 with d <= 9). The in-tree ramification bound
  e_0 + e_inf <= 100,527,252 is the best contradiction obtainable from the forced memberships of
  Proposition 4: the only element with a better prime-to-height ratio (nu_+ when the three products lie
  in one coset of mu_4, forced to vanish once e_0 + e_inf > about 7.5 * 10^7) has no descent, since
  nu_+ = 0 is only an n/2-periodicity condition on a signed sum of six translates of the fibres.
* **(d) PROVED (linear shadow) + COMPUTED.** Four full fibres add the Lagrange frequency +-2, on a
  different element, again in two primes; partial fibres give no cyclotomic linear relation (their
  power sums contain roots outside mu_n). No accidental pencil at n = 16 has a fourth full fibre.

Data highlights (COMPUTED). Every accidental pencil at n = 16 is unramified; at n = 32, d = 5,
p = 193, 8 of 1003 classes have e_0 or e_inf = 2. Case-I accidents are explained by nu_+ with
v_p(N(nu_+)) = 2 (N(nu_+) = 8 p^2 at p = 1697, N(nu_+) = 2^4 31^2 p^2 at p = 2081). Case-II accidents
dominate once p > n^2 (heuristically they trade one F_p condition for two conditions mod n) and are the
last to disappear: n = 16 up to p = 449, n = 32, d = 5 up to p = 4801. Where the two-prime element
vanishes in characteristic 0, the next level (epsilon_2, quadratic in the indicators) again lies in
exactly P_{g^{+-1}} with v_p(N) = 2.

## 1. Setup

p prime, n = 2^nu | p - 1, g of order n in F_p. For h of order n put P_h = ker(Z[zeta] -> F_p,
zeta -> h); these are the n/2 degree-one primes above p, and P_{g^k} = sigma_k^{-1}(P_g) for the
Galois automorphism sigma_k: zeta -> zeta^k. Exponent configuration E = (A, B, C): pairwise disjoint
d-subsets of Z/n (points g^a). pi_X = sum_{x in X} zeta^x; s_X = sum of exponents of X mod n (so
prod_{x in X} g^x = g^{s_X}); e_i(X) = i-th elementary symmetric function of {zeta^x : x in X}
(reductions: those of {g^x}). Split pencil: Z_C = alpha Z_A + (1 - alpha) Z_B, all monic of degree d
(any dependence has nonzero coefficients because the fibres are disjoint). Coefficient energy of
alpha in Z[zeta] = squared Euclidean norm of its vector in the power basis of Z[x]/(x^{n/2}+1).

(I1) and (I2) hold as stated in the brief. (I1) was checked exactly in the normalisation
P = Z_B, Q = Z_A - Z_B, F_c = P - c Q (so c_A = -1, c_B = 0, c_C = -alpha and
X^n - 1 = Z_A Z_B Z_C S with no extra constant): x W(x) Q(x) S(x) = -n/prod_{l != i}(c_i - c_l) at
every split-fibre point of all 45 accidental classes at n = 16 (`verify_I1.py`). With Q = G (the member
through infinity),
K = X W G^{r-2} S has degree n - (r - 1) e_inf and is the interpolant of -n sum_i w_i 1_{A_i}; so at
the level of linear statistics (I1) contains exactly (I2). The Lagrange weights are taken in the
affine coordinate in which X = infinity lies over infinity.

## 2. Task (a): the cross ratio, elimination, and prime counts

**Lemma 1 (constant-term normalisation; PROVED).** Exactly one of:
Case I: g^{s_A}, g^{s_B}, g^{s_C} pairwise distinct; then
alpha = (g^{s_C} - g^{s_B})/(g^{s_A} - g^{s_B}) and lam = (g^{s_A} - g^{s_C})/(g^{s_B} - g^{s_C});
Case II: g^{s_A} = g^{s_B} = g^{s_C}, equivalently phi(0) = phi(infinity) for phi = Z_A/Z_B.
*Proof.* At X = 0: g^{s_C} = alpha g^{s_A} + (1 - alpha) g^{s_B}. If g^{s_A} != g^{s_B} this gives
alpha; alpha not in {0, 1} (else Z_C = Z_B or Z_A) gives g^{s_C} not in {g^{s_A}, g^{s_B}}. If
g^{s_A} = g^{s_B} then g^{s_C} = g^{s_A}. lam = 1 - 1/alpha is the weight with
Z_A - lam Z_B + (lam - 1) Z_C = 0. QED.

*Geometric form.* For F_c = F_0 + c G, tau(c) = (-1)^d F_c(0) is affine in c; tau(c_i) = prod A_i on
every split fibre, tau = 0 on the fibre through X = 0, and tau = infinity on the fibre through
X = infinity (Case II is G(0) = 0). So for r split fibres in Case I the (I2) weights are
w_i = prod_{l != i}(tau_i - tau_l)^{-1} with tau_i in mu_n, and lam is the cross ratio of the three
fibre products with infinity.

*Corollary (PROVED).* In Case I, lam is the reduction mod P_g of
lam~ = (zeta^{s_A} - zeta^{s_C})/(zeta^{s_B} - zeta^{s_C}) = (1 - zeta^v)/(1 - zeta^u),
u = s_B - s_C, v = s_A - s_C, nonzero and distinct mod n. Since arg(1 - e^{it}) = (t - pi)/2 on
(0, 2 pi), lam~ is real in a complex embedding only if u = v. Hence in characteristic 0 a Case-I pencil
never has real (a fortiori rational) lam, and in F_p "lam = r/s, a small rational" is the accidental
congruence p | N(s(1 - zeta^v) - r(1 - zeta^u)). In Case II, lam can be rational in characteristic 0
(Section 6: alpha in {-1, 2} for 28 of 748 Case-II triples on mu_16, i.e. one fibre locator is the
average of the other two). The dichotomy of the brief is thus refined: in Case I the Lagrange vector
always has small *cyclotomic* coefficients after clearing denominators,
V v = (zeta^{s_B} - zeta^{s_C}) 1_A + (zeta^{s_C} - zeta^{s_A}) 1_B + (zeta^{s_A} - zeta^{s_B}) 1_C,
but its coefficients are fixed constants, not conjugated with the frequency (Proposition 4).
Checked exactly (`verify_lemmas.py`) on all 1464 characteristic-0 triples of mu_16 (Case I/II: 600/728,
64/0, 52/20 at d = 2, 3, 4; no triple at d = 5; no mixed case; alpha = (1 - zeta^u)/(1 - zeta^v)
exactly in Q(zeta_16)), and on every accidental pencil (`invariants.py`, field `lam_cyclotomic`).

**Proposition 2 (the pencil as two-prime congruences; PROVED).** In Case I put
E_i := (zeta^{s_A} - zeta^{s_B})(e_i(C) - e_i(B)) - (zeta^{s_C} - zeta^{s_B})(e_i(A) - e_i(B)),
1 <= i <= d - 1. Then (A, B, C), with pairwise distinct exponent sums, is a split pencil at P_g iff
E_i in P_g for all i; and then also E_i in P_{g^{-1}} for all i. Here
nu_+ = (zeta^{s_B} - zeta^{s_C}) pi_A + (zeta^{s_C} - zeta^{s_A}) pi_B + (zeta^{s_A} - zeta^{s_B}) pi_C
(coefficient energy <= 36 d; E_1 = +nu_+), and E_i has coefficients of size <= 6 binom(d, i)
(the two terms zeta^{s_B} e_i(B) cancel, leaving six signed copies of e_i).
In Case II with pi_A - pi_B not in P_g the same holds for
eps_i := (pi_A - pi_B)(e_i(C) - e_i(B)) - (pi_C - pi_B)(e_i(A) - e_i(B)), 2 <= i <= d - 1; at the
first level the element is theta := c sigma_{-1}(a) - sigma_{-1}(c) a (a = pi_A - pi_B,
c = pi_C - pi_B), which lies in P_g and P_{g^{-1}} (eps_{d-1} is a unit multiple of theta).
*Proof.* Lemma 1 gives alpha in Case I; the pencil is the coefficientwise identity
Z_C - Z_B = alpha(Z_A - Z_B), whose X^0 and X^d coefficients hold by the choice of alpha and whose
X^{d-i} coefficient is E_i in P_g. Inversion x -> 1/x maps pencils to pencils and E to -E, and
E_i(-E) = sigma_{-1}(E_i(E)) (all elements are built uniformly from zeta and the pi's), so
E_i(E) in sigma_{-1}^{-1}(P_g) = P_{g^{-1}}. In Case II all constant terms agree, so the monic
reciprocal polynomials satisfy the same relation with the same alpha; eliminating alpha between the
frequencies 1 and -1 gives theta(g) = 0, and theta is anti-invariant under sigma_{-1}. QED.
Checked (`levels.py`): for all 865 Case-I classes at n = 32, d = 5, p = 193, each of E_1, ..., E_4 lies
in P_{g^{+-1}}; the numbers of further memberships are 54, 60, 60, 54, against the random expectation
865 * 14/193 = 62.7.

**Remark 2' (one prime of the real subfield; PROVED).** The pencil is also equivalent to the d - 1
ratio congruences u_y := Z_A(zeta^{x_0}) Z_B(zeta^y)/(Z_A(zeta^y) Z_B(zeta^{x_0})) = 1 mod P_g, y in C.
For |A| = |B| every such 2-unit is real: sigma_{-1} multiplies each A-factor by zeta^{y - x_0} and each
B-factor by zeta^{x_0 - y}, so sigma_{-1}(u_y) = u_y exactly (checked in Z[zeta_16], Z[zeta_32] on 400
random configurations, `real_unit_check.py`). Hence **all forced arithmetic of a split pencil sits at
the single prime P_g^+ = P_g cap K^+ of K^+ = Q(zeta_n)^+** (degree n/4), which splits as
P_g P_{g^{-1}} in K; the other n/4 - 1 primes of K^+ above p carry nothing formally. One by-product:
the in-tree sufficient condition p > 2^{(2d+1)N/2} for lifting two-site comparisons
(dyadic-three-fiber-descent.md, last paragraph) improves to **p > 2^{(2d+1)N/4}**, because
delta = Z_A(zeta^x)Z_B(zeta^y) - Z_A(zeta^y)Z_B(zeta^x) then lies in P_g P_{g^{-1}} and p^2 | N(delta)
(verified: v_p(N(delta)) >= 2 on all 45 accidental classes at n = 16). This is still far from the
production range.

**Lemma 3 (generic linear shadow; PROVED).** Let F_c = F_0 + c G, F_0 monic of degree d, deg G = d - 1
(e_inf = 1), all coefficients indeterminate except the constant terms, characteristic 0 or > d, and
c_1, c_2, c_3 distinct. If mu in K^3 (allowed to depend on the c_i and the constant terms) satisfies
sum_i mu_i p_j(F_{c_i}) = 0 identically for some 2 <= j <= d, then mu = 0. For j = 1 the solutions are
the multiples of the Lagrange weights; for j = 0, mu . (1,1,1) = 0.
*Proof.* Write e_l(c) = a_l + c b_l. Specialise a_l = b_l = 0 for 2 <= l <= min(j, d - 1). Then
p_j(c) = (a_1 + c b_1)^j, plus a term affine in c if j = d. The coefficients of a_1^{j-l} b_1^l for
l = 0, 1, 2 give mu . (1, c, c^2) = 0 up to the nonzero factors binom(j, l); the Vandermonde forces
mu = 0. QED. Numerically confirmed (`verify_lemmas.py`; random F_0, G over F_{2^61-1}, fixed constant
terms: the span of (p_j(c_1), p_j(c_2), p_j(c_3)) has rank 3 for 2 <= j <= d - 1 and rank 2 for j = 1,
at d = 4, 6, 9). The mirror statement holds at the frequencies -j. For *split* pencils the statement
that no further linear relation is forced is CONJECTURED (it cannot be proved by exhibiting pencils at
degrees where none exist); all data agree with it.

**Proposition 4 (forced primes of one element; PROVED).** Let 2^a = gcd(n, s_A - s_B, s_A - s_C)
in Case I (2^a <= n/4 because the three products are distinct in a coset of mu_{n/2^a}). Odd
frequencies only (even ones are conditions in subfields, used in tree after squaring).
1. pi_X - pi_Y (any two fibres): P_{g^j} for odd 1 <= j < e_inf and P_{g^{-j}} for odd 1 <= j < e_0;
   floor(e_inf/2) + floor(e_0/2) primes (the in-tree mechanism).
2. nu_+ (Case I): the primes of item 1, P_{g^{+-1}}, and P_{g^j} for odd j in [e_inf, 2 e_inf) with
   j = 1 mod n/2^a, together with the mirror set; at most ceil(e_inf/4) + ceil(e_0/4) beyond item 1.
3. theta (Case II): P_{g^{+-j}} for odd 1 <= j < 2 min(e_0, e_inf), i.e. 2 min(e_0, e_inf) primes
   (in Case II both ends carry the same lam).
4. gamma_t := a~ sigma_t(b~) - sigma_t(a~) b~, a~ = pi_A - pi_C, b~ = pi_B - pi_C (the bilinear
   relations a_j b_k = a_k b_j eliminating lam between the frequencies j and k = tj): P_{g^j} for odd j
   in the window W = [1, 2 e_inf) with tj mod n in W. For t != 1 this is at most about e_inf/3 primes
   (t = 3 or 1/3) plus (2 e_inf)^2/n.
*Proof.* Item 1: the three monic fibre polynomials agree in degrees d-1, ..., d-e_inf+1 (mirror at 0),
and Newton. Item 2: (I2) gives, for j < 2 e_inf, the relation with the frequency-one constant vector
kappa = (zeta^{s_B} - zeta^{s_C}, zeta^{s_C} - zeta^{s_A}, zeta^{s_A} - zeta^{s_B}); it is
sigma_j(nu_+) in P_g exactly when sigma_j fixes the line K kappa, i.e. when (zeta^{j s_X})_X lies in the
span of (1,1,1) and (zeta^{s_X})_X. An affine map of C taking three points of the unit circle to three
points of the unit circle is a rotation, so this holds iff (j - 1)(s_X - s_Y) = 0 mod n. Items 3, 4 are
the same elimination plus counting. QED.
*Comparison.* AM-GM needs z > (n/4) log2(E)/log2 p primes for energy E. Item 1 with the in-tree energy
3D gives the published e_0 + e_inf <= 100,527,252. nu_+ (E <= 36 d) in the subcase 2^a = n/4 lies in
(3/4)(e_0 + e_inf) primes, so nu_+ = 0 in characteristic 0 once e_0 + e_inf > about 7.5 * 10^7 in
that subcase. But nu_+ = 0 says only that F = sum_cyc (1_{A + s_B} - 1_{A + s_C}) is n/2-periodic
(2-power vanishing sums are n/2-periodic coefficient functions); unlike pi_A - pi_B = 0 it gives no
antipodal symmetry of a fibre and no descent, so the in-tree bound is not improved. theta has twice the
primes but squared height (no gain); gamma_t has fewer primes and squared height. Hence the in-tree
bound is the best contradiction these forced memberships give.

## 3. Task (b): the (Z/n)^* action

**Lemma 5 (Galois transport; PROVED).** For alpha(E) built uniformly from zeta and the pi_X
(so sigma_k alpha(E) = alpha(kE)): alpha(E) in P_{g^k} iff alpha(kE) in P_g, iff the point configuration
of k-th powers {x^k} satisfies the defining condition of alpha. For 2 <= k <= n - 2 the power map
x -> x^k on mu_n is not the restriction of a Moebius map: x^k (c x + d) - (a x + b) would have n roots
and degree at most n - 1, forcing a = b = c = d = 0. Rotations fix every P_h. Hence the only formal
transport of pencil-forced congruences is P_g <-> P_{g^{-1}}.

So **one element lands in many primes exactly when** (i) many power images C^k of the configuration
are again pencils (true for every k when C reduces from characteristic 0; there T = (Z/n)^*), or (ii)
it is a power-sum statistic of a ramified pencil (Proposition 4), or (iii) by accident, each further
prime with probability about 1/p.

COMPUTED (`invariants.py`, `analyze_c.py`, `levels.py`): T = {1, -1} for every accidental pencil in
the following sets (for n = 32, d = 6 see Proposition 5') (n = 16: 45 classes at p = 97, 113, 193, 337, 353, 449; n = 32, d = 5: 1003 + 3 + 6 + 4 + 5 + 2 + 1 +
1 + 1 + 1 = 1027 classes at p = 193, 673, 769, 929, 1153, 1249, 1697, 2081, 2593, 4801; n = 64,
d = 11: the two classes at p = 257 found by the parallel note's meet-in-the-middle search, re-verified
here with independent code, `check64.py`: both unramified, Case I, J(nu_+) = {+-1}, v_p N(nu_+) = 2).
Extra memberships of nu_+ occur at the random rate (53 of 865 Case-I classes at p = 193, expectation
62.7).

**Proposition 5' (the transport set exactly; PROVED, checked).** In Case I,
T(C) = intersection over i of J(E_i), where J(alpha) = {k odd : alpha in P_{g^k}} and J(0) = all.
(C^k is a pencil at P_g iff E_i(kE) = sigma_k(E_i(E)) in P_g for all i iff E_i(E) in P_{g^k} for all
i; kE is again Case I since k is invertible.) Since p^{|J(alpha)|} divides N(alpha) for alpha != 0,
|T(C)| <= min over the nonzero E_i of log|N(E_i)|/log p. So the pencil itself lands in many primes
exactly when every level E_i that does not already vanish in characteristic 0 lies in many common
primes; a characteristic-0 pencil is the case where all E_i vanish.
Checked (`tformula.py`) on all 3098 Case-I classes at n = 32, d = 6, p = 97 (`penc` output, 3565
classes in all): the formula holds in every case. The characteristic-0 vanishing patterns
Z = {i : E_i = 0} found: Z = {} (2760 classes, |T| = 2), Z = {1,...,5} (3 characteristic-0 pencils,
|T| = 16), Z = {1,3,5} (14: three antipodal pull-backs of mu_16-pencils with e_0 = e_inf = 2 and
T = {+-1, +-15}, and 11 unramified non-pull-backs with |T| = 2), Z = {3} (311, almost all
unramified), Z = {2,3,4} (7), Z = {2,4} (2), Z = {1,5} (1) (`zpatterns.py`). So about 11% of the
accidental Case-I pencils here are partial lifts: some levels hold exactly in characteristic 0 and
only the others are accidental congruences (why the middle level E_3 vanishes so often is not
explained here; OPEN). The only accidental classes with T beyond the
pull-back symmetry are the pair E, 3E (T = {+-1, +-3} and {+-1, +-11}; the pair noted in a parallel
report): there E_2 = E_3 = E_4 = 0 in characteristic 0 and the remaining level E_1 (and its reflection
E_5) has N(E_1) = 2^4 * 97^4 exactly, so its norm alone forces it into precisely four primes, which are
P_{g^{+-1}}, P_{g^{+-3}}. No Moebius map over F_97 carries E to 3E (`texception2.py`). This is the
mechanism of (b) in miniature: transport needs one small surviving element in many primes, and its
norm caps the number of primes.

## 4. Task (c): what norm size can and cannot do for unramified pencils

**Theorem 6 (barrier; PROVED).**
(i) A nonzero alpha in Z[zeta_n] of coefficient energy E lying in z distinct primes above p satisfies
p^z <= |N(alpha)| <= E^{n/4} (AM-GM over the n/2 embeddings, Parseval).
(ii) If a family V in Z[zeta_n] has more than p^z members, then for any z primes there are v != v' in
V with v - v' in all of them; so "alpha in these z primes, and alpha satisfies the coefficient bounds
of V - V" never implies alpha = 0.
(iii) For unramified pencils the formally forced memberships are those of Proposition 2: two primes per
element.
*Numbers at n = 2^30, p ~ 2^158.* Take V = {pi_A - pi_B : A, B disjoint d-sets inside one set of
representatives of mu_n/{+-1}} (injective; |V| >= binom(2d, d) ~ 2^{n/2 - 18}). Then (ii) needs
z >= 3.4 * 10^6; (i) with E = 3D needs
z >= 5.0 * 10^7; with E = 36 d (nu_+) z >= 5.6 * 10^7. The same pigeonhole applies to nu_+ (fix the
exponent sums and B, C; then A -> nu_+ is injective). The two-prime certificate excludes a Case-I
configuration with nu_+ != 0 exactly when p^2 > |N(nu_+)|; uniformly in the configuration this is
guaranteed only for log2 p > (n/8) log2(36 d) ~ 4.5 * 10^9, and typical values of log2 |N(nu_+)| are of
order (n/4) log2(6 d) ~ 8 * 10^9, against 2 log2 p = 316.
**Consequently no norm-size certificate built on the forced memberships can exclude unramified pencils
once n >= 2^{10} (n/2 > 2 log2 p + O(log n)) at p ~ 2^158.**

**Corollary 6' (the whole reach of two-prime norm size at p ~ 2^158; PROVED, arithmetic only).**
With the two forced primes, the crude bound p^2 > 2^{(2d+1)N/2} (Remark 2') lifts every three-fibre
pencil on mu_N for N = 16 (all d <= 5) and for N = 32 with d <= 9; at N = 64 only d <= 4. The
first-level relation nu_+ = 0 (one linear condition in characteristic 0, not the pencil) is forced
for N = 32 (all d), N = 64 (all d <= 21) and N = 128 with d <= 26, and for no d at N = 256. Beyond
that pure norm size gives nothing; the order-128 transfer in tree already needs lattice enumeration.

The gap between (ii) and (i) is the factor sqrt(m) between Minkowski and AM-GM noted in
grand-challenge-theory.md (Step B); it is irrelevant here because the supply (2) is below both.

**Proposition 7 (restoring the Galois input would not suffice).** Suppose, counterfactually, that every
pencil condition held at all n/2 primes above p (T = (Z/n)^*), so that each E_i lies in pZ[zeta].
* PROVED: an element of pZ[zeta] whose coefficients are smaller than p in absolute value is 0, so
  E_i = 0 would follow whenever 6 binom(d, i) < p, i.e. for i <= 5 and i >= d - 5 at d = 2^28 - 2
  (log2(6 binom(d,5)) ~ 135.7 < 158 < log2 binom(d,6) ~ 158.5); for the other ~2^28 levels the
  coefficient (equivalently, norm) bound is too weak. So at most five top and five bottom coefficient
  relations of the pencil would lift.
* COMPUTED/HEURISTIC (random configurations): the characteristic-0 parity lemma needs the
  multiplicative input "a product of the units 1 - zeta^r that is a root of unity has zero exponents".
  For u = R(zeta^x)/R(zeta^y), R = Z_A/Z_B, the congruence u = 1 mod p forces u = 1 by norm size only if
  sum_sigma log2(1 + |sigma u|) < (n/2) log2 p (the 2-power denominators only make this harder).
  `unit_heights.py`: the mean of log2(1 + |sigma u|)/158 over all embeddings, for random configurations
  with d = n/4, is 0.022, 0.032, 0.048, 0.074, 0.099, 0.140, 0.203, 0.286, 0.411, 0.575 at
  n = 2^6, ..., 2^15,
  i.e. about 0.0032 sqrt(n): it exceeds 1 from n ~ 2^{16.6}, and is about 100 at n = 2^30.
So even with input (G) restored, input (U) cannot be transported by norm size at production size;
compare the mu_128 ellipsoid method, a lattice-enumeration argument that succeeds at order 128 for a
single prime and provably fails (Minkowski) from order 256.

## 5. Task (d): extra members and four full fibres

* Four full fibres (r = 4; PROVED). (I2) gives Lagrange relations for j < 3 e_inf; unramified:
  j = 1 (a two-dimensional space of weights, spanned by the three-fibre relations) and j = 2 (one
  weight vector). In Case I the weights are w_i = prod_{l != i}(tau_i - tau_l)^{-1}, tau_i = prod A_i in
  mu_n; clearing the Vandermonde, each relation is one small element in P_g, and by Lemma 5 in
  P_{g^{-1}}. The j = 2 element involves sum_a zeta^{2a} with constants in Z[zeta_n] and has the same
  norm-size efficiency. Four full fibres raise the forced memberships from 2 to 4, spread over two
  elements.
* Partial fibres (PROVED). If a member F_{c_4} = Z_T R has t roots in mu_n, the Lagrange relations
  involve p_j(R) for the d - t roots outside mu_n; for d - t = 1 they reduce to one quadratic relation
  between the frequencies 1 and 2, at one prime. Partial fibres also give further multiplicative
  (ratio) relations, all at P_g. No cyclotomic linear relation arises.
* COMPUTED (`fourfibre16.py`). At n = 16 the characteristic-0 four-fibre pencils are 20 triples completed
  by partitions of X^4 type (ramified, e_inf = 4; Lagrange vanishing exactly for j < 12 and the mirror
  range). No accidental pencil at any scanned prime has a fourth full fibre. Hole classes of accidental
  pencils are singletons except one (2,1,...) profile at p = 97, d = 3 and (2,2) profiles at
  p = 113, 337, d = 4.

## 6. Computations

* `common.py`, `invariants.py`: exact arithmetic in Z[zeta_n] = Z[x]/(x^{n/2}+1) (norms as products of
  the n/2 conjugates), split-pencil enumeration over F_p, invariants (e_0, e_inf, case, alpha, lam test,
  nu_+, theta, J sets, T).
* `char0_census16.py`: characteristic-0 census on mu_16 through p = 618970019642690137449562817
  (> 2^89 > 2^{(2d+1)8}, so every F_p pencil lifts), each triple verified exactly in Z[zeta_16]:
  1328, 64, 72, 0 unordered triples at d = 2, 3, 4, 5 (88, 4, 8, 0 classes mod rotation; 27, 2, 5, 0 mod
  rotation and Galois). `caseII_alpha.py`: alpha rational only in Case II (alpha = -1: 18 + 3, alpha = 2:
  6 + 1 triples at d = 2, 4).
* `scan16.py`, `analyze16.py`, `summary_tables.py`: all primes p = 1 mod 16 with 33 <= p < 6000, d = 2..5.
  Accidental pencils only at p = 97, 113, 193, 337, 353, 449 (none of degree 5).
* `penc.c` (C; hashes the projective vector of Z_S on a third fibre that runs over dihedral orbit
  representatives; cross-checked against the Python enumerator, `cmp16.py`, at n = 16, p = 97, 113, 337),
  `analyze_c.py`, `analyze_T.py`, `levels.py`, `deeper_cert.py`, `theta_norms.py`, `tformula.py`,
  `texception.py`, `texception2.py`, `texception3.py`: n = 32, d = 5 at p = 193 (1003 classes, the same
  count as the independent census `census_32_5.jsonl` of a parallel note), 673, 769, 929, 1153, 1249,
  1697, 2081, 2593, 4801 (`run32_d5.sh`); n = 32, d = 6 at p = 97 (3565 classes) and p = 193 (253
  classes) (`run32_d6.sh`).
  Raw enumerator output and per-class invariants are in `out32/`.
* `check64.py`: independent re-verification and invariants of the two n = 64, d = 11 pencils at p = 257
  listed in a parallel note's file `mitm_64_11_257_s101.txt` (read as data).
* `verify_lemmas.py` (Lemmas 1-3), `verify_I1.py` ((I1)), `real_unit_check.py` (Remark 2'),
  `zpatterns.py` (partial lifts), `fourfibre16.py` (Section 5),
  `unit_heights.py` (Proposition 7; floating point, n = 2^6..2^15), `caseII_alpha.py`.

| n, d, p | classes | ramified | Case I / II | forced J (Case I: nu_+; II: theta) | v_p N | T |
|---|---|---|---|---|---|---|
| 16, 2/3/4, 97 | 13/3/2 | 0 | 18/0 | {+-1} | 2 | {+-1} |
| 16, 2/3/4, 113 | 8/6/2 | 0 | 11/5 | {+-1} (one theta = 0: eps_2 in {+-1}) | 2 | {+-1} |
| 16, 2/3, 193 | 1/2 | 0 | 2/1 | {+-1} | 2 | {+-1} |
| 16, 3/4, 337 | 2/4 | 0 | 0/6 | {+-1} (four theta = 0: eps_2 in {+-1}) | 2 | {+-1} |
| 16, 3, 353 and 449 | 1 each | 0 | 0/2 | {+-1} | 2 | {+-1} |
| 32, 5, 193 | 1003 | 8 | 865/138 | {+-1}, extra at random rate | 2 (807 of 865) | {+-1} |
| 32, 5, 673 / 769 / 929 | 3 / 6 / 4 | 0 | 9/4 | {+-1} | 2 | {+-1} |
| 32, 5, 1153 / 1249 | 5 / 2 | 0 | 3/4 | {+-1} | 2 | {+-1} |
| 32, 5, 1697 | 1 | 0 | I | {+-1} | N = 8 p^2 | {+-1} |
| 32, 5, 2081 | 1 | 0 | I | {+-1} | N = 2^4 31^2 p^2 | {+-1} |
| 32, 5, 2593 / 4801 | 1 / 1 | 0 | II / II | theta: {+-1} | 2 | {+-1} |
| 32, 6, 97 | 3562 (+3 char-0) | 58 | 3095 / 467 | {+-1} except below | -- | {+-1} except 3 pull-backs ({+-1,+-15}) and the pair E, 3E ({+-1,+-3}, {+-1,+-11}) |
| 32, 6, 193 | 250 (+3 char-0) | 2 | 168 / 82 | {+-1} | -- | {+-1} except 2 pull-backs ({+-1,+-15}) |
| 64, 11, 257 | 2 | 0 | I / I | {+-1} | 2 | {+-1} |

First-moment heuristic (HEURISTIC): expected accidents ~ multinomial(n; d, d, d, n - 3d) p^{-(d-1)}, so
accidents stop near p_crit = exp(H(theta)/theta), theta = d/n: 1044, 256, 57 at (16; 3, 4, 5) (observed
last accidents 449, 337, none >= 97) and 2252 at (32, 5) (observed 4801). At d/n ~ 1/4, p_crit ~ 256
independently of n, so no accident is expected at n = 2^30 for any admissible p. Case II replaces one
F_p condition by two conditions mod n, so the heuristic ratio of Case-II to Case-I accidents is about
p/n^2: predicted 0.19, 0.095, 0.19, 0.44 against observed 138/865 = 0.16 at (32, 5, 193),
467/3095 = 0.15 at (32, 6, 97), 82/168 = 0.49 at (32, 6, 193) and 5/11 = 0.45 at (16, all d, 113)
(right order of magnitude, constant not captured); for p > n^2 Case II dominates (all accidents at
n = 16, p >= 337 are Case II).

## 7. Status table

| Statement | Status |
|---|---|
| Lemma 1: Case I/II dichotomy; lam = cross ratio of the fibre products with infinity (Case I) | PROVED |
| In characteristic 0, Case-I pencils never have rational lam; Case II can (alpha in {-1, 2} seen) | PROVED; COMPUTED |
| Prop. 2: pencil iff E_i in P_g (i < d); then E_i in P_{g^{-1}}; nu_+, theta two-prime elements | PROVED |
| Lemma 3: forced linear power-sum relations of the generic unramified pencil only at j = 0, +-1 | PROVED |
| Same for split pencils | CONJECTURED (all data agree) |
| Prop. 4: forced prime counts; (I2)-doubling only at j = 1 mod n/2^a; bilinear elimination no gain | PROVED |
| Lemma 5: power maps are Moebius only for k = +-1; Galois transport only P_g <-> P_{g^{-1}} | PROVED |
| Prop. 5': T(C) = intersection of J(E_i) over the levels; #T <= min over nonzero E_i of log abs N(E_i) / log p | PROVED; checked on 3098 classes |
| T = {+-1} and random extra memberships for accidental pencils (except pull-backs, one Galois pair) | COMPUTED (4,886 classes) |
| Thm 6: norm-size barrier; >= 3.4e6 (pigeonhole) / 5.0e7 (AM-GM) primes needed vs 2 supplied | PROVED |
| Prop. 7: full Galois closure lifts only Newton relations of degree <= 5 at production | PROVED |
| Prop. 7: unit comparisons not liftable by norm size even modulo all primes for n >~ 2^17 | COMPUTED/HEURISTIC |
| In-tree bound e_0 + e_inf <= 100,527,252 is the best contradiction from the forced memberships (nu_+ vanishes earlier in the mu_4-coset subcase but gives no descent) | PROVED (Prop. 4) |
| Remark 2': forced arithmetic sits at one prime of Q(zeta_n)^+; crude transfer bound improves to p > 2^{(2d+1)N/4} | PROVED |
| Cor. 6': pure two-prime norm size at p ~ 2^158 lifts all pencils only for N <= 16 (N = 32: d <= 9) | PROVED |
| About 11% of accidental Case-I pencils at (32, 6, 97) are partial lifts (some levels vanish in char 0); why E_3 vanishes so often | COMPUTED; OPEN |
| Case-II accidents dominate for p > n^2 | HEURISTIC (data agree) |
| Four full fibres / partial fibres add no single-element primes beyond +-2 | PROVED (linear shadow) |
| A transfer theorem for unramified pencils provable by norm size | REFUTED as a method (Thm 6, Prop. 7) |
| The transfer theorem itself (no pencil at the production degrees) | open; HEURISTIC first moment says no accidents |
