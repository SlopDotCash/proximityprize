# The transfer wall by point counting on the fibre correspondence

Assigned approach: Stepanov / Corvaja–Zannier (CZ) point counting on the curve
phi(x) = phi(y) (off the diagonal) for a hypothetical split pencil with three full fibres on
G = mu_n in F_p. Targets: n = 2^30, p ~ 2^158, d = 2^28 - 2 (rate 1/4) and d = 2^28 - 1 (rate 1/2).

Status labels: **PROVED** (complete argument here, or an in-tree theorem cited as such),
**COMPUTED** (exact finite computation, script listed; numerics are marked as such),
**CONDITIONAL** (on the stated input), **CONJECTURED**, **REFUTED**.

Notation. For a curve component W of bidegree (a, a), the *profile* is the pair of ratios
(x, y) := (chi(W)/(n a), P(W)/(n a)). Here chi(W) = 2g - 2 + |S| and P(W) is the number of places
over mu_n × mu_n. When x and y denote coordinate functions on a curve, the context makes that
clear: equations, x^n, y^n. Every profile is unchanged under Kummer pullback by the map
(x, y) -> (x^m, y^m) on coordinates.

## 0. Verdict

**Sharp obstruction (PROVED, with explicit extremal examples).** Point counting on the fibre
correspondence cannot exclude three full fibres at d ~ n/4. The reason is concrete:

* In characteristic 0, and in both production fields F_P1 and F_P2, there are split pencils of
  degree **exactly n/4 = 2^28** with three full fibres in mu_{2^30}, and their correspondences
  have non-toric components W of bidegree (a, a) with

  | example | a | P(W) = #(W ∩ G^2) | chi(W) | x = chi/(n a) | y = P/(n a) |
  |---|---|---|---|---|---|
  | E1: pullback of a non-toric involution of mu_8 | n/8 | (3/4) n a | (1/4) n a | 1/4 | 3/4 |
  | E2: pullback of a primitive quartic on mu_16 (S_4 monodromy, 6 simple branch points, irreducible genus-4 correspondence) | 3n/16 | (3/4) n a | (3/8) n a | 3/8 | 3/4 |

  The base pencils themselves, E1 on mu_8 (degree 2) and E2 on mu_16 (degree 4), have degree
  N/4 and no toric deck. The toric power map x^{2^28} is also a degree-2^28 split pencil, but it
  is the degenerate case of the method (§3.1). E1 and E2 are the non-toric ones.

* The hypothetical production pencil needs y = 3d/n = 3/4 - 6/n (rate 1/4) or 3/4 - 3/n
  (rate 1/2). If its branching is generic (simple), its correspondence C is irreducible with
  x = chi(C)/(n(d-1)) = 2(d-1)/n, about 1/2.

* Every Stepanov/CZ/Wronskian inequality is a per-component bound in the bidegree a, the number
  P of places over G^2 and the Euler characteristic chi = 2g - 2 + |S|. It is homogeneous
  under Kummer pullback (x, y) -> (x^m, y^m), which preserves both ratios x and y. Any such bound
  of the form y <= f(x, a/n), with f nondecreasing, that is true for E1 and E2 is also satisfied by
  the hypothetical pencil whenever chi(C) >= n(d-1)/4. For a linear bound
  P <= alpha n a + beta chi, a contradiction is possible only if **chi(C) < n(d-1)/4**, about half
  the generic value. The best proved bound (in-tree, alpha = 2/3, beta = 1) excludes only
  chi(C) < (3d - 2n/3)(d-1), about n(d-1)/12, and §2.1 shows that within the method this is optimal
  at y = 3/4.

* The method is blind to the 2-adic arithmetic of d. The base pencil E2 on mu_16 (degree
  N/4 = 4) has every qualitative feature of the target: irreducible correspondence, no toric
  deck, simple branching, full symmetric monodromy, and the same ratio 3/4. Its Kummer pullback
  to mu_{2^30} keeps this component profile. Only the arithmetic of d separates the realised
  degree n/4 from the target n/4 - 2, and this shows up in the point-count ratio as a difference
  of 6/n.

* Four full fibres (§3.5) are also obstructed for universal bounds. A saturated genus-1
  (2,2)-curve on mu_8^2 (E5, profile (1/2, 1)) refutes the natural "saturation rigidity" guess
  that would have excluded them.

What point counting does give (§4): a genus and branching window for any hypothetical pencil,
component-degree bounds (the in-tree bound of at most 6 nontrivial suborbits is already the
optimum of the method), and explicit bounds on the number of full fibres, for example k <= 7 at
d = n/8 for maps without toric deck, where x^{n/8} has 8.

## 1. The correspondence and its invariants

Let phi = P/Q have degree d over K = algebraic closure of F_p (p > 2nd; the arguments also work in
characteristic 0). Let C be the normalisation of the off-diagonal part of phi(x) = phi(y), with
components W of bidegree (a_W, a_W) and Sum_W a_W = d - 1. Put u = x^n, v = y^n, and let S be
the set of places where x or y is 0 or infinity. Write chi(W) = 2g(W) - 2 + |S ∩ W|, and let P(W)
be the number of places of W over G × G, where u = v = 1.

**1.1 Toric components (PROVED).** A component W is a torus coset if and only if it is the graph
of a deck transformation y = c x or y = c / x. Bidegree (1,1) and phi(y) = phi(x) force this. If
c is in G, every x in G gives a point, so P(W) = n, and chi(W) = 0 (genus 0, |S| = 2). On W,
either u = v or uv = 1, so {u - 1, v - 1, uv - 1} is linearly dependent and the Wronskian
vanishes identically. These are exactly the components that the multiplicative independence
hypothesis of CZ excludes. For odd d there are none. The in-tree note
production-fiber-correspondence.md also excludes scaling decks in H for even d without an
antipodal symmetry.

**1.2 Points from full fibres (PROVED).** If phi has k full fibres in G, then
P(W) >= k d a_W for every component W. A point x of a full fibre is unramified, and so are its
d - 1 partners. Hence C is smooth over (x, y) for every partner y, and exactly a_W distinct places
of W lie over x, all in G^2. The full-partner property is therefore already counted exactly by
P(W). It gives no extra multiplicity, since ord(u - 1) = ord(v - 1) = 1 at these places.

**1.3 Exact Euler characteristic (PROVED).** For a branch value b of phi, let the local monodromy
have cycle lengths l_1, ..., l_s. Put r_b = d - s and

  delta_b = Sum_{c, c'} ( l_{c'} - gcd(l_c, l_{c'}) )   (sum over ordered pairs of cycles).

Riemann–Hurwitz for C -> P^1, a map of degree d(d-1), gives

  Sum_W (2 g_W - 2) = -2(d - 1) + Sum_b delta_b,

with 0 <= delta_b <= (s_b - 1) r_b <= (d - 2) r_b. Here delta_b = 0 if and only if all cycles of
the branch cycle at b have the same length. Proof: the number of orbits of <sigma_b> on ordered
distinct pairs is Sum_{c != c'} gcd(l_c, l_{c'}) + Sum_c (l_c - 1). Its defect from d(d-1)
equals (d-1) r_b + delta_b. Then use Sum_b r_b = 2d - 2. Simple branching maximises the genus:
Sum_W (2g_W - 2) <= 2(d-1)(d-3). Together with |S| <= 4(d-1) this gives
**chi(C) <= 2(d-1)^2**. Checks: the script `tpc_profile.py` reproduces the formula on every small
pencil in §3, for example 6 simple branch points at d = 4 give Sum(2g - 2) = 6.

**1.4 The best available inequality (PROVED in-tree:
quarter-split-wronskian-suborbits.md, Frontier/QuarterSplitWronskianSuborbits.lean).** For a
non-toric component W with p > 2 n a_W:

  P(W) <= (2/3) n a_W + chi(W).                                                   (W)

Combining (W) with 1.2 and 1.3 for three full fibres without toric decks:

  chi(C) >= (3d - 2n/3)(d - 1),  equivalently  Sum_b delta_b >= (d-1)(3d - 2n/3 + 2) - |S|.

## 2. Task (a): the Stepanov / CZ argument specialised to this correspondence

**2.1 General monomial Wronskian, and optimality of (W) (PROVED).** The in-tree proof works for any
finite set Lambda of exponent vectors in Z^2 with 0 in Lambda, |Lambda| = M + 1, and monomials
u^lambda linearly independent. As in the in-tree proof, independence holds when the v-width of
Lambda is below H_u, the degree of u on the image curve W' = (x^n, y^n)(W). The largest
valuation must also be below p. The functions u^lambda - 1 with lambda != 0 have a Wronskian section
Omega of (Omega^1)^{binom(M,2)}. Its order is at least M at each point of W ∩ G^2. At a place Q
in S, with e(Q) = (ord_Q u, ord_Q v), its order is at least
Sum_lambda <lambda, e(Q)> - max_lambda <lambda, e(Q)> - binom(M,2), by the valuation-subspace
comparison lemma. Summing, and using Sum_Q e(Q) = 0:

  P(W) <= (1/M) Sum_{Q in S} max_{lambda in Lambda} <lambda, e(Q)> + (M - 1) chi(W) / 2.

For a correspondence whose S-places are unmixed (x and y never both in {0, infinity}), the first
term is n a (w_1 + w_2)/M, where w_i is the width of Lambda in coordinate i, and
M <= (w_1 + 1)(w_2 + 1) - 1. For the unit square, max(0, e_u, e_v, e_u + e_v) =
max(0, e_u) + max(0, e_v), so the first term is (2/3) n a even when places are mixed. At the
target ratio y = 3/4, each Lambda forces x >= 2(y - (w_1 + w_2)/M)/(M - 1). The unit square gives
the maximum, 1/12. The (2,2) box gives 1/14, and larger boxes give less. Exhaustive check:
`tpc_lambda_opt.py`. Larger boxes only beat the unit square in bounding P when x < 1/15, which is
the regime of CZ's cube-root theorem, not ours. **Within this family of methods, the in-tree
bound x_C >= 1/12 is optimal.** CZ's Proposition 2 with its parameters (8,2), as used in-tree,
gives (7/13, 25/2). That is worse in our regime: 1.58 at x = 1/12.

**2.2 The structures listed in the brief.** Each is checked against the bound above.

* *All d - 1 partners in G.* Already exactly P(W) = 3 d a_W (1.2); there is no extra
  multiplicity. The Stepanov double-vanishing identity
  f = x phi'(x)(x^n - 1) - y phi'(y)(y^n - 1) vanishes to order >= 2 at every point of
  C ∩ G^2. Proof: phi'(x) dx = phi'(y) dy on C, and du = n dx / x, dv = n dy / y where
  u = v = 1. This is PROVED, but its coefficients cost degree about 2d per unit. Used alone it
  gives P <= (n + 2d)(d - 1), worse than trivial. Used inside Wronskians it is already absorbed
  by the term (M - 1) chi / 2.
* *Norm of y^n - 1 to the x-line.* N_W(x) = Prod_j (y_j(x)^n - 1) has degree <= n a_W and
  vanishes to order a_W at each of the 3d points of A ∪ B ∪ Gamma, which gives only 3d <= n.
  The CZ gain needs two multiplicatively independent S-units, and on P^1_x the only S-units
  supported on {0, infinity} are monomials. A Wronskian on P^1 of functions vanishing to order
  a at K points gives K <= n - (M - 1)/(2a). Trivial (PROVED).
* *phi as a further function.* Theta = Prod_i (phi - c_i) has zero divisor exactly the
  3 d a_W full-fibre places, so it carries no new information. Adding it to the Wronskian space
  enlarges S by the places over phi = infinity and adds 3 d a_W / M to the height term, so the
  bound gets worse (PROVED by the same accounting).
* *Higher fibre powers.* Let C_k be the curve of ordered k-tuples of distinct points in a
  fibre. It has a_k = (d-1)...(d-k+1), P_k = 3 d a_k and heights n a_k per coordinate. Under
  simple branching each transposition moves about 2k d_(k)/d tuples, so
  chi(C_k) ~ 2(k-1) d a_k and x_k ~ 2(k-1) d / n. The best multilinear Wronskian gives
  y <= k/(2^k - 1) + (2^{k-1} - 1) x_k, which is about 3.4 at k = 3 and d = n/4. The point ratio
  stays at 3d/n while chi grows linearly in k (PROVED as asymptotic accounting).
* *Galois closure.* Its degree is |Mon| (d! or d!/2), the S-units are the x_i^n of degree
  n |Mon| / d, and chi ~ d |Mon| under simple branching, so x is about d^2/n. Useless.

**Conclusion of (a) (PROVED).** The specialised CZ argument is exactly the in-tree inequality
(W). Nothing in the list improves it where the targets live (y about 3/4, x >= 1/12). §3 shows
that no auxiliary-polynomial argument can improve it enough.

## 3. Task (b): the true limit; extremal examples

**3.1 Power and dihedral maps saturate the trivial count (PROVED).** For x^d with d | n, C is the
union of the d - 1 lines y = zeta x. For x^m + x^{-m} (d = 2m) it consists of the lines
y = zeta x and y = zeta / x. Every component is toric with P = n a, so P(C) = n(d - 1), the
trivial bound, with chi = 0. Conversely, chi(W) = 0 forces g = 0 and |S| = 2, which makes W a
torus coset. So every non-toric component has chi >= 1, and the toric ones are exactly the
degenerate case of the method.

**3.2 Non-toric extremal examples (COMPUTED; exact identities).**

* **E1.** Over Q(zeta_8), the quadratics with root pairs {1, z}, {z^2, z^6}, {z^3, z^4}
  (z = zeta_8) are linearly dependent. The involution sigma swapping each pair is not
  x -> c x or x -> c / x (`tpc_deg2.py`: 16 non-toric versus 24 toric triples on mu_8, the same in
  characteristic 0 and at every tested p = 1 mod 8). Lemma (PROVED, characteristic 0): a non-toric
  Möbius map sending >= 3 points of mu_N into mu_N preserves the unit circle. Circle-preserving
  maps commute with z -> 1/conj(z). So if any of sigma(0), sigma(inf), sigma^{-1}(0),
  sigma^{-1}(inf) lay in {0, inf}, sigma would be a rotation or a reflection. Hence |S| = 4. Hence the graph W_1 has g = 0, chi = 2 and
  P = 6, while n a = 8. The Kummer pullback W_m = {y^m = sigma(x^m)} on mu_{8m} is irreducible,
  since sigma(x^m) has simple zeros. It has g = (m-1)^2, |S| = 4m and chi = 2m^2, and P = 6 m^2,
  checked exactly for m = 1, 2, 4, 8, 16 (`tpc_verify.py`). It is the non-toric component of the
  correspondence of phi_sigma(x^m), a split pencil of degree 2m = n/4. Ratios: (x, y) = (1/4, 3/4).
  Note P = (1/2) n a + chi holds with equality. Among non-toric Möbius graphs (bidegree (1,1)),
  the maximum point count is 6 on both mu_8 and mu_16 (`tpc_mobius.py`, `tpc_mobius_S.py`).
* **E2.** On mu_16 in characteristic 0 there are exactly two classes, up to rotation and
  inversion, of degree-4 split pencils without a toric deck. Fibre exponents are
  {0,1,2,9}, {3,11,12,14}, {4,6,7,15} and {0,1,6,9}, {4,7,10,15}, {5,8,13,14}. Linear dependence
  is exact over Q(zeta_16). Each pencil has six simple branch points. This is exact mod
  p ≈ 10^9 (`tpc_E2_exact.py`): the Wronskian is squarefree of degree 6 and the critical-value
  resultant is squarefree of degree 6. It holds in characteristic 0 too, because reduction can
  only merge critical values. Hence the monodromy is S_4 and C is irreducible of genus 4. Also
  e_inf = 1, phi(0) != phi(inf), and both are non-critical, so |S| = 12, chi = 18 and
  P = 36 = 3·4·3. Ratios: (x, y) = (3/8, 3/4). Kummer pullbacks keep these
  ratios. The class of x and y in K(C)^*/K(C)^{*2} has rank 2 because both have simple zeros, so
  the pullback component stays irreducible.
* **Production fields (COMPUTED).** E1 and E2 are linearly dependent in F_P1 and F_P2 for every
  primitive 8th or 16th root (`tpc_production.py`). Hence at n = 2^30 both fields contain split
  pencils phi_sigma(x^{2^27}) and phi_E2(x^{2^26}) of degree 2^28. The second has the
  non-toric irreducible component of bidegree (3·2^26, 3·2^26), with P = 36·2^52 and
  chi = 18·2^52.
* **E5 (saturated, not a pencil component).** Over Q(zeta_8), with z = zeta_8, take
  F(x, Y) = (1 + z x^2) Y^2 - (z + z^3) x Y + (z^3 - x^2). For every x in mu_8, both roots Y lie in
  mu_8 (exact check in Z[zeta_8], `tpc_E5_exact.py`). The discriminant quartic is squarefree, so
  the curve is irreducible of genus 1, with |S| = 8 and chi = 8 = n a / 2, and P = 16 = n a.
  Ratios: (x, y) = (1/2, 1), preserved by Kummer pullback to mu_{8m}. It is the fibre product of
  the two dihedral maps x + z^7/x and y + z^3/y over a Möbius identification of their 4-point
  images. It is non-toric, but it is not the correspondence of one map. Census on mu_8:
  `tpc_saturated22.py` finds 131 saturated (2,2)-curves at each of two primes p ~ 10^9. Of
  these, 8 are irreducible with (g, |S|) = (1, 8), and the rest have line or toric factors. On
  mu_4 there are irreducible ones with chi = 4 = n a / 2.
* Further data (COMPUTED): the cubic pencils on mu_16 give (1/4, 9/16) and (1/4, 5/8). On mu_32,
  the 33 cubic classes all give x = 1/8 and y <= 5/16. A Möbius graph through 3 points of mu_4
  gives (1/2, 3/4), and one through mu_2 gives (1, 1).

**Structure of the extremals (observation).** The non-toric examples that reach the conjectured
line of §3.4 are Möbius twists of the toric extremals:
* E1 is W = {y^m = sigma(x^m)}, a power map twisted by a Möbius sigma that matches 6 of the 8
  values in mu_8;
* E5 is {tau_2(y) = mu(tau_1(x))}, two dihedral maps twisted by a Möbius mu that matches all 4
  values.

In general, a twist {R_2(y) = mu(R_1(x))} of toric maps of degree r with full-fibre value sets
T_1, T_2 has P = j r^2, where j = |mu(T_1) ∩ T_2|. Matching many values forces small groups, and
for a non-toric Möbius map j <= 6 on mu_8 and mu_16. That is why the extremal ratios occur on
mu_4, mu_8 and are then spread by pullback. E2 is primitive, not a twist, and lies strictly
below the line.

**3.3 Theorem (limit of point counting) (PROVED).** Suppose a per-component inequality
P(W) <= n a f(chi(W)/(n a), a/n), with f nondecreasing in both arguments, holds for all
non-toric components of correspondences of split pencils in characteristic 0, or over F_p for
all large p = 1 mod n. Then

* f(x, s) >= 3/4 whenever (x, s) >= (1/4, 1/8) or (x, s) >= (3/8, 3/16) componentwise;
* consequently it cannot exclude a three-full-fibre pencil of degree d <= n/4 all of whose
  components have chi(W) >= n a_W / 4 and a_W >= n/8. Summing f >= 3/4 gives at least
  (3/4) n (d - 1) >= 3d(d - 1) points. In particular it cannot exclude an irreducible C with
  chi(C) >= n(d-1)/4, nor, using E2, one with chi(C) >= 3n(d-1)/8 (the generic value is about
  n(d-1)/2);
* for a linear inequality P <= alpha n a + beta chi with beta >= 0, the examples force
  4 alpha + beta >= 3 (E1) and 8 alpha + 3 beta >= 6 (E2). A contradiction at a target degree
  then requires chi(C) < (3d - alpha n)(d-1)/beta <= n(d - 1)/4.

Proof: E1 and E2 satisfy the hypotheses, and the target has y = 3d/n <= 3/4. The linear case
follows from (3d - alpha n) <= (3/4 - alpha) n and beta >= 3 - 4 alpha. If 3 - 4 alpha <= 0,
no contradiction is possible at all. ∎

Scope. The theorem covers every argument whose output is a per-component inequality in the
ratios (x, y, a/n), as the Stepanov, Wronskian and CZ inequalities are. Such bounds are uniform
in n, so they must already hold for the base pencils on mu_8 and mu_16. Those pencils have no
toric deck, so restricting to deck-free pencils, such as odd d, does not escape the obstruction.
Not covered are arguments that use:
* lower-order terms at relative precision O(1/n);
* global information linking the components;
* the arithmetic of p or of d.

**3.4 What survives, and why it is not enough.**
* In the window (3d - 2n/3)(d-1) <= chi(C) < n(d-1)/4, an improved linear bound could still
  work. The natural candidate is

  **CONJECTURED (sharp CZ line):** P(W) <= (1/2) n a + chi(W) for every non-toric irreducible W,
  in characteristic 0 or for p large.

  It holds with equality on E1 (1/4, 3/4), on E5 (1/2, 1) and on the chi = 4 saturated curves on
  mu_4. It holds strictly on E2, the cubics and all Möbius graphs. A sampled search of 200,000
  (2,2)-curves on mu_16 (`tpc_line_test.py`) found no violation. That evidence is weak: random
  curves have few points. It is not proved, and the best proved coefficient is 2/3. Even if true,
  it only raises the forced lower bound to chi(C) >= n(d-1)/4. It never yields a contradiction
  for three fibres.
* chi(C) is an upper-bounded quantity (chi(C) <= 2(d-1)^2, about n(d-1)/2), and a generic
  hypothetical pencil sits at the top of the range. Nothing known about the hypothetical pencil
  constrains its branching to be special. Three full fibres are unramified, e_0 + e_inf <= 1.0e8
  is mild, and the in-tree results push chi up, not down. So no contradiction can come from
  counting.
* Degree blindness. Kummer pullback preserves (x, y), and the bounds are continuous in d/n.
  E2 realises ratio 3/4 at d = n/4 with irreducible C. Separating n/4 from n/4 - 2 needs precision
  6/n in y, whereas Stepanov/CZ main terms carry constants such as 2/3 or 1/2 and lower-order
  terms of size O(1/n) times a that are not controlled.
* The ideal goal (every d > n/C' with odd part > 3) is out of reach for a second reason. For
  d <= 2n/9 the needed ratio is y <= 2/3, which even x = 0 permits under (W).
* Universal point counting cannot even reprove the characteristic-0 inequality d <= n/4 for
  three full fibres (PROVED given E5). For n/4 + 1 <= d <= n/3, a generically branched pencil
  has x = 2(d-1)/n >= 1/2 and a/n >= 1/4. Its profile is therefore dominated by
  E5 = (1/2, 1) at a/n = 1/4, and any monotone universal bound gives f >= 1 >= 3d/n there.
  Under the conjectured line one gets only d <= n/2 when chi is maximal, which is weaker than the
  trivial n/3. Point counting sits far from the truth on the whole range d in (n/C', n/3].

**3.5 Four full fibres: also obstructed, for universal bounds (PROVED given E1 and E5).** Four
full fibres at d = n/4 - 1 need y = 4d/n = 1 - 4/n. With generic branching, the target has
x = 2(d-1)/n = 1/2 - 4/n. Bound (W) only forces x >= 1/3.
* A first guess, saturation rigidity ("a non-toric component with P = n a has chi >= n a"), would
  have excluded this case. **REFUTED by E5:** chi = n a / 2.
* Every linear bound P <= alpha n a + beta chi valid on E1 and E5 satisfies
  alpha + beta/4 >= 3/4 and alpha + beta/2 >= 1. Such a bound cannot exclude the generic
  four-fibre target. Exclusion would need beta > 1, by the E5 inequality, and then the E1
  inequality gives at least 3/4 + beta(1/4 - 4/n) > 1 - 4/n.
* Under the conjectured sharp line, the generic four-fibre target is exactly extremal:
  P = 4d(d-1) = (d-1)(n-4) = (1/2) n (d-1) + 2(d-1)^2. So even that conjecture would decide
  nothing without lower-order information.
* Small cases (COMPUTED, `tpc_enum.py`): every degree-N/4 pencil with four full fibres on mu_8
  and mu_16 has a toric deck. That is a structural question for maps, not a counting one.
* PROVED reformulation, recorded for completeness: on a saturated component unramified over
  G^2, the function w = (x^n - 1)/(y^n - 1) has divisor n((y)_inf - (x)_inf). Hence the class of
  (y)_inf - (x)_inf lies in Jac(W)[n], and u - w v + w = 1 is a four-term S-unit equation.
  Brownawell–Masser, in characteristic 0 or large p, gives n a <= 3 chi, the same strength as
  CZ. E5 shows that no lower bound stronger than chi >= n a / 2 can hold for saturated
  non-toric components.

## 4. Task (c): weaker provable statements with explicit constants

**4.1 Number of full fibres (PROVED from (W), p > 2n(d-1)).** If phi of degree d >= 2 has no
toric deck, its number k of full fibres in mu_n satisfies

  k <= 2 + (2n - 6)/(3d).

Proof: sum (W) over the components, then use 1.2 and chi(C) <= 2(d-1)^2. This beats the trivial
k <= n/d once d < n/6 + 1. Exclusion ranges: for K >= 6 and (2n - 6)/(3(K - 2)) < d <= n/K,
there are at most K - 1 full fibres. For n = 2^30 and K = 6 this is the single degree
d = floor(n/6), where k <= 5. Examples: d in ((2n-6)/15, n/7] gives k <= 6, and
d in ((n-3)/9, n/8] gives k <= 7, while x^{n/8} has 8. The bound is sharp at (n, d) = (8, 2):
it gives k <= 3, and E1 has three full fibres, against four for the toric x^2. For three fibres
it gives no exclusion: 3 <= 2 + (2n - 6)/(3d) holds for all d <= n/4.
CONDITIONAL on the in-tree transcription of CZ Theorem 2 (p > 12 n^2 d^2): summing
(54 n^2 a_W^2 chi_W)^{1/3} with Hölder gives k <= (108)^{1/3} (n/d)^{2/3} ≈ 4.763 (n/d)^{2/3}.
This beats the trivial bound once d < n/108, and the bound above once d < n/365.

**4.2 Genus and branching window for a three-full-fibre pencil (PROVED, from 1.3 and 1.4).** With
no toric deck:

  (d-1)(3d - 2n/3 - 2) <= Sum_b delta_b <= Sum_b (s_b - 1) r_b <= (d-2)(2d-2).

At d = 2^28 - 2 this reads 2.4·10^16 <= Sum_b delta_b <= 1.44·10^17. Consequences:
* the r-weighted mean number of cycles of a branch cycle,
  Sum_b s_b r_b / Sum_b r_b, is at least (3d - 2n/3)/2 ≈ 44,739,239.7 at d = 2^28 - 2.
  This follows from Sum_b r_b = 2d - 2. So most ramification sits in branch cycles with many
  cycles: phi cannot be "polynomial-like" or Belyi-like with a few long cycles carrying the
  ramification;
* for sigma << d, branch cycles with at most sigma cycles carry total ramification at most
  (d-1)(2n/3 - d - 2)/(d - 1 - sigma), about (5/3) d of the available 2d - 2;
* the realised examples sit inside the window: E2 has x = 3/8, and E1's component has x = 1/4.

**4.3 Comparison with the in-tree component bounds.** production-fiber-correspondence.md (CZ
Prop. 2) gives component degree >= 9,085,508, so at most 29 components. The newer in-tree
quarter-split-wronskian-suborbits.md gives a >= 44,739,240, so at most 6 nontrivial suborbits.
By 2.1 the latter is the optimum of the Wronskian method at y = 3/4. By 3.3, no bound on
component degrees obtained this way can turn into a contradiction. The rate-1/2 analogue
a >= ceil((9d - 2n)/6) = 44,739,242 (half-successor-pencil-monodromy.md) is optimal for the same
reason. Note that a >= n/24 is what CZ needs for y = 3/4. E1 has a = n/8, and whether components
of degree about n/24 can carry ratio 3/4 is open.

## 4bis. Implications for the campaign

* Point counting on phi(x) = phi(y) is closed as a route to the transfer theorem. The reason is
  recorded in §3.3 together with explicit characteristic-0 and production-field extremals.
  Against the no-go filter (survey §8) it belongs with "counts and magnitudes": its information
  is (n, a, P, chi) per component, and that information is realised at d = n/4.
* A successful transfer argument must use an input that separates d = n/4 from n/4 - 2 or
  n/4 - 1. Examples are parity of fibre sizes under the 2-power maps, as in the in-tree
  e_0 + e_inf norm descent, which ends with "an odd-sized subset cannot be negation-stable", or
  arithmetic of p.
* The constraints proved here are the ones worth feeding into other routes:
  - chi(C) >= (3d - 2n/3)(d-1);
  - the branching statements of 4.2;
  - component degree >= (3d - 2n/3)/2.
  Each is optimal for the method.

## 5. The two identities of the brief (verified)

* (I1) PROVED (differentiate X^n - 1 = kappa F_1 F_2 F_3 S at a root of F_i, using
  F_i' = -W/Q and F_l = (c_i - c_l) Q there). X W Q S has degree n - 1, equals
  -n/(kappa Prod_{l != i}(c_i - c_l)) on fibre i, and vanishes on the rest of G. COMPUTED on the
  four mu_16 pencils and on the in-tree degree-7 pencil on mu_32 at p = 97 (`tpc_verify.py`).
  Equivalently, E·F_1F_2F_3 = X W Q (X^n - 1). This gives n - 3d + 1 vanishing coefficients, a
  spectral restatement of the pencil and not a counting input.
* (I2) PROVED (Newton plus divided differences). COMPUTED: Sum_i w_i p_j(A_i) = 0 for
  1 <= j < 2 e_inf, and in all five test pencils the first nonzero power sum occurs exactly at
  j = 2 e_inf (e_inf = 1 or 2).

## 6. Small-case census (COMPUTED; `tpc_enum.py`, `tpc_profile.py`)

| N | d | classes | three full fibres, no toric deck | four full fibres | non-toric profiles (x, y) |
|---|---|---|---|---|---|
| 8 | 2 | 5 | 2 (E1) | 2, both toric | (1/4, 3/4) |
| 16 | 3 | 3 | 3 (cubic) | 0 | (1/4, 9/16), (1/4, 5/8) |
| 16 | 4 | 7 | 2 (E2) | 2, both toric | (3/8, 3/4); pullbacks of E1: (1/4, 3/4) |
| 32 | 3 | 33 | 33 (cubic) | 0 | x = 1/8, y in {9/32, 5/16} |

Saturated (2,2)-curves (all x in mu_N have both partners in mu_N), from
`tpc_saturated22_classify.py`:

| N | total | irreducible (genus, \|S\|, chi) | others |
|---|---|---|---|
| 4 | 231 | 36 × (1, 8, 8); 8 × (1, 4, 4) | line or toric factors |
| 8 | 131 | 8 × (1, 8, 8) = E5 and its conjugates | 101 horizontal-line, 22 toric factors |

All classes hold in characteristic 0 (exact cyclotomic minors). Classes were counted at
p ≈ 10^9, which agrees with characteristic 0. At small p there are more: on mu_16, degree 2 has
7840 non-toric triples at p = 17 against 544 in characteristic 0.

## 7. Scripts (all in `scripts/probes/transfer_point_counting/`; run with `timeout 1200 nice -n 10 python3 ...`)

* `tpc_cyclo.py` — exact arithmetic in Z[zeta_N].
* `tpc_deg2.py N [p...]` — degree-2 split pencils, toric versus non-toric, in characteristic 0
  and mod p.
* `tpc_mobius.py`, `tpc_mobius_S.py` — maximal mu_N points on non-toric Möbius graphs, and |S|.
* `tpc_enum.py N d p out` — split pencils up to rotation and inversion, with decks, point counts
  and the characteristic-0 test.
* `tpc_profile.py N d file` — branch cycle types, sum of (2g - 2), |S|, chi, P, profile, and a
  check of (W).
* `tpc_verify.py` — E1 pullbacks (P = 6m^2) and the identities (I1), (I2).
* `tpc_production.py` — E1 and E2 in F_P1 and F_P2 for all primitive roots.
* `tpc_lambda_opt.py` — optimisation over monomial sets Lambda (§2.1).
* `tpc_saturated22.py N p`, `tpc_saturated22_classify.py N p`, `tpc_saturated22_identify.py` —
  saturated (2,2)-curves, their factor, genus and |S| classification, and identification of E5
  over Q(zeta_8).
* `tpc_E5_exact.py` — exact saturation of E5 in Z[zeta_8].
* `tpc_E2_exact.py` — exact branching data for E2 mod p: squarefree Wronskian, distinct critical
  values, unramified at 0 and inf.
* `tpc_line_test.py N p samples seed` — sampled test of the conjectured line P <= (1/2) n a + chi.
* Logs: `enum_*.jsonl`, `enum_32_3.log`, `prof_32_3.log`.
