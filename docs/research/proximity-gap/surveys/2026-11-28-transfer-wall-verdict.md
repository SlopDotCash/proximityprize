# Transfer wall: referee verdict on three independent reports

Reports refereed (all in `docs/research/proximity-gap/surveys/`):
`transfer-identities.md` (TI), `transfer-norms.md` (TN), `transfer-point-counting.md` (TPC).

Referee scripts and outputs, all new code (standard library only, exact arithmetic):
`scripts/probes/transfer_wall_referee/`
(listed in section 5). No Lean or lake run was made. The reference checkout and the user
repository were not modified.

Labels: **CONFIRMED** (proof checked line by line, plus an independent exact computation where
one is possible), **GAP** (true as intended, but the stated proof or label is incomplete; where
noted), **FALSE** (counterexample or refuted hypothesis given), **COMPUTED** (finite exact
check, no claim beyond it).

## 0. Verdict in brief

* **Outcome: sharp obstruction, confirmed with one correction. The transfer theorem is not
  proved, and no combination of the confirmed results proves it.** All three walls stand:
  1. no characteristic-free argument works (TI);
  2. norm size cannot work, because an unramified pencil forces conditions at only two primes
     (TN);
  3. per-component point counting cannot see the degree (TPC).
* **One claim is false.** TI's "most promising direction left" is sharpening Corvaja–Zannier to
  a constant kappa < 27/32 in a bound #(W ∩ mu_n^2) <= (kappa n^2 r^2 chi)^(1/3). That direction
  is closed. The Kummer pullbacks of the characteristic-zero example E1 (in TPC) force
  **kappa >= 27/16**, exactly. E2 forces kappa >= 9/8. A third cubic class on mu_16, which TI did
  not use (20 points), forces kappa >= 125/128. All three exceed 27/32, so TI's "window
  [0.712, 0.84)" is empty.
* **All eight counterexample certificates of TI are valid.** I rechecked them with independent
  code, both in F_p and over Z[zeta_n].
* **TN's open question is answered.** TN asks why the middle level E_3 so often vanishes in
  characteristic 0 at (32, 6, 97). Referee Lemma R2: on every reflection-symmetric
  configuration of even degree (B = c/A, C = c/C, with the fixed points in C), the middle level
  E_{d/2} vanishes identically. This accounts for 308 of the 311 classes with that pattern.
* **(I2) is sharper than stated.** All three reports only observed that the first nonzero
  Lagrange-weighted power sum occurs at j = 2 e_inf. Referee Lemma R1 proves it: the sum at
  j = 2 e_inf equals e_inf g_0^2.
* **Smaller corrections.**
  - The fibre-product dichotomy and the formula for alpha (TI "new form", TN Lemma 1) are already
    in tree, in `split-pencil-root-products.md` with `SplitPencilRootProducts.lean`.
  - Several items labelled PROVED are computations.
  - The point-counting limit theorem depends on monotonicity in a/n. That hypothesis is
    essential and should be stated as such.
* **Next step: the approaches are exhausted** (section 3). I recommend recording the
  production pencil questions as explicitly named open hypotheses and not investing further in
  a proof.

## 1. Statement-by-statement check

### 1.1 transfer-identities.md (TI)

| # | Claim (short) | Referee status | Notes |
|---|---|---|---|
| TI-1 | REFUTED by certificates: for p > n the three fibres need not be antipodal or in one coset of mu_{n/2}; certificates at (64,11,193/257/449), (64,14,193), (32,7,193/257/353), (32,6,97) | **CONFIRMED** | See the first note below. |
| TI-2 | Logical consequence: no argument valid in all characteristics 0 or > n restores parity under hypotheses a certificate satisfies; C > 1.47 (resp. 1.69) for p > n^C | **CONFIRMED, with a scope correction** | See the second note below. |
| TI-3 | (I1), (I2) with first failure at j = 2 e_inf, the odd cross-Wronskian Omega, the span lemma, resultant and discriminant forms | **CONFIRMED**; first-failure part upgraded | Each proof re-derived. "First failure exactly at 2 e_inf" was only observed; Lemma R1 proves it. Checked on all certificates at both ends and on ramified pencils with e_inf = 2, 4, 8 (`check_I2_ramified.py`). The span lemma needs char != 2. |
| TI-4 | "New form": alpha = (Pi C - Pi B)/(Pi A - Pi B); products pairwise distinct or all equal; psi(S) = Pi(S), psi(0) = 0 | **CONFIRMED, not new** | The dichotomy and alpha are in `split-pencil-root-products.md` (Lean `SplitPencilRootProducts.lean`). psi and the cyclotomic weights follow at once. psi(S) = Pi(S) and psi(0) = 0 hold on all certificates. |
| TI-5 | "PROVED (computation)": accidents unramified up to rate about 1/p; T = {+-1} almost always; a sigma-stable accident breaks the parity lemma | **COMPUTED, not PROVED** | See the third note below. |
| TI-6 | Norm-route obstruction (height exp(Theta(d)); only \|T\| <= 2 primes; p > 6 binom(d, d/2) even with full Galois stability) | **CONFIRMED as a method obstruction** | The formal two-prime content is TN Prop. 2. The bound 6 binom(d, i) is worst case over configurations. |
| TI-7 | First moment, p_crit(theta) = exp(H/theta) | CONJECTURED, numbers reproduced | p_crit(1/6) = 1728 and p_crit(1/4) = 256. At production, ln E = -2.79e10 (P1) and -2.81e10 (P2); the margin factor is 19.75 (`numbers_check.py`). |
| TI-8 | Conditional: a bound (kappa n^2 r^2 chi)^(1/3) excludes production pencils once kappa < 27/32; the cubic pullbacks force kappa >= 0.712; window [0.712, 0.84) | **FALSE (hypothesis refuted)** | See the fourth note below. |

Notes to the table:

* **TI-1.** `check_certificates.py` verifies each certificate:
  - p is prime and g has exact order n;
  - the fibres are disjoint d-sets;
  - the three locators are dependent in F_p, and the stated alpha and beta are correct;
  - they are not dependent over Z[zeta_n] (exact);
  - no fibre is antipodal, the fibres are not in one coset, e_0 = e_inf = 1, and the
    configuration is Case I with T = {+-1}.

  There is one minor misstatement. At (32,6,97) TI says that 3286 of the 3562 accidents have no
  antipodal fibre. The actual count is 3524. 3286 is the number with no antipodal fibre *and*
  no fibre inside one parity class, which is the stricter property TI uses at p = 193 (207,
  reproduced). The conclusion is unaffected (`antipodal_counts.py`).
* **TI-2.** The logic is correct, and the threshold arithmetic checks: 449 > 7·64, 193 > 3·64,
  353 > 11·32, log 449/log 64 = 1.468, log 353/log 32 = 1.693. The scope is narrower than stated.
  The certificates only constrain statements whose hypotheses admit n <= 64. A statement
  restricted to n >= n_0 (TI's own heuristic predicts truth for n >= 512) is untouched. "Must
  use p quantitatively" should read "must use p or n quantitatively".
* **TI-5.** I checked the following instances exactly:
  - The sigma-stable accident (32,5,97): A = {0,4,8,10,16}, B = {3,5,19,21,22},
    C = {6,15,24,26,31}. It is a pencil with T = {1,15,17,31}. With B as tester, the even part
    of A is not antipodal, so the parity lemma fails. Note that sigma = 17 fixes every fibre
    setwise, so (G) holds trivially there. The separation of (G) and (U) is still valid.
  - Every certificate has \|T\| = 2.
  - At n = 16 every accident is unramified (`census_small_p.py`).
* **TI-8.** The implication is true but vacuous:
  - The E1 pullbacks W_m have P = 6m^2, n = 8m, r = m and chi = 2m^2. This forces
    kappa >= 216/128 = 27/16, which is exactly the production threshold for components of
    degree n/8.
  - E2 forces kappa >= 9/8.
  - The second cubic class on mu_16, ({0,1,8},{6,9,14},{7,11,13}) with P = 20, forces
    kappa >= 125/128.
  - The value 0.712 is correct for the other two cubic classes (P = 18), but it is not binding.

  The "most promising direction" of TI section 6 is therefore closed (`check_tpc_examples.py`).

### 1.2 transfer-norms.md (TN)

| # | Claim (short) | Referee status | Notes |
|---|---|---|---|
| TN-1 | Lemma 1: Case I/II dichotomy; lam = cross ratio of the products; lam~ is never real in characteristic 0; COMPUTED alpha in {-1, 2} for 28 of 748 Case-II triples | **CONFIRMED** (not new; see TI-4) | arg(1 - e^{it}) = (t - pi)/2, so lam~ is real only if u = v; reality in one embedding is reality in all. The referee census reproduces Case I/II = 600/728, 64/0, 52/20 and the 28 of 748 (`misc_checks.py`). |
| TN-2 | Prop. 2: the pencil holds at P_g iff E_i is in P_g for 1 <= i <= d-1, and then E_i is also in P_{g^{-1}}. Remark 2': the 2-units u_y are real, so everything sits at one prime of Q(zeta_n)^+, and the crude bound improves to p > 2^{(2d+1)N/4} | **CONFIRMED** | See the first note below. |
| TN-3 | Lemma 3: for the generic unramified pencil, linear power-sum relations occur only at j = 0, +-1 | **CONFIRMED** (generic); the split version is correctly CONJECTURED | The specialisation and Vandermonde argument is valid for char 0 or char > d. |
| TN-4 | Prop. 4: forced prime counts; (I2) doubling only at j = 1 mod n/2^a; bilinear elimination gives no gain; the in-tree e_0 + e_inf bound is the best from these memberships | **CONFIRMED, minor GAP** | See the second note below. |
| TN-5 | Lemma 5 (x^k is Moebius on mu_n only for k = +-1); Prop. 5' (T = ∩ J(E_i), \|T\| <= min log\|N(E_i)\|/log p) | **CONFIRMED** | See the third note below. |
| TN-6 | Thm. 6 (AM-GM and pigeonhole barrier: 3.4e6 and 5.0e7 primes needed, 2 supplied); Cor. 6' (reach of two-prime norm size) | **CONFIRMED** | Reproduced: 3.398e6, 5.026e7, 5.635e7, 4.45e9, 8.21e9. Cor. 6' ranges: N = 16 all d; N = 32, d <= 9; N = 64, d <= 4. nu_+ = 0 is forced for N = 32 (all d), N = 64 (d <= 21) and N = 128 (d <= 26). |
| TN-7 | Prop. 7: with all n/2 primes only levels i <= 5 lift | **CONFIRMED** (worst case) | log2(6 binom(d,5)) = 135.68 < 158 < log2 binom(d,6) = 158.51. The bound is uniform over configurations; particular configurations may lift more. The unit-height part is heuristic and was not checked. |
| TN-8 | Task (d): four full fibres add only the frequency +-2; partial fibres give no cyclotomic linear relation | **CONFIRMED** (linear shadow) | With r = 4, (I2) gives j < 3 e_inf. The partial-fibre sentence is interpretive. |
| TN-9 | COMPUTED census | spot-checked, agrees | n = 16 counts at every listed prime. (32,6,97): 3095/467 Case I/II; patterns {} 2760, {3} 311, {1,3,5} 14, {2,3,4} 7, {1,5} 1, {2,4} 2 (`census_32_6_97.py`). |
| TN-10 | Norm-size proof refuted as a method | **CONFIRMED** | |
| TN-OPEN | "Why E_3 vanishes so often at (32,6,97)" | **RESOLVED** by Lemma R2 | 308 of the 311 classes are reflection-symmetric with the fixed points in the fixed fibre. |

Notes to the table:

* **TN-2.** The equivalence holds coefficientwise, and the X^0 and X^d coefficients hold
  automatically. For the reflection, inversion maps the pencil to (-A, -B, -C), and
  E_i(-E) = sigma_{-1}(E_i(E)). For delta, sigma_{-1}(delta) is a root of unity times delta, so
  delta lies in P_g P_{g^-1} and p^2 divides N(delta). Every E_i lies in P_g and in P_{g^-1}
  on all certificates. At P1 and P2 the improved bound is already superseded by the in-tree
  order-128 lattice transfer, so its value lies in other primes and base cases.
* **TN-4.**
  - The memberships are proved. The rotation argument (an affine map taking three unit-circle
    points to unit-circle points is a rotation) is valid.
  - The gap: "exact" in item 2 needs the c-linear coefficient of p_j to be nonzero for
    e_inf < j < 2 e_inf. That holds at j = e_inf and generically. So these are exact counts of
    formally forced memberships, and lower bounds in general.
  - "Best contradiction" is confirmed only as a comparison of the four listed elements under
    AM-GM, not as optimality over all norm arguments.
  - Numbers: 100,527,251.9 and 7.51e7.
* **TN-5.** (Lemma 5, Prop. 5'.)
  - x^k(cx + d) - (ax + b) has n roots and degree <= n - 1, so it vanishes identically.
  - T = ∩ J(E_i) holds on all certificates.
  - The Galois pair at (32,6,97) is reproduced exactly: T = {1,3,29,31} and {1,11,21,31},
    E_2 = E_3 = E_4 = 0, and N(E_1) = N(E_5) = 2^4 97^4.
  - "The only formal transport is P_g <-> P_{g^-1}" is an interpretation of Lemma 5, not a
    theorem.

### 1.3 transfer-point-counting.md (TPC)

| # | Claim (short) | Referee status | Notes |
|---|---|---|---|
| TPC-1 | General monomial Wronskian bound P <= (1/M) Sum_Q max_lambda <lambda, e(Q)> + (M-1) chi/2; the unit square (in-tree (W)) is optimal at y = 3/4, forcing x >= 1/12 | **CONFIRMED, minor GAP** | See the first note below. |
| TPC-2 | E1: non-toric involution of mu_8; Kummer pullbacks W_m with g = (m-1)^2, chi = 2m^2, P = 6m^2 | **CONFIRMED** | Exact dependence over Q(zeta_8); P(W_1) = 6 exactly. sigma(0) and sigma(inf) are not in {0, inf}, because 0 is non-critical and phi(0) != phi(inf). |
| TPC-3 | E2: two primitive quartic classes on mu_16 with S_4 monodromy, an irreducible genus-4 correspondence, chi = 18 and P = 36; they exist in F_P1 and F_P2 | **CONFIRMED** | See the second note below. |
| TPC-4 | Limit theorem: a nondecreasing per-component f valid on these correspondences has f >= 3/4 at (1/4,1/8) and (3/8,3/16); linear bounds need 4 alpha + beta >= 3 and chi(C) < n(d-1)/4 | **CONFIRMED** | See the third note below. |
| TPC-5 | Saturation rigidity refuted by E5; linear bounds valid on E1 and E5 cannot exclude the four-fibre target | **CONFIRMED** | Saturation of E5 on mu_8 checked exactly. The Y-discriminant is a squarefree quartic, so the curve is irreducible of genus 1. \|S\| = 8. The linear-bound algebra was re-derived. |
| TPC-6 | Conjectured sharp line P <= (1/2) n a + chi | CONJECTURED | Consistent with every referee example: equality on E1 and E5, strict on E2 and on the cubics. |
| TPC-7 | k <= 2 + (2n - 6)/(3d) full fibres without a toric deck (p > 2n(d-1)); conditionally k <= 108^(1/3) (n/d)^(2/3) | **CONFIRMED** | Summing (W) with 1.2 and chi(C) <= 2(d-1)^2 gives the first bound; Hoelder gives the second. Sharp at (8,2). |
| TPC-8 | Exact Euler characteristic Sum_W (2g_W - 2) = -2(d-1) + Sum_b delta_b; branching window | **CONFIRMED** | See the fourth note below. |
| TPC-9 | (I1), (I2) | **CONFIRMED** | Same as TI-3. |

Notes to the table:

* **TPC-1.** The valuation-subspace argument and Sum_Q e(Q) = 0 were checked. The exhaustive
  optimisation over widths and M reproduces 1/12 at the unit square, ahead of 3/40 and 1/14
  (`lambda_opt.py`).
  - The gap: optimality assumes unmixed S-places, that is, e_0 = e_inf = 1 and Case I. In
    Case II, or with ramification at 0 or infinity, mixed places occur and the claim holds only
    up to the small corrections they cause.
  - "Optimal" means optimal within monomial-set Wronskians only.
* **TPC-3.** For both classes:
  - the dependence over Q(zeta_16) is exact;
  - P(C) = 36 exactly, with no extra points of mu_16^2;
  - modulo q ~ 2^61, W is squarefree of degree 6 and the critical-value resultant is
    squarefree of degree 6, which certifies six distinct critical values in characteristic 0;
  - e_0 = e_inf = 1, and phi(0) != phi(inf), both non-critical.

  Simple branching then gives S_4 monodromy and an irreducible C of genus 4. The rank-2
  argument for the Kummer pullbacks is valid because the zeros of x and of y are simple and
  disjoint. Existence in F_P1 and F_P2 follows automatically by reduction.
* **TPC-4.** The logic holds, and E1 and E2 satisfy the hypotheses. Scope: monotonicity of f in
  a/n is essential. E1 and E2 sit at a/n = 1/8 and 3/16. An irreducible production
  correspondence has a/n = 1/4 - O(1/n). In characteristic 0 no primitive three-full-fibre
  pencil of degree N/4 exists for N >= 64 (the in-tree dichotomy forces antipodality, so phi
  is a function of x^2). A bound restricted to correspondences and decreasing in a/n is
  therefore not refuted by any example (section 3). For universal bounds, E5 at (x, a/n) =
  (1/2, 1/4) with ratio 1 closes even that door, under continuity in the ratios.
* **TPC-8.** The formula was re-derived independently (orbits of <sigma_b> on ordered pairs).
  It reproduces g = 4 for E2 and g = 1 for the cubics. Window numbers: 2.4019e16 and
  1.4412e17; weighted mean cycle count 44,739,239.67; component degree >= 44,739,240, at most
  6 components. The mean cycle count follows from Sum_b delta_b <= Sum_b (s_b - 1) r_b.

Other body claims checked and CONFIRMED:
* Toric components are exactly those with chi = 0.
* P(W) >= k d a_W, via smoothness at unramified full-fibre points.
* The Moebius circle lemma (characteristic 0).
* E1 is sharp for the k-bound at (8,2).
* The saturated-component reformulation: w = (x^n - 1)/(y^n - 1) has divisor
  n((y)_inf - (x)_inf).
* The in-tree component counts: 29 components under the CZ Proposition 2 bound, 6 under the
  Wronskian bound.

The referee census on mu_8 and mu_16 reproduces several reported counts (`census_char0.py`):
* 1328, 64, 72 and 0 characteristic-zero triples at d = 2, 3, 4, 5;
* 88, 4, 8 and 0 classes up to rotation, and 27, 2, 5 and 0 up to the affine group;
* 3 dihedral classes at d = 3 and 8 at d = 4;
* 7 pencils at d = 4, exactly two of them deck-free (E2);
* 5 pencils on mu_8, of which two are deck-free and two have four fibres.

## 2. What the confirmed results combine to

**The transfer theorem does not follow.** It fails in two forms:
* the strong form: no three-full-fibre pencil on mu_{2^30} in F_p, p ~ 2^158, of degree
  2^28 - 2 or 2^28 - 1;
* the ideal form: none of any degree d > n/C' with odd part > 3.

No weaker theorem that excludes a production pencil follows either. The reason is structural:
* TI shows that every identity holds for the accidents.
* TN shows that every forced size condition sits at two primes, where pigeonhole supplies
  non-pencil elements with identical norm data.
* TPC shows that every per-component count is already realised at degree exactly n/4.

The three walls are independent and mutually consistent. TI's attempt to escape wall 1 through
point counting runs into wall 3, as the kappa computation above shows.

What the confirmed results do give, precisely:

**T1. Transfer above an exponential threshold.** Source: TN Remark 2' together with the in-tree
characteristic-0 classification.
* *Statement.* Let p be prime, N = 2^nu with N | p - 1, and d >= 1. If p > 2^{(2d+1)N/4}, every
  split pencil of degree d with three full fibres on mu_N in F_p is the reduction of a pencil
  over Q(zeta_N). Hence 3d <= N and the odd part of d is 1 or 3.
* *Improvement.* The in-tree threshold was 2^{(2d+1)N/2}.
* *Reach at p ~ 2^158:* N <= 16, all d; N = 32, d <= 9; N = 64, d <= 4. At P1 and P2 the
  in-tree order-128 lattice transfer is stronger.

**T2. Necessity of size hypotheses.** Source: TI certificates. Any valid statement of the form
"p > T(n) implies the characteristic-zero dichotomy or degree spectrum" must satisfy each of:
* T(64) >= 449 for d = 11 > n/6;
* T(64) >= 193 for d = n/4 - 2;
* T(32) >= 353 for d = n/4 - 1;
* T(32) >= 449 = 14n + 1 for the statement "every degree-6 pencil on mu_32 is antipodal". The
  TI census files at p = 97, 193, 257, 353 and 449 were re-verified class by class: there are
  3286, 207, 77, 37 and 29 accidental pencils with neither an antipodal fibre nor a fibre in one
  parity class (`antipodal_counts.py`, `antipodal_counts2.py`).

The classification (degree spectrum) fails in F_257 at n = 256. The pullback
(64,11,257) -> (256,44,257) is verified, and all its fibres are antipodal.

**T3. Sharp ramification detector (Lemma R1).**
* *Setting.* char 0 or char p > d, e = e_inf, g_0 the leading coefficient of Z_A - Z_B, and
  weights w_i = prod_{l != i}(c_i - c_l)^{-1} at c = (1, 0, alpha).
* *Statement.* Sum_i w_i p_j(fibre_i) = 0 for 1 <= j < 2e, and the sum equals e g_0^2 at
  j = 2e. Mirror statement at 0.
* *Consequence.* e_inf = (1/2) min{j : weighted sum != 0}, provided p does not divide e_inf.

**T4. Middle-level vanishing (Lemma R2).**
* *Statement.* Let d = 2h. Suppose B is the image of A and C the image of itself under a
  reflection x -> c/x whose two fixed points lie in C. Then E_h = 0 in Z[zeta_n].
* *Consequence.* This family carries at most d - 2 independent coefficient conditions in the
  E_i formulation, consistent with TI's count of (d-2)/2 for the inversion family. The family
  produced TI's (64,14,193) and (32,6,97) certificates; both have E_{d/2} = 0, verified.

**T5. Structure of any hypothetical pencil without a toric deck.** Source: TPC with in-tree
(W).
* It has at most 2 + (2n - 6)/(3d) full fibres.
* Sum_b delta_b >= (d-1)(3d - 2n/3 - 2).
* Every component of its correspondence has degree >= ceil((9d - 2n)/6).

Together with the in-tree e_0 + e_inf <= 100,527,252, these are the only proved constraints at
production. None comes near a contradiction: a generically branched pencil satisfies all of
them.

**T6. No-go theorems.** Sources: TPC 3.3 together with E1, E2 and E5; TN Thm. 6.
* No nondecreasing per-component bound valid in characteristic 0 excludes a degree-<= n/4
  three-full-fibre pencil whose components have chi >= n a/4 and a >= n/8.
* No bound of shape (kappa n^2 r^2 chi)^(1/3) with kappa < 27/16 is valid.
* No norm-size certificate on the forced memberships works once n >= 2^10 at p ~ 2^158.

T1, T3, T4 and the full-fibre bound in T5 are new or sharpened. The rest of T5 is in tree. T2
and T6 are useful only as closures of lines of attack.

## 3. Next step: the approaches are exhausted

I see no concrete next step that is likely to prove the transfer theorem at production.

Reasons:
1. **Characteristic-free input is dead.** The accidents of TI satisfy every identity that holds
   in characteristic 0 or > n. A proof must use p or n quantitatively.
2. **Size input is dead for unramified pencils.**
   - All pencil conditions are congruences at the single prime P_g^+ of Q(zeta_n)^+, that is,
     at P_g and P_{g^-1} (TN Remark 2').
   - The family of candidate elements has about 2^{n/2} members, against p^2 ~ 2^{316}. So
     pigeonhole produces non-pencil elements with identical membership and size data.
   - Hence no single-element argument can work: not AM-GM, not Minkowski, not the order-128
     ellipsoid method, and not lattice minima "beyond AM-GM".
   - Taking all d - 1 conditions jointly escapes pigeonhole (4^n << p^{d-1}), but the E_i have
     degree up to d in the configuration, and no method controls such systems.
3. **Point counting is dead for universal bounds.**
   - E1, E2 and E5 realise the profiles needed at d = n/4 exactly.
   - The production degrees differ from n/4 by 3/n or 6/n in the ratio. Any bound continuous
     in the per-component ratios cannot separate them.
4. **What remains is only logically open.**
   - Option (a): an input that sees the 2-adic arithmetic of d and the size of p at the same
     time, applied to all ~n/4 conditions at once.
   - Option (b): a point-counting bound valid only for full correspondences of split pencils
     and decreasing in a/n. It would exploit the fact that characteristic 0 has no primitive
     degree-N/4 examples for N >= 64. That this is the only door left open by examples is a
     referee observation.
   - For neither is any mechanism known. In arithmetic terms the statement is "no unexpected
     relation of small height among about n/4 reductions of cyclotomic integers modulo one
     fixed prime". Such statements have been proved for a specific prime only inside the norm
     range, which here means order <= 128.

**Recommendation.**
* Stop attacking the transfer theorem at production.
* Record two explicitly named open hypotheses:
  - (H_q) no split pencil of degree 2^28 - 2 on mu_{2^30} in F_P1;
  - (H_h) no pair of degree-(2^28 - 1) pencils of the half-rate four-head type.
* Attach to them:
  - the evidence: generic first moment exp(-2.79e10), symmetric families exp(-1.4e10), the
    classification proved at P1 and P2 up to order 128 in tree, and the three method no-gos
    confirmed here;
  - the fact that the MCA integers 447,392,428 (P1, rate 1/4) and 268,435,457 (P1, rate 1/2)
    are decided conditionally on them.
* Do not pursue CZ-constant sharpening (closed by E1), new pencil identities (closed by the
  certificates), or norm descent for unramified pencils (closed by the two-prime supply).
* If work on this cone continues anyway, the only option not yet blocked by an example is
  4(b). Its first falsification test is whether a primitive degree-8 three-full-fibre pencil
  with irreducible correspondence exists on mu_32 in characteristic 0. Even a negative answer
  would only leave the method unrefuted; it would not supply one.

## 4. Referee lemmas, with proofs

**Lemma R1 (sharp (I2)).** Let K have characteristic 0 or p > d. Let Z_A, Z_B, Z_C be monic of
degree d with pairwise disjoint simple roots and Z_C = alpha Z_A + (1 - alpha) Z_B, alpha not in
{0, 1}. Put G = Z_A - Z_B, e = d - deg G and g_0 = lead(G), and set F_c = Z_B + c G, so that
F_1 = Z_A, F_0 = Z_B and F_alpha = Z_C. With w_i = prod_{l != i}(c_i - c_l)^{-1} at
(c_1, c_2, c_3) = (1, 0, alpha):

  Sum_i w_i p_j(F_{c_i}) = 0 for 1 <= j <= 2e - 1, and = e g_0^2 for j = 2e.

*Proof.*
1. Write F_c = X^d + Sum_l (-1)^l e_l(c) X^{d-l}. Since deg G = d - e, e_l(c) is constant in c
   for l < e, and affine in c for every l. Also e_e(c) = const + (-1)^e g_0 c.
2. Newton–Girard writes p_j as an isobaric integer polynomial in e_1, ..., e_j. A monomial of
   weight j has at most floor(j/e) factors of weight >= e. Hence deg_c p_j(c) <= floor(j/e).
3. The weights annihilate 1 and c and send c^2 to 1. This gives the vanishing for j < 2e. At
   j = 2e the sum equals the c^2-coefficient of p_{2e}(c).
4. The only monomial of weight 2e with two factors of weight >= e is e_e^2. By Girard–Waring its
   coefficient in p_{2e} is 2e·1!/2! = e (check: p_2 = e_1^2 - 2e_2, p_4 = ... + 2e_2^2 + ...).
   So the c^2-coefficient is e (+-g_0)^2 = e g_0^2.

The statement at 0 follows from the reciprocal pencil. QED.

*Checks.* All 8 certificates, at both ends. Pullbacks of E1 by x^2, x^4, x^8 (e_inf = 2, 4, 8).
The cubic pulled back by x^2. Six ramified accidents at (32,5,97). (`check_certificates.py`,
`check_I2_ramified.py`.)

**Lemma R2 (middle level on reflection-symmetric configurations).** Let n = 2^nu and d = 2h. Let
A, B, C be pairwise disjoint d-subsets of Z/n with B = -A, C = -C and {0, n/2} contained in C,
with pairwise distinct exponent sums (Case I). Then E_h = 0 in Z[zeta_n]. The same holds after
any rotation, since E_i(E + s) = zeta^{(d+i)s} E_i(E).

*Proof.*
1. Use the reciprocity e_i(S^{-1}) = e_{d-i}(S)/e_d(S) with e_d(S) = zeta^{s_S}, and put
   a = zeta^{s_A}.
2. Then e_i(B) = a^{-1} e_{d-i}(A) and zeta^{s_B} = a^{-1}.
3. C is {1, -1} together with h - 1 inverse pairs, so zeta^{s_C} = -1 and
   e_i(C) = -e_{d-i}(C). Hence e_h(C) = 0.
4. With x = e_h(A):
   E_h = (a - a^{-1})(0 - a^{-1} x) - (-1 - a^{-1})(x - a^{-1} x)
       = -(1 - a^{-2}) x + (1 - a^{-2}) x = 0.

QED.

*Remark.* E_i = -det[[1, 1, 1], [Pi_A, Pi_B, Pi_C], [e_i(A), e_i(B), e_i(C)]] (subtract the B
column). It is alternating in the three fibres, so the lemma holds whichever fibre is the one
fixed by the reflection. The census check below uses this.

*Checks.* 59 of 59 random configurations of this type on mu_64 (`check_sigma_stable.py`). In
the (32,6,97) census, 308 of the 311 classes with pattern Z = {3} are of this type, as are 11 of
the 14 with {1,3,5} and 3 of the 7 with {2,3,4} (`census_32_6_97.py`). The (64,14,193) and
(32,6,97) certificates are of this type and have E_{d/2} = 0.

**Observation R3 (kappa).** Suppose a bound #(W ∩ mu_n^2) <= (kappa n^2 r^2 chi)^(1/3) holds
for all non-toric components of correspondences of split pencils, for large p (or in
characteristic 0). Then:
* kappa >= 27/16, from E1 (P = 6m^2, n = 8m, r = m, chi = 2m^2);
* kappa >= 9/8, from E2;
* kappa >= 125/128, from the cubic class ({0,1,8},{6,9,14},{7,11,13}).

The production exclusion threshold for a component of degree r at d = n/4 is
27 d^3/(2 n^2 r), which equals 27/16 at r = n/8 and 27/32 at r = n/4. So E1 is exactly
extremal, and no admissible kappa excludes production pencils. This is TPC 3.3 specialised to
f(x) = (kappa x)^(1/3).

## 5. Reproduction

All scripts run with `timeout 1200 nice -n 10 python3 <script>` from
`scripts/probes/transfer_wall_referee/`.
Each writes the `.out` file of the same name.

| Script | What it checks |
|---|---|
| `rt_lib.py` | Exact F_p polynomials; Z[zeta_n] arithmetic; Bareiss norms; char-0 dependence test |
| `check_certificates.py` | The 8 TI certificates and all TN invariants on them (T, J(E_i), v_p N(nu_+), E_i in P_g and P_{g^-1}), (I1), sharp (I2), span U |
| `census_32_6_97.py` | The (32,6,97) census file read as data and re-verified: vanishing patterns, the Galois pair, reflection symmetry |
| `check_sigma_stable.py` | The (32,5,97) sigma-stable accident and the parity-lemma failure; Lemma R2 on random configurations |
| `census_char0.py` | Characteristic-0 census on mu_8 and mu_16: triples, classes, pencils, toric decks |
| `census_small_p.py` | n = 16 censuses at small primes (TI 3.2 and the TN tables) |
| `check_tpc_examples.py` | E1, E2, E5 and the cubics: exact point counts, branching data, kappa |
| `check_I2_ramified.py` | Lemma R1 on ramified pencils |
| `lambda_opt.py` | TPC 2.1 Lambda optimisation |
| `numbers_check.py` | Every numerical claim (Thm. 6, Cor. 6', Prop. 7, branching window, first moment, thresholds) |
| `misc_checks.py` | TN Case I/II counts and the 28 of 748; TI pullback (64,11,257) -> (256,44,257) |
| `antipodal_counts.py`, `antipodal_counts2.py` | The TI 3286-versus-3524 discrepancy; re-verification of the (32,6) census files at p = 193, 257, 353, 449 |
