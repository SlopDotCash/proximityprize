# The two grand challenges: what a solution is, what is proved, and what is missing

Snapshot of 2026-11-29. **Neither grand challenge is resolved.** This note states the two
problems in their operational form, separates the two budget regimes that the campaign has
been conflating, collects the strongest proved bounds in each regime, states the sharp
conjecture that the evidence supports, and explains exactly why each available method stops
where it does. It ends with a proof programme and the tests that would falsify it.

Evidence labels: **[L]** kernel-checked Lean in this tree, **[P]** published or written
proof (not kernel-checked here), **[C]** computation reproduced for this note, **[H]**
conjecture or heuristic. External statements are quoted from the
[literature survey of 2026-11-27](surveys/2026-11-27-contract-and-literature.md); the
anti-repeat record is the [no-go survey](surveys/2026-11-27-no-go-map.md).

## 1. The problems

`F` is a finite field with `q` elements, `G = mu_n` the subgroup of order `n = 2^nu` of
`F^*` (a coset gives an equivalent code), `C = RS[F, G, k]`, `rho = k/n` in
`{1/2, 1/4, 1/8, 1/16}`, `N = n - k`. Fix a tolerance `eps*` and put `B = floor(eps* q)`.

- **List profile.** `L(e)` is the largest number of codewords in a closed Hamming ball of
  radius `e`. The list challenge asks for `e*_list(B)`, the least `e` with `L(e) > B`.
  At these parameters the interleaved code of every positive width has the same answer [L].
- **MCA profile.** For words `u0, u1`, a scalar `z` is bad at `e` errors if `u0 + z u1`
  agrees with a codeword on a set `S` of `n - e` sites on which `(u0, u1)` is not a pair of
  codewords. `M(e)` is the largest number of bad scalars of one pair. The MCA challenge
  asks for `e*_mca(B)`, the least `e` with `M(e) > B`.

Both profiles are step functions on the grid `e/n`. The sponsor's "largest `delta*`" is the
non-attained supremum `e*/n`; a submission should say so explicitly. The formal contract
`FullPrizeReview.correctForDomain` and the theorem `RankReview.correctForEveryDomain` restate
`e*` as a finite search over supports. That theorem holds for every linear code presented
with coordinates, uses nothing about smooth domains, and determines no threshold; it must
not be presented as a determination.

### Two budget regimes

| Regime | Budget | Who asks | Where `e*` sits |
|---|---|---|---|
| Linear | `B = Theta(n)`; the campaign benchmarks `P1` (`B = n`) and `P2` (`B = 2n`) at `n = 2^30` | this repository | MCA: between unique decoding and Johnson. Lists: beyond Johnson |
| Polynomial | `B = n^c`; the sponsor's stated range `k <= 2^40`, `q < 2^256`, `eps* = 2^-128` gives `B` up to `2^128`, i.e. `c` about `4.3` at `n = 2^30` | sponsor, all 2026 literature | both believed within `O(1/log B)` of capacity |

The two regimes need different mathematics. Exact integers in the linear regime are
statements about the constant in `eps_mca = c n / q`; they do not address the sponsor's
question "is `delta*` beyond Johnson, and how close to capacity".

## 2. Three languages for one problem

All three are elementary and equivalent. They are recorded together because each makes a
different obstruction visible.

**Syndromes and secants.** Let `h_x = (x, x^2, ..., x^N)` for `x` in `G`; a word `u` has
syndrome `sigma(u) = sum_x u(x) h_x` in `F^N`, and `u` is a codeword iff `sigma(u) = 0`.
The points `[h_x]` lie on the rational normal curve of degree `N - 1`. For a set `T` of
sites write `<T>` for the span of `{h_x : x in T}`. Since any `N` of the `h_x` are
independent:

- `u` is within distance `e` of the code iff `sigma(u)` lies in `<T>` for some `|T| <= e`;
  list members correspond to the distinct minimal such representations. So
  `L(e)` is the **largest multiplicity of a point of `P^{N-1}` in the arrangement of
  `e`-secant spans** of the `n` marked points.
- `z` is bad for `(u0, u1)` at `e` errors iff `sigma_0 + z sigma_1` lies in `<T>` and
  `sigma_1` does not, for some `|T| <= e`. So `M(e)` is the **largest number of points of a
  line that lie on `e`-secant spans not containing the line's direction point**.

**Locators and the key equation.** With `E = Z_T` the error locator and syndromes
`s_1, ..., s_N`, `sigma` lies in `<T>` iff `sum_i E_i s_{i+j} = 0` for `1 <= j <= N - e`.
List members are the squarefree divisors of `X^n - 1` of degree at most `e` in the kernel of
an `(N - e) x (e + 1)` Hankel matrix. For MCA the matrix is a linear pencil
`H(z) = H_0 + z H_1`, and `z` is bad iff `ker H(z)` contains such a divisor `E` with
`H_1 E != 0`. Kronecker's theory of pencils then organizes bad scalars into the finitely
many eigenvalues of the regular part and the split members of a rational scroll.

**Apolarity and the balance parameter.** The polynomials of degree at most `e` annihilating
a syndrome sequence of length `N` are the degree-`e` part of an ideal `(g_1, g_2)` with
`deg g_1 + deg g_2 = N + 1` (Sylvester; Berlekamp-Massey). Put `d_1 = deg g_1 <= deg g_2`,
`r = N - e` (agreements beyond `k`), and

```
b = d_1 - r - 1 .
```

A received word has more than one codeword within `e` only if `b >= 0`, and its candidate
locators are `E = A g_1 + B g_2` with `deg B <= b`. The two extremes are:

- `b = 0` with `g_1` supported at the torus-fixed points `0, infinity` ("monomial" and
  "rational" centres): then all list members share `r` top or bottom coefficients of their
  locators, hence `r` consecutive power sums of their supports. This is the only case in
  which the exact list is known beyond Johnson (Section 5.2).
- `b` maximal (`d_1 = d_2`): the generic centre; list decoding is equivalent to finding
  rational functions of degree `e - N/2` agreeing with a fixed function on `e` sites.

Every known large list on a smooth domain is of the first kind. No theorem says that an
over-budget list must be.

## 3. What is proved

All statements are for characteristic 0 or characteristic larger than `k` unless stated.

| Range | List | MCA | Status |
|---|---|---|---|
| `e < N/2` | `L = 1` | `M(e) = e + 1` for `3e <= N` on every domain, and through `N/2` at the three lower rates | [L] |
| small budgets on every smooth domain | exact for `B` up to explicit windows | two-head law `min(B, max(N/2, floor(B/2)))` at rates 1/4, 1/8, 1/16 up to `B` about `0.83n, 1.08n, 1.21n`; three-head law at rate 1/16 for `1.46n <= B <= 2n` | [L] |
| `delta = J - eta` | `1 / (2 eta sqrt(rho))` | `O_rho(n / eta^3)` (DKT26 Thm 5.12; in-tree `342 n / (q rho eta^3)`) | [L] |
| agreement `a_1(rho) + eta`, first-order hidden derivatives | `O_rho(n / eta^2)` | `O_rho(n^2 / eta^4)` | [L] upstream |
| fixed gap `gamma` from capacity | `n^{O_gamma(1)}`, explicit exponent `ceil(exp(1.5/gamma))` | same with one more factor `n` | [P]; [L] upstream for the capacity chain |
| entropy radius | lists exceed any budget below `q` once `H_q(delta) > 1 - rho` | MCA error 1 | [L] |
| smooth domain, `n = h s`, `k = m h` | at least `C(s-1, m+1)/s` codewords at agreement `k + 2h - 1`, every field (Al Kindi) | failure follows from lists | [P]; in-tree lift theorems [L] |

`a_1(rho)` is the first-order hidden-derivative agreement: `0.6899, 0.4688, 0.3191, 0.2181`
at the four rates, against Johnson `0.7071, 0.5, 0.3536, 0.25`.

### The sponsor's regime, `n = 2^30`, `q` about `2^256`, `B = 2^128`

Kernel-checked brackets for every prime `P_BLS <= p < 2^256` with a smooth domain of order
`2^30`, at every width: [largest error count proved safe, smallest error count proved to
fail]. From the [sponsor-regime scoping](surveys/2026-11-29-sponsor-regime-scoping.md), which
names the theorem behind every entry.

| Rate | List | MCA | List radii |
|---|---|---|---|
| 1/2 | [338,952,192; 528,482,305] | [332,922,880; 528,482,305] | [0.3157; 0.4922] |
| 1/4 | [581,959,680; 796,917,761] | [570,425,344; 796,917,761] | [0.5420; 0.7422] |
| 1/8 | [743,964,672; 931,135,489] | [734,003,200; 931,135,489] | [0.6929; 0.8672] |
| 1/16 | [850,657,280; 1,002,438,657] | [843,055,104; 1,002,438,657] | [0.7922; 0.9336] |

Safety comes from first- and second-order hidden-derivative interpolation
(`SecondOrderAllWidthLists.production_budget`, `ScaledSquarefreeSafety.uniform_security`,
`StratifiedSecondOrderProduction`); the three lower-rate MCA floors shown are proved for the
BLS12-381 scalar field and drop to 570,163,200 / 731,119,616 / 839,385,088 for every prime above
`2^246`. Failure comes from the reserved-fibre construction (`SmoothReservedListBoundary`,
`SmoothReservedMcaBoundary`). No single Lean theorem states the whole bracket yet; the
scoping note gives the assembly. Order-three interpolation would raise the list floors to
343,791,976 / 589,897,482 / 752,565,291 / 859,049,193 with one missing theorem (an order-three
origin rank bound); order-three MCA cannot fit the budget at this length, because each stage
costs a factor `(2k)^4`.

So the sponsor's first question ("is `delta*` greater than Johnson") has the proved answer
**yes** for both challenges at all four rates in this field range, and the kernel-checked answer
**no** for MCA at the benchmark prime `P1`. The second question ("how close to capacity") is
open: the windows have width 0.14 to 0.21.

### The benchmark cells, `n = 2^30`

Status after the independent audits of 2026-11-28 (eight referee reports, one per group of
cells; no mathematical error was found in any endpoint chain). "Lean" is the interval certified
by kernel-checked theorems end to end on the named code; "written" endpoints are proofs that the
auditors reconstructed without finding a gap. The table in
[full-prize-review.md](full-prize-review.md) shows the written intervals.

| Cell | Table interval | Lean end to end | Written-only part |
|---|---|---|---|
| P1 MCA 1/2 | [268,435,457; 313,174,699] | same | none |
| P1 MCA 1/4 | [447,392,428; 480,946,859] | same | none |
| P1 MCA 1/8 | 536,870,912 exact | same | none |
| P1 MCA 1/16 | 536,870,912 exact | same | none |
| P2 MCA 1/2 | [313,250,001; 380,283,564] | [309,812,501; 380,283,564] | lower end |
| P2 MCA 1/4 | [534,425,001; 553,648,129] | [529,407,001; 553,648,129] | lower end |
| P2 MCA 1/8 | [671,088,640; 679,477,248] | same | none |
| P2 MCA 1/16 | 715,827,882 exact | same | none |
| P1 list 1/2 | [319,373,769; 500,520,279] | [314,491,700; 500,520,279] | lower end |
| P2 list 1/2 | [321,048,806; 502,025,926] | [314,491,713; 502,025,926] | lower end |
| P1 list 1/4 | [540,186,852; 771,728,657] | [536,870,914; 771,751,937] | both ends |
| P2 list 1/4 | [549,755,814; 771,741,384] | [536,870,914; 771,751,937] | both ends |
| P1 list 1/8 | [707,327,427; 920,811,049] | [694,116,763; 922,746,881] | both ends |
| P2 list 1/8 | [709,206,475; 921,826,181] | [694,116,790; 922,746,881] | both ends |
| P1 list 1/16 | [819,801,883; 989,855,734] | [805,306,371; 989,855,745] | both ends |
| P2 list 1/16 | [820,050,001; 989,855,741] | [805,306,403; 989,855,745] | both ends |

The written list upper ends depend on exact censuses run by in-tree C++ or Python programs;
the auditors reproduced their small controls but not every production run. The written list
lower ends use the differential-equation method of Section 5.1 with first integrals of small
degree. The main formalisation gaps they list are a multi-point resultant intersection bound,
the specialisation of tame covers, and the interleaved-to-scalar reduction.

Two of the open MCA cells now reduce to single algebraic quantities. On `P1` at rate 1/4,
`CarbonMCAP1QuarterCubicInterval` proves that on the window `[447,392,428; 459,815,893]` the
first failure is `447,392,428 + ceil((805,306,361 - S)/6)` whenever the maximal three-head root
score `S = max 2[r(P)+r(Q)+r(P-Q)] - 3 max(deg P, deg Q)` over coprime `P, Q` of degree at most
268,435,454 is at least 730,765,571 (`r` counts roots in the subgroup); a full split pencil
gives `S = 805,306,362`, and the best known pair, pulled back from 16 sites, gives `9n/16`. On
`P1` at rate 1/2 the first unresolved count is equivalent to a punctured four-word list.

## 4. The attack side is universal, dyadic, and binding

For `D | n` and a set `U` of sites, the locator of `U` together with `g` cosets of `mu_D`
is `Z_U(X) G(X^D)`. Its coefficients in degrees above `deg - D` do not depend on which
cosets were chosen. Hence, for agreement `t < k + D`, the centre `Z_U(X) X^{Dg}` has every
such union as an agreement set, and the list has at least `C(n/D - c, g)` members in
**every** field containing `mu_n`. Reserving one fibre and fixing the product of the chosen
cosets (which lives in the finite group `mu_{n/D}`) doubles the reach: this is the
`C(s-1, m+1)/s` bound above, of size `2^{(2 - o(1)) H(rho)/eta}` at gap `eta = 2/s`.

Two facts make these constructions decisive at prize parameters.

1. **They beat counting.** Pigeonhole on prescribed coefficients gives lists of size
   `C(n, t)/q^{t-k}`, which exceed `B` only for gaps below about `H(rho)/log2 q`. The
   structured lists exceed `B` for gaps up to about `2 H(rho)/log2 B`. Since `B < q`
   always, the structured lists reach farther. At `q = 2^256`, `B = 2^128`, rate 1/2 the two
   gaps are `1/256` and `2/256`.
2. **They are dyadic.** The quotient order `s` must be a power of two, so the attack
   threshold is a step function of `B`: the gap is `2/s*(B)` where `s*(B)` is the least
   admissible `s` with `C(s-1, rho s + 1)/s > B`. At `B = 2^128` and rate 1/2,
   `s* = 256` (`s = 128` gives only about `2^116`). The predicted first failing list counts
   at `n = 2^30` are `528,482,305`, `796,917,761`, `931,135,489`, `1,002,438,657` in rate
   order [C, from the survey]. The benchmark upper list endpoints are this construction with
   small refinements.

MCA failure follows from lists: one received pair has at least as many bad scalars as the
list size at the same radius [L, `SameDomainListMca`], and `s` codeword pairs at joint
distance `e + 1` give up to `s(e + 1)` bad scalars. The MCA attack threshold is therefore
at most the list threshold, and heuristically the list threshold at budget about `B/n` [H].

## 5. The sharp conjecture and the evidence for it

**Conjecture S (structured optimality) [H].** For a prime field `F_p`, a smooth domain of
order `n = 2^nu` with `p > n^C`, and rate `rho` in the prize set, there are absolute
constants `c, c_2` with

```
L(e) <= n^c * 2^{c_2 H(rho) / eta},      M(e) <= n^{c+1} * 2^{c_2 H(rho) / eta},
eta = (N - e)/n .
```

Together with Section 4 this gives `1 - rho - delta*_list = Theta(H(rho)/log2 B)` and
`1 - rho - delta*_mca = Theta(H(rho)/log2(B/n))` for `B >= n^{c+2}`. The constructions force
`c_2 >= 2`. The conjecture is false in small characteristic and for full-length codes
(counterexamples of AGG26 and DKTZ26 type), so both "prime field" and "`n << p`" are needed.

What is actually proved toward it, in increasing strength of hypothesis on the centre:

### 5.1 All centres: `n^{exp(1.5/eta)}`

Hidden-derivative interpolation of order `d` forces every list member to satisfy one
differential equation `Q(X, f, f', ..., f^{(d)}) = 0`, and Bezout-type counting bounds the
solutions of degree below `k` by `n^{O(d)}`. The reach of order `d` at rate 1/2 is the
radius `0.3101, 0.3182, 0.3239, 0.3282` for `d = 1, 2, 3, 4` (corrected 2026-11-29 from exact finite-`m` optima) and
`0.3379` at `d = 12` [C, in-tree]; asymptotically the gap decays like `1.5/ln d`. With
`B = 2^128` at `n = 2^30` the exact budget accounting allows order 3 for lists (reach
0.3202 at rate 1/2) and order 1 for MCA at rate 1/2 (0.3101; order 2 MCA is budget-limited
at 0.3062 there, and order 3 MCA does not fit at any rate), so this method cannot pass
radius about 0.33 at rate 1/2 in the sponsor's regime.

### 5.2 Rational centres with `r >= n/8`: exact, by norm descent [L + P]

If two list members share `z` conjugate power sums of their supports (odd exponents at
dyadic level `N`), the difference of the indicator vectors, folded to `Z[zeta_N]`, lies in
`z` distinct primes above `p`, so its norm is divisible by `p^z`; its coefficients are in
`{-2, ..., 2}`, so its norm is at most `(2N)^{N/4}` in absolute value. If
`p^{2z} > (2N)^{N/2}` the vector is antipodally symmetric and the argument descends to
level `N/2`. With an interval of `r` consecutive exponents the top level has `z` about
`r/2`, so the descent runs **exactly when**

```
r/n  >  log2(2n) / (2 log2 p) .
```

At `n = 2^30` this is `r/n > 0.098` for `p` about `2^158` and `> 0.061` for `p` about
`2^256`. In that band the list of a rational centre is the characteristic-0 list, and it is
counted exactly (`LowDegreeCenterListRigidity`, [low-degree-center-list-rigidity.md](low-degree-center-list-rigidity.md)).
Below it, down to the pigeonhole threshold `r/n` about `2 H/log2 p` where accidental pairs
provably exist, nothing is known even for monomial centres. The predicted thresholds of
Section 4 (`r/n = 2/256` at `q = 2^256`) lie inside this unproved band.

### 5.3 Few-codeword configurations: characteristic 0 solved, transfer open

In the linear regime an over-budget pair needs three or four codeword pairs ("heads") far
closer together than the generalized Singleton bound allows. Such configurations are
equivalent to pencils of polynomials with several completely split fibres on `G`
(for example: `P`, `Q`, `P - Q` of degree `n/4 - 2` all dividing `X^n - 1` at rate 1/4 on
`P1` [L]). Over the complex dyadic roots of unity the admissible degrees are classified
(three disjoint full fibres of degree `d` exist iff `3d <= N` and the odd part of `d` is 1
or 3 [P, in-tree]); a census at `N = 16` reproduces that list [C, this note: 36 cubic
triples in two Galois classes, none of degree 5]. Whether the same holds in `F_p` at
`N = 2^30` is open. This is one instance of the transfer wall below.

## 6. Why each method stops

**Interpolation.** Guruswami-Sudan reaches exactly Johnson [L, `GSJohnsonWall`]. Hidden
derivatives pass Johnson, but each order adds a factor `n` to the list bound while the reach
improves like `1/ln d`. The true lists near capacity are exponential in `1/eta` and (in all
known examples) independent of `n`; a differential equation of order `d` has a `d`-parameter
solution family, and the method counts all of it.

**Norm transfer needs many congruences on one small element.** A power-sum coincidence over
an interval gives one cyclotomic integer of height `O(1)` lying in `r/2` conjugate primes;
that is why Section 5.2 works. A general list is certified by a single syndrome, that is,
by one rank drop of an `N x Lr` matrix whose minors have height exponential in `n`. Each
minor lies in one prime to first order. No element of small height with many prime factors
is available, so norm size gives nothing for general centres. The same count explains why
the split-pencil question is open exactly when the pencil is unramified at `0` and
`infinity`: ramification there is what produces power-sum coincidences, and in tree it is
bounded by `e_0 + e_infinity <= 100,527,252` for the rate-1/4 pencil [L + P].

**The transfer wall.** In characteristic 0 linear relations among `2`-power roots of unity
are generated by antipodal pairs, and multiplicative relations among `1 - zeta^j` by
distribution relations; both are coset structure. In `F_p` with `p` far below `exp(n)`
accidental relations exist: by counting, a relation imposing fewer than about
`2 n H / log2 p` independent conditions has accidental solutions, and in tree explicit
accidents appear from order 256. The conjecture is that above that count there are none.
Every "existence in the named field remains open" statement in the ledger is an instance.

**Subgroup point counts.** Stepanov-type bounds (Corvaja-Zannier) bound the number of
points of the correspondence `phi(x) = phi(y)` with both coordinates in `G` by about
`4.8 n^{2/3} d^{4/3}`; three full fibres give `3 d^2` points. At `d` about `n/4` the bound
is `0.75 n^2` against `0.19 n^2`, so it does not exclude existence. With `r` full fibres it
excludes `r > 4.8 (n/d)^{2/3}`, about 12 at `d = n/4`, where at most four fit. In tree it is used to bound the number of components instead.

**Set systems and moments.** Sizes and pairwise overlaps of agreement sets stop at Johnson;
raw moments of Gauss periods are false at depth 6 at both benchmark primes; neither carries
phase information. See the no-go survey.

## 7. A proof programme

A proof of Conjecture S, or of exact values in the linear regime, has to supply the
following. Each step is stated so that it can be tested or refuted on its own.

**A. An inverse theorem for lists.** *If a centre has more than `B_0(eta)` codewords at
agreement `k + eta n`, then after discarding `O(1)` of them the rest share at least
`c eta n` consecutive power sums of their supports (equivalently the centre is rational with
small denominator after a low-degree twist).* This is the reduction from general centres to
Section 5.2. Nothing of this kind is proved. First tests: exhaustive lists at
`n = 16, 32, 64` over primes with `p > n^n` (where transfer is a theorem), asking whether
every maximal list is of rational type; and the same question for the first-order
differential equation: do two members of one first-integral family ever share a power-sum
interval.

**B. Rigidity below the norm band.** Extend Section 5.2 from `r/n > log2(2n)/(2 log2 p)`
down toward `2H/log2 p`. In exact terms: let `a_r` be the product of the degree-one primes
`(p, zeta - g^j)` of `Z[zeta_n]` over odd `j <= r`. *Show that `a_r` contains no nonzero
element with coefficients in `{-2, ..., 2}` once `r/n >= C/log2 p`.* For an element with
coefficient vector `a`, AM-GM over the `n/2` embeddings gives `|a|^2 >= p^{2z/m}` with
`z = #{j}` and `m = n/2`; Minkowski gives an element with `|a|^2 <= 0.24 m p^{2z/m}`. The
vectors in question have `|a|^2 <= 4m`. So the statement is true by AM-GM when
`p^{2z/m} > 4m` (the norm band) and false by Minkowski-type counting when `p^{2z/m}` is
below a constant; in between it asks for the shortest vector of one explicit ideal lattice
to within better than the factor `sqrt(m)` that separates the two general bounds. Using
several list members at once does not help: multiplication by `zeta` permutes coordinates
up to sign, so the rotations of one short vector already span a full-rank sublattice of
determinant at most `|a|^m`, and the resulting volume bound is again exactly AM-GM. This is
the precise form of the transfer wall for monomial centres.

**C. MCA from lists at the same radius for Reed-Solomon codes.** False for general linear
codes and false with constant 1 here (few heads give `s(e+1)` bad scalars), but the
hidden-derivative proofs give MCA at the cost of one factor `n`. The needed statement is
`M(e) <= n * poly * L'(e)` with `L'` the list profile of the two-fold interleaved code.

**D. Classification of degenerate few-head configurations in `F_p`.** For the linear regime:
prove that pencils with three or four completely split fibres on `mu_n` are pullbacks of
the characteristic-0 ones when their degree exceeds `C n / log_n p`. This is the transfer
wall in its smallest instance. Raw material in tree: Wronskian and logarithmic-derivative
identities [L], monodromy and ramification bounds [P], the characteristic-0 classification
[P]. An identity recorded here may help: after moving the fibre through `X = infinity` to
the value `infinity`, the fibre polynomials are `F_0 + c G` with `deg G = d - e_infinity`,
so the `j`-th power sum of the fibre over `c` is a polynomial in `c` of degree at most
`floor(j / e_infinity)`. For `r` split fibres over `c_1, ..., c_r` with Lagrange weights
`w_i = prod_{l != i} (c_i - c_l)^{-1}`, the vector `sum_i w_i 1_{A_i}` therefore has
vanishing power sums for all `1 <= j < (r - 1) e_infinity`. For `r = 3` the weights are
`(1, -lambda, lambda - 1)` with `lambda` the cross ratio of the three values and
`infinity`. When `lambda` is a small rational (for instance `-1`, which is forced by a
symmetry exchanging two fibres) this doubles the interval available to norm descent.

**What would falsify the programme.** A list of size superpolynomial in `n` at a fixed gap
on a smooth domain with `n << p` (an analogue of AGG26 for thin subgroups) refutes
Conjecture S. An over-budget list at small `n` and huge `p` that is not of rational type
refutes Step A as stated. A split pencil of a degree excluded in characteristic 0, found in
some `F_p` with `p > n^n`, would contradict the transfer principle outright and would show
an error in tree.

## 8. What this pass did

- Recompiled, axiom-audited and reviewed the stalled swarm branches and worktrees. The first
  batch lands 13 modules. Two change what is kernel-checked:
  `UniformThreeHeadThreshold` (at rate 1/16 the first failing MCA count is
  `max(5n/8, floor(B/3))` for budgets from about `1.46n` to `2n`, on every injective domain
  of length `n = 16k >= 2^30` in characteristic above `3n^2`) and
  `SecondPrimeUnconditionalSafety` (the eighth-rate lower endpoint `671,088,640` on `P2`
  end to end; kernel floors `306,780,001` and `525,150,001` at half and quarter rate).
  `PolarNonlinearComponentCap` proves the sharper per-component price used by the written
  half- and quarter-rate floors; its assembly is open. The other ten are building blocks or
  arithmetic certificates. Their notes previously claimed a "closure" of the `P2` half-rate
  Johnson pivot and list caps "over every prime"; neither is a theorem, and the notes now
  say so. The unfinished upstream ArkLib v4.36 upgrade found in one worktree (about 1,400
  staged paths, 5,366 modules never compiled on the new toolchain) is not landed.
- Re-derived the syndrome, Kronecker and apolar formulations above and the norm-band
  threshold of Section 5.2.
- Checked the characteristic-0 census of split pencils at `N = 16` by exact arithmetic in
  `Z[zeta_16]` [C]: degrees 2, 3, 4 occur (37, 4, 7 classes modulo rotation), degree 5 does
  not, in agreement with the in-tree classification. A necessary condition from the place
  above 2 (the function `x -> sum_{a in A} 2^{v_2(x-a)} - sum_{b in B} 2^{v_2(x-b)}` is
  constant on the third fibre) was tested and is far from sufficient: at `N = 16` it admits
  10,368 cubic triples against 36 actual ones [C].
