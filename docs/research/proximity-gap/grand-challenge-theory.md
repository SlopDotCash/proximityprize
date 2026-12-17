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

Kernel-checked theorems state both challenges in the sponsor's own parameter range. For every
prime `P_BLS <= p < 2^256` (the BLS12-381 scalar field and above), every smooth domain
`D : Fin (2^30) -> ZMod p`, every rate and every interleaving width, the first failing error
counts of `RankReview.listAnswer` and `RankReview.mcaAnswer` lie in the following intervals
(`SponsorRegimeBracketV3.bls_bracket_v3`). For `p < 2^255` the two rate-1/2 ceilings are 524,287,992
(`SponsorRegimeBracketV4.bls255_bracket_v4`).

| Rate | List | MCA | List radii |
|---|---|---|---|
| 1/2 | [344,324,637; 524,288,001] | [332,922,881; 524,288,001] | [0.3207; 0.4883] |
| 1/4 | [590,526,858; 796,917,761] | [570,425,345; 796,917,761] | [0.5500; 0.7422] |
| 1/8 | [753,349,118; 931,135,489] | [734,003,201; 931,135,489] | [0.7016; 0.8672] |
| 1/16 | [859,955,370; 1,002,438,657] | [843,055,105; 1,002,438,657] | [0.8009; 0.9336] |

Instances and variants:
- `domain30_bracket_v4` instantiates the `p < 2^255` version on an explicit order-`2^30` subgroup
  of the BLS12-381 scalar field, with no hypotheses left.
- `prime255_bracket_v3` gives the list floors 344,383,242 / 590,607,529 / 753,414,015 /
  860,010,728 for `2^255 <= p < 2^256`.
- `prime246_bracket_v3` covers every prime `2^246 <= p < 2^256`, with list floors 340,677,307 /
  583,726,648 / 745,667,915 / 853,449,478 and MCA floors 332,922,881 / 570,163,201 /
  731,119,617 / 839,385,089.

[Bracket theorem](../../../ArkLib/Research/ProximityGap/Frontier/SponsorRegimeBracketV4.lean)
· [Version 3](../../../ArkLib/Research/ProximityGap/Frontier/SponsorRegimeBracketV3.lean)
· [List floors](fourth-order-list-bounds.md) · [Rate-1/2 ceiling](sponsor-regime-ceilings.md)
· [Scoping and the assembly](surveys/2026-11-29-sponsor-regime-scoping.md)

Where the entries come from:
- **List floors:** order-three hidden-derivative interpolation (rank bound
  `ThirdOrderOriginBlocks.origin_rank`) on capped and truncated partition supports, with a tiered
  separant charge: along a separant chain only `floor(W/3)` stages pay the order-three price
  (`TieredSeparantLists`, `CappedPartitionSupport`, `ThirdOrderCappedLists`). Order four does
  not fit: one order-four stage of jet weight at least 4, 7, 10 or 17 (by rate) already costs
  more than `2^128` (`FourthOrderListObstruction`). Below `P_BLS`, order two at large
  multiplicity wins at most rates (`SecondOrderSponsorLists`).
- **MCA floors:** first-order squarefree certificates at rate 1/2
  (`ScaledSquarefreeSafety.uniform_security`) and stratified second-order certificates at the
  other rates (`StratifiedSecondOrderProduction`). Order three cannot fit the budget for MCA,
  because each stage costs a factor `(2k)^4`.
- **Rate-1/2 ceilings:** a signed one-anchor family on the 256-site quotient
  (`AnchoredHalfRateSponsorList`, an independent certificate of
  `CarbonListConstHalfBase256.rate_half_finite_failure`), and its MCA transfer through
  `SameDomainListMca.from_list`. For `p < 2^255` a two-anchor locator lift
  (`SponsorRegimeTwoAnchor`, `SponsorRegimeCeilings`) lowers both by 9 errors.
- **Other ceilings:** the reserved-fibre construction (`SmoothReservedListBoundary`,
  `SmoothReservedMcaBoundary`). Within anchored-locator constructions no lower ceiling exists at
  rates 1/8 and 1/16 and none was found at rate 1/4.

So the sponsor's first question ("is `delta*` greater than Johnson") has the proved answer
**yes** for both challenges at all four rates in this field range, and the kernel-checked answer
**no** for MCA at the benchmark prime `P1`. The second question ("how close to capacity") is
open: the windows have width 0.13 to 0.19.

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
| [P2 MCA 1/2](mca-uncovered.md) | [313,965,901; 380,283,563] | [310,289,902; 380,283,564] | both ends |
| [P2 MCA 1/4](mca-uncovered.md) | [535,815,532; 553,648,128] | [529,979,156; 553,648,129] | both ends |
| P2 MCA 1/8 | [671,088,640; 679,477,248] | same | none |
| P2 MCA 1/16 | 715,827,882 exact | same | none |
| P1 list 1/2 | [319,373,769; 500,520,279] | [314,491,700; 500,520,279] | lower end |
| P2 list 1/2 | [321,048,806; 502,025,926] | [314,491,713; 502,025,926] | lower end |
| P1 list 1/4 | [540,186,852; 771,728,657] | [536,870,914; 771,751,937] | both ends |
| P2 list 1/4 | [549,755,814; 771,741,384] | [536,870,914; 771,751,937] | both ends |
| P1 list 1/8 | [707,327,427; 920,649,729] | [694,116,763; 920,649,729] | lower end |
| P2 list 1/8 | [709,206,475; 921,814,814] | [694,116,790; 921,814,814] | lower end |
| P1 list 1/16 | [819,801,883; 989,855,734] | [805,306,371; 989,855,745] | both ends |
| P2 list 1/16 | [820,050,001; 989,855,741] | [805,306,403; 989,855,745] | both ends |

The written list upper ends depend on exact censuses run by in-tree C++ or Python programs;
the auditors reproduced their small controls but not every production run. The written list
lower ends use the differential-equation method of Section 5.1 with first integrals of small
degree. The auditors list three formalisation gaps: a multi-point resultant intersection bound,
the specialisation of tame covers, and the interleaved-to-scalar reduction. The last is already
in the library (`ReedSolomon.Lambda_interleaved_le_ratFunc`), and the resultant bound is
checked in multiplicity form. At rate 1/2, `HalfListKernelFloors` kernel-checks the
beyond-Johnson primary equations of both written chains. It reduces the written first-prime
floor 319,373,769 to one hypothesis, `HeavyGroupBound`: each heavy irreducible factor carries
at most 355,816,774 list words on `P1` (713,730,715 on `P2`). That is about 200 times weaker
than the written per-factor bound of 1,800,000. Four named inputs remain
([note](half-list-kernel-floors.md)).

Two of the open MCA cells now reduce to single algebraic quantities. On `P1` at rate 1/4,
`CarbonMCAP1QuarterCubicInterval` proves that on the window `[447,392,428; 459,815,893]` the
first failure is `447,392,428 + ceil((805,306,361 - S)/6)` whenever the maximal three-head root
score `S = max 2[r(P)+r(Q)+r(P-Q)] - 3 max(deg P, deg Q)` over coprime `P, Q` of degree at most
268,435,454 is at least 730,765,571 (`r` counts roots in the subgroup); a full split pencil
gives `S = 805,306,362`, and the best known pair, pulled back from 16 sites, gives `9n/16`.

On `P1` at rate 1/2, `P1HalfFourHeadAllocationIff` proves that on the first 17,605,043 counts
of the window failure is equivalent to a four-head allocation test. `P1HalfAllocationDefect`
turns every overrun into four polynomials of degree at most `2^29 - 2` whose values split
exactly `3+1` at nearly every site. Hence 268,435,457 is safe if `M_31 <= n - 11`, where `M_31`
is the largest number of sites with such a split; a written classification lowers the condition
to `M_31 <= n - 9`. The condition is sufficient, not necessary. At the next count the four-hole
case is exactly a pencil with four full fibres of degree `2^28 - 1`, in both directions
([note](p1-mca-half-four-word.md)).

On `P2` at rate 1/8, an overrun near the lower end must come from a planar quartet, three
collinear heads plus a transverse head, or four collinear heads plus a transverse head; the last
is excluded at the lower end. `SaturatedQuartetSixPencils` turns every quartet with no
collinear triple into six interlocking twisted two-full pencils on `mu_{2^30}`, with twists of
total degree at most 40 at 671,088,640 errors. `TransversePencilBenefit` bounds the
transverse family and excludes it at the lower end. An exact computation over `C` finds no
saturated planar quartet of degree 7 on `mu_64`; such a quartet would have given an attack at
most 675,282,945. The cell closes under five named statements on quartets and pencils
([note](p2-mca-eighth-window.md)).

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

**Update 2026-12-11.** The uniform list inequality below is false for shrinking gaps. The [volume construction](list-volume-obstruction.md) supplies smooth prime-field examples above every polynomial size cutoff. The historical programme below needs an additional restriction on the gap or a volume term. See the [current list bounds](grand-list-experiments.md).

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
distribution relations; both are coset structure. The split-pencil classification over `C`
(three disjoint full fibres of degree `d` exist iff `3d <= N` and the odd part of `d` is 1 or 3)
rests on exactly these two inputs. Three independent attempts to carry it to `F_p` (2026-11-28;
[identities](surveys/2026-11-28-transfer-identities.md),
[norms](surveys/2026-11-28-transfer-norms.md),
[point counting](surveys/2026-11-28-transfer-point-counting.md)) each end in a sharp
obstruction:

- *No characteristic-free route.* For `p > n` there are `F_p` pencils that are impossible over
  `C`, including the production shapes: `(n, d, p) = (64, 14, 193)` has `d = n/4 - 2` and
  `(32, 7, 193)` has `d = n/4 - 1` (certificates in `scripts/probes/transfer_identities/`).
  Every identity valid in all fields of characteristic 0 or above `n` holds for them, so any
  transfer must use the size of `p` quantitatively.
- *Norm size cannot do it.* Everything an unramified pencil forces lives at one prime of
  `Q(zeta_n)^+`. A norm certificate at `n = 2^30`, `p ~ 2^158` needs one small element in at
  least 3.4 million primes above `p`; the pencil supplies two. Even granting the
  characteristic-zero Galois input, norm size lifts only Newton relations of degree at most 5.
- *Point counting cannot do it.* Stepanov and Corvaja-Zannier bounds see only per-component
  ratios, which Kummer pullback preserves. Characteristic-zero pencils of degree exactly `n/4`
  realise the critical ratio, and exist at both named primes; the production degrees differ from
  `n/4` by `6/n` in that ratio. Sharpening the Corvaja-Zannier constant cannot help: a bound of
  the needed shape would require a constant below 27/32, while Kummer pullbacks of an explicit
  involution of `mu_8` force any valid constant to be at least 27/16.

Heuristically the transfer is very probably true: the expected number of accidental pencils
is about `exp(n H(theta)) p^{-(d-1)}` with `theta = d/n`, so accidents stop near
`p_crit = exp(H(theta)/theta)`, which is 256 at `theta = 1/4`, far below `2^158`. Its truth is a
counting phenomenon in `F_p` that no identity sees. An independent referee
([verdict](surveys/2026-11-28-transfer-wall-verdict.md)) confirmed all three obstructions and
added that no single-element size argument (AM-GM, Minkowski, lattice or ellipsoid methods) can
work for unramified pencils, by pigeonhole over about `2^{n/2}` candidate elements against
`p^2` residue classes. What remains logically open is an input that sees the 2-adic arithmetic
of `d` and the size of `p` at once. The problem has the form "no unexpected small relation
among about `n/4` reductions of cyclotomic integers modulo one fixed prime"; such statements
have been proved for a specific prime only inside the norm range, here order at most 128. The
production pencil questions are therefore best recorded as named open hypotheses, with
evidence the first-moment count `exp(-2.79 * 10^10)` and the in-tree classification up to
order 128 at both named primes.

A fourth attempt (2026-11-29, [report](surveys/2026-11-29-transfer-separating-inputs.md))
tested the referee's candidate separating inputs. All three fail, with proofs and computations:
- squaring `x -> x^2` leaves only a commutative-ring identity, kernel-checked as `heron`;
- the 2-adic valuations of (I1) reduce to the place-above-2 identity, which fails on almost
  every accident;
- `v_2(p - 1)` cancels from every residue condition because the fibres have equal size.

`TransferParityReduction` (kernel-checked) reduces both production pencil exclusions to parity
statements about a single locator ratio. These statements are a stronger sufficient hypothesis
than `H_q` and `H_h`, which are already equivalent to the corresponding safety statements in
tree, so no endpoint moves. New explicit non-pullback pencils at the production shape
`(32, 6, 1153)` refute "`p > n^C` implies the characteristic-zero classification" for every
`C <= 2.03`.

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

**Update 2026-12-17.** The [syndrome line comparison](pp26-lines.md)
rules out any fixed polynomial in length, list size and inverse gap
on arbitrary injective grids. At $k+1$ hits and every larger error
radius, the factor $n$ holds on smooth cosets and is sharp.
The same-radius question at more than $k+1$ hits on smooth grids
remains open.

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

## 8. Conjectured answers and the precise missing theorems

The attack side wins at every open benchmark cell. Two independent studies (2026-11-28)
predict that the true first failing counts are the **upper** endpoints of the table, and name
the single statements that would prove it. The list prediction has since failed at rate 1/8
(below). The [two rank drops](mca-two-rank-drops.md) also refute both
P2 MCA predictions at rates 1/2 and 1/4. The historical predictions
are retained below to make the one-error discrepancies visible.

**MCA** ([threshold law](surveys/2026-11-28-mca-threshold-law.md)). The November linear program
over head configurations (quotient coincidence partitions, foreign directions, locator
allowance) reproduced all five attacks then known. Under the hypothesis that over
`F_p` with `p > n^C` only pullbacks of configurations on `mu_8` or `mu_16` beat the generic
count, plus head extraction:

| Cell | Predicted first failure | Extremal configuration |
|---|---:|---|
| P1 MCA 1/2 | 313,174,699 | four collinear septic heads on `mu_16` |
| P1 MCA 1/4 | 480,946,859 | three collinear heads, `mu_16` cubic pencil pulled back |
| P2 MCA 1/2 | 380,283,564 (refuted) | six cyclic Lagrange cubics on `mu_8` (lowest confidence) |
| P2 MCA 1/4 | 553,648,129 (refuted) | planar cubic quartet on `mu_16` |
| P2 MCA 1/8 | 679,477,248 | three collinear heads plus one transverse head |

A closed-form conjecture (DHCL: a minimum over explicit head-family floor expressions) matches
every in-range exact MCA value in the tree (78 rows, 550,052 budget points), except one
small-characteristic octagon outside the transfer regime. The statement that would settle
three of the five cells (P1 1/4, P2 1/4, P2 1/8, modulo head-extraction windows) is the
**cubic benefit bound**: for at most four heads of row degree below `k` on `mu_n`, the
coincidence benefit is at most `3k/4`, attained only by the pulled-back `mu_16` cubic. In
characteristic 0 it holds on every quotient of at most 32 sites at rate 1/4 and at most 64 at
rate 1/8, where at the production degree the score bound reduces to a single open profile
`(14,13,13)`. Its uniform "score" form is false: maps with fibre profile `(5,5,4)` on `mu_32`
beat it, and their pullbacks do so on every larger grid. No abc, Mason–Stothers or Wronskian
argument can prove the bound, because those identities also hold over `F_p`, where the bound
fails. The one characteristic-zero input that works is the multiplicative independence of the
cyclotomic units `1 - zeta^t`, and it applies only when two fibres are full; there the problem
descends by parity lemmas proved in the report
([report](surveys/2026-11-29-cubic-benefit-char0.md)).

**Lists** ([structured profile](surveys/2026-11-28-structured-profile.md)). Conjecture E: the
first failing list count equals the optimum over anchored product centres at the crossing
quotient level `s* = 64, 64, 128, 128`, which the study evaluated as the then upper endpoints
500,520,279 / 502,025,926 / 771,728,657 / 771,741,384 / 920,811,049 / 921,826,181 / 989,855,734 /
989,855,741. **Its quarter- and eighth-rate integers are refuted.**
The [negative-doubling construction](new-quotient.md#the-two-named-prime-fields)
and the [six-anchor witness](quarter-six-anchors.md) give the two quarter-rate
ceilings 763,363,329 and 771,741,023 respectively. The sixteen-anchor congruence allocation of
`ListCongruenceEighthR16` (kernel-checked 2026-11-29: 17 full fibres of `mu_128`, sixteen reserved
anchor fibres, three weight families, a kernel-evaluated overlap bound) fails at 920,649,729
and 921,814,814 errors, below the predicted values. The structural part survives only with the
family enlarged to multi-anchor allocations at level `s*`, and the integers at the other rates
are best-known allocations of the smaller family, not certified optima. Exact small-quotient censuses support it: on
`mu_16` at rate 1/2 and agreement 9 the maximum list is 715, attained only by product-class
centres. The missing theorem is an **inverse theorem at gap `2/s*`**: an over-budget list is a
pullback of a quotient list with one reserved fibre and anchor sites (Step A of Section 7).

At the lowest agreement, `k+1`, the inverse theorem is proved in characteristic 0
([report](surveys/2026-11-29-list-inverse-theorem.md), Theorem R1). Codewords through a fixed
set of `e-2` error positions are the 2-cycles of one Möbius involution, and a non-dihedral
involution has at most five 2-cycles in `mu_{2^nu}` (proved for every `nu`; the sharp constant
three is computed through `n = 256`, also modulo `P1` and `P2`). Hence the product class is the
unique maximal list for `n >= 64` at rate 1/2 (1024, 8192 and 65536 at the lower rates). The
gap is sharp: the second-best list is `(1 - rho + o(1))` times the maximum, and any list above
`eps` times the maximum is a product class plus `O(log 1/eps)` anchors. Over `F_p` the same
holds for `p > 12^{n/2}`. At agreement `k+2` and above the extremal families are richer than
"product class plus anchors" (refuted at `n = 16`), and the missing ingredient is global: a
multiplicative or Galois argument showing that a centre with an exponentially large list is
invariant, up to `O(log)` exceptional fibres, under a rotation subgroup `mu_h` with `h <= r`.

**Sponsor regime.** The same structure predicts first failures near the reserved-fibre and
anchored attacks, i.e. near the upper ends of the bracket in Section 3. The lower ends are
limited by the hidden-derivative machinery itself. Order four cannot fit the budget, and even
without a budget the partition-support family reaches only about `0.324 n` at rate 1/2, against
the ceiling `0.4883 n`. Closing the windows needs a regular-stage list bound whose degree does
not grow like `(2kj)^r`, or a different list technique.

## 9. What this pass did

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

- Second and third integration batches (merged through #860 and the batch that follows it):
  the length-uniform two-head MCA threshold on every smooth dyadic domain of length at least
  `2^30`, kernel-checked second-prime MCA floors 309,812,501 and 529,407,001, a reduction of
  the first-prime quarter-rate cell to a three-head root score, the refutation of the draft
  polynomial MCA conjecture, and the consolidated sponsor-regime bracket of Section 3 with its
  new order-three list floors and signed one-anchor ceilings.
- Eight referee audits of all sixteen benchmark cells
  ([index](audits/README.md)): no mathematical error in any endpoint chain; documentation
  errors corrected; the per-cell table of Section 3.
- Reviewed and merged the open research PRs #851 to #857 (several with follow-up edits) and
  closed #858, whose target is superseded by a kernel-checked floor already on main.
- Research reports in [`surveys/`](surveys/): the MCA threshold law, the structured list
  profile, three transfer-wall attempts and the referee verdict, the cubic benefit bound in
  characteristic zero, and the list inverse theorem at agreement `k+1`.
