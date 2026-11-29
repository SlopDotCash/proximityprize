# Kernel-Checked Cubic-Jet Reduction Across 12,423,466 First-Prime Quarter-Rate Steps

## Summary

Prior to this note, the kernel-checked failure characterization for first-prime rate-$1/4$
Reed–Solomon mutual correlated agreement (`n = 2^{30} = 1,073,741,824`, `k = 2^{28} = 268,435,456`,
`d = 268,435,455`, budget `B = \lfloor p_1 / 2^{128} \rfloor = 2^{30}`) covered only the **single**
successor step `e = 447,392,428` (`j = 0`) in
[QuarterSuccessorSplitCriterion.lean](../../../ArkLib/Research/ProximityGap/Frontier/QuarterSuccessorSplitCriterion.lean).
The interval statements across `[447,392,428, 480,946,858]` in
[quarter-collinear-interval.md](quarter-collinear-interval.md) and
[quarter-three-head-root-score.md](quarter-three-head-root-score.md) already assert the
split-pencil and root-score equivalences proved here (on the longer interval), but their necessity
direction relies on a written normalized-surface variance estimate; Lean only checked its
numerical certificates (`QuarterCollinearInterval.quartic_variance`).

[CarbonMCAP1QuarterCubicInterval.lean](../../../ArkLib/Research/ProximityGap/Frontier/CarbonMCAP1QuarterCubicInterval.lean)
replaces that written step by a kernel-checked argument on the first **12,423,466** of those
`33,554,431` consecutive Hamming error counts

$$e = 447{,}392{,}428 + j, \qquad 0 \le j \le 12{,}423{,}465 \quad (447{,}392{,}428 \le e \le 459{,}815{,}893),$$

using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). On the remaining
counts `459,815,894 \le e \le 480,946,858` the equivalences are still written-only. The result is
an equivalence between the operational threshold and a polynomial root-count condition; it does
not decide that condition and does not move either endpoint of the first-prime quarter-rate
bracket `[447,392,428, 480,946,859]`. All integer inequalities are independently re-derived in
[probe_carbon_mcap1_quarter_cubic_interval.py](../../../scripts/probes/probe_carbon_mcap1_quarter_cubic_interval.py).

## Mechanism

### 1. Uniform scalar-regular double-jet cubic at `t_0 = 613,925,931`

Every witness at agreement `t = n - e \ge 613,925,931` is automatically `t_0`-rich for
`t_0 = 613,925,931`. Interpolating mixed Hasse jets of order `r_{\mathrm{surf}} = 2`, value degree
`v_{\mathrm{surf}} = 3`, scalar/value degree `m = 58`, and coordinate-weight cutoff
`2 t_0 = 1,227,851,862` (`HalfSuccessorJetInterpolation.exists_surface`) gives

$$\text{columns} - \text{rows} = 191{,}137{,}873{,}560 - 188{,}978{,}561{,}024 = 2{,}159{,}312{,}536 > 0.$$

Stripping value-independent content via `ScalarRegularJetSurface.rich_on_primitive` produces a
value-primitive surface `P = Q.\mathrm{primPart}` of value degree `\le 3` vanishing on **every**
`t_0`-rich section with **zero** scalar exceptions (`E = \emptyset`).

### 2. Denominator-free tangent chord for `UnrestrictedSectionPopulation`

Rather than invoking the written variance inequality, we bound nonlinear irreducible components
`f \mid P` (`b = \deg_Y f \in \{2, 3\}`, `\mathrm{TotalDegreeLe}\;f\;58`,
`\mathrm{weight}_d(f) \le 2 t_0 - 1`) through the kernel-checked reverse-Hessian charge theorem
`UnrestrictedSectionPopulation.charge_or_singleton` (`p > 468`) and auxiliary jet capacity
`UnrestrictedSectionPopulation.population_of_capacity`.

Setting `\mu = 253`, `s = 30,000,000`, and `J = 578` (`N = 579`), the congruence
`\mu \equiv 1 \pmod{7}` makes the discrete tangent chord through site orders `r \in \{1, 2\}`
exact over `\mathbb{Z}` with denominator `1`:

$$(s + 1)\binom{\mu + 1}{2} \le \binom{\mu - r + 1}{2}(s + 1 - m) + m\binom{\mu + 1}{2}
  + (s + 1 - m)\bigl(36\,r(3r - 2) + 217\bigr) \qquad (0 \le r \le 3).$$

Discrete convexity (`HalfRateUnrestrictedJetBudget.capacity_chord`) certifies positive dimension
surplus across `w \in [b d, 2 t_0 - 1]` for both `b = 2` and `b = 3`, capping every nonlinear
component at `b \cdot s + J(m - b) \le 90,031,790` bad scalars (`cubic_nonlinear_population`).

Meanwhile, any value-linear factor (`b = 1`) carrying at least `636` witnesses determines a single
base-field affine secant (`cubic_linear_secant`, via `TerminalLinearComponent` at `q = 578`,
`m_{\mathrm{lin}} = 57`). Since `2(e + 1) + 90,031,790 \le 1,009,663,578 < 2^{30}`, any received
stack with `|G| > 2^{30}` forces **exactly three** distinct collinear rich affine heads covering
`100\%` of `G`, each with core size `\ge t - 1` and nonconstant primitive direction
(`three_collinear_cover_interval`).

### 3. Exact gcd-reduced root-score equivalence & translated split-pencil law

Factoring the three collinear heads by their primitive direction `(A_0, R_0)` (`s_{\mathrm{dir}} \ge 1`)
 gives `b - a = (A_0, R_0) P` and `c - a = (A_0, R_0) Q`. Dividing out `G_0 = \gcd(P, Q)` yields
coprime nonzero `P', Q'` (`P' \ne Q'`, `\deg P', \deg Q' \le 268,435,454`) satisfying a pair of
subtraction-free pointwise site inequalities:

1. Every site in `U \cap Z(G_0)` supplies **zero** fresh agreements (all three heads coincide there),
   and every site in `U^c \cap Z(G_0)` supplies at most **one** fresh scalar rather than three:
   `|G| + |U \cap Z(G_0)| + 2|U^c \cap Z(G_0)| \le |U| + 3|U^c|`.
2. Pairwise core intersections outside `Z(G_0)` inject into the disjoint domain root sets of
   `P'`, `Q'`, and `P' - Q'`.

Combining these yields the exact master bound (`three_head_root_score_bound`):

$$|G| + 6(t - 1) + 3\max(\deg P', \deg Q') + 3 s_{\mathrm{dir}}
  \le 3n + 3d + 2\bigl(r(P') + r(Q') + r(P' - Q')\bigr).$$

For the converse (`mass_ge_of_hasRootScore`), padding `(P', Q')` by a degree-`(268,435,454 - m')`
product `\prod_{y \in T_r} (X - \mathrm{dom}(y))` over unused coordinates converts unused polynomial
degree into `268,435,454 - m'` triple-coincidence sites in
[ThreeHeadRootScore.lean](../../../ArkLib/Research/ProximityGap/Frontier/ThreeHeadRootScore.lean),
matching the necessary condition to the single integer across every `j \le 12,423,465`. The two
general statements hold for every finite field `F` of characteristic `p > 468` with
`(2^{30} + 2 + 6j)^2 < |F|`, every injective length-`2^{30}` domain, every positive interleaving
width, and `\varepsilon_{\mathrm{MCA}}` evaluated at radius `(447,392,428 + j)/2^{30}`:

- **`translated_splitPencil_iff`**: across `0 \le j \le 12,423,465`,
  `(2^{30} + 6j)/|F| < \varepsilon_{\mathrm{MCA}} \iff \mathrm{splitPencil}(\mathrm{dom})`, with
  exact value `(2^{30} + 2 + 6j)/|F|` when `\mathrm{splitPencil}(\mathrm{dom})` holds, and
  `\varepsilon_{\mathrm{MCA}} \le (2^{30} + 2 + 6j)/|F|` in all cases.
- **`over_budget_iff_hasRootScore`**: across `0 \le j \le 12,423,465`,
  `2^{30}/|F| < \varepsilon_{\mathrm{MCA}} \iff \mathrm{HasQuarterRootScore}\;\mathrm{dom}\;(805,306,361 - 6j)`,
  where `HasQuarterRootScore dom S` asks for coprime nonzero `P \ne Q` of degree
  `\le 268,435,454` with `3\max(\deg P, \deg Q) + S \le 2\,(r(P) + r(Q) + r(P - Q))` and `r`
  counts roots on the domain.
- **`firstPrime_mcaDeltaStar_ge_iff`**: on the first designated prime `P = 2^{30}(2^{128} + 192) + 1`
  and canonical evaluation code `evalCode g (2^{30}) (2^{28} - 1)` at every positive interleaving
  width, `(447,392,429 + j)/2^{30} \le \delta^*_{\mathrm{MCA}} \iff \neg\,\mathrm{HasQuarterRootScore}\;\mathrm{canonicalDomain}\;(805,306,361 - 6j)`.

## Verification Status

- **Kernel-checked equivalences** (zero `sorry`, zero custom axioms): the three-head and
  root-score characterization, previously kernel-checked at the single error count `447,392,428`,
  now holds in Lean on the `12,423,466` consecutive error counts `[447,392,428, 459,815,893]`.
  The statements are about the repository's `epsMCA` / `mcaDeltaStar` on `ReedSolomon.code`.
- **Still open**: whether `HasQuarterRootScore canonicalDomain S` holds for any
  `730,765,571 \le S \le 805,306,361` (the written bounds on the maximal score are
  `603,979,776 \le S_{\max} \le 805,306,362`). Lifting the first-prime quarter-rate floor past
  `447,392,428 / 2^{30}` still requires refuting `splitPencil canonicalDomain` (equivalently
  `HasQuarterRootScore canonicalDomain 805306361`) on `\mu_{2^{30}} \subset \mathbb{F}_{p_1}`.
