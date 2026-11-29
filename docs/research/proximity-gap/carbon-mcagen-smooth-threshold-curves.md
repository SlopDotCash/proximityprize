# Further budget windows of the smooth-domain MCA threshold curve at $n = 2^{30}$

- **Lean module**: [`CarbonMCAGenSmoothThresholdCurves.lean`](../../../ArkLib/Research/ProximityGap/Frontier/CarbonMCAGenSmoothThresholdCurves.lean)

## 0. Scope

Write $B = \lfloor |F| / 2^{128} \rfloor$ for the integer budget and $e^*$ for the first failing error
count, so that $\delta^* = e^*/n$. This module extends the list of budget windows in which $e^*$ is
known exactly or bracketed at $n = 2^{30}$. It does not determine the curve.

- **Which fields.** Rows 1 to 6 of the table have $B < 2^{32}$, that is $|F| < 2^{160}$. Row 7 needs
  $B < m(n-k)$ with $m \le \min(k, n-k)$, so at $n = 2^{30}$ it stops below $B = 2^{58}$, that is
  $|F| < 2^{186}$. Nothing here concerns 256-bit fields at $n = 2^{30}$.
- **No benchmark integer moves.** The two designated primes have budgets $2^{30}$ and $2^{31}$. The
  rate-$1/2$ results stop at $B = 536{,}870{,}913 < 2^{30}$, so neither prime is reached at rate
  $1/2$. The rate-$1/16$ bridge $1{,}220{,}000{,}050 \le B \le 1{,}565{,}873{,}493$ contains neither
  budget; both were already covered by `SmoothTwoHeadProduction` and `SmoothCubicBudgetWindow`.
  The five open MCA integers of [`full-prize-review.md`](full-prize-review.md) are unchanged.
- **Where the exact values sit.** The spike law and the rate-$1/2$ plateau are statements at or
  below the unique-decoding radius $(n-k)/2$. The ceilings in rows 6 and 7 of the table are upper
  bounds on $\delta^*$ from explicit attacks, with no matching safety proof.
- **What is new.** The bad-scalar caps (`SharpApolarMCA.family_bound`, `rate_half_family`,
  `DegreeTenDeficitWindow.primitive_family_cap`), the attacks (`SpikeFloor`, `TwoHeadLinearBudget`,
  `SmoothCosetFourHeadMass`, `ExceptionalHeadLocatorMass`) and the reindexing and smooth-domain
  equivalences were already on `main`. The contribution is to combine them for arbitrary fields
  and domains at rate $1/2$, for all smooth fields in the rate-$1/16$ bridge, and for $q = 64$ in
  the four-head ceiling, and to extend the evaluator.

## 1. Overview

Prior to this module, the smooth-domain 128-bit MCA threshold curve $B = \lfloor |F| / 2^{128} \rfloor \mapsto e^*(n, k, B)$ at production length $n = 2^{30}$ (`SmoothProductionMcaExecutable.lean`, `SmoothTwoHeadProduction.lean`, `SmoothCubicBudgetWindow.lean`) had four major structural gaps:

1. **Rate $1/2$ ($k = 2^{29}$) omitted completely from `SmoothProductionMcaExecutable`**: `SharpApolarMCA` and `RateHalfApolarThreshold` were restricted to prime-field power domains $i \mapsto g^i$ over $\mathbb{Z}/p\mathbb{Z}$ and budgets $268{,}435{,}458 \le B \le 536{,}870{,}913$, while `ApolarAllFieldPlateau` required $n < 3a$ ($k < n/3$), excluding rate $1/2$ and all odd or intermediate dimensions $n/3 \le k \le n/2$.
2. **Prime-field-only gap between the two-head curve and the three-head cubic window at rate $1/16$ ($k = 2^{26}$)**: `SmoothTwoHeadProduction` stopped at $B = 1{,}297{,}438{,}039$ and `SmoothCubicBudgetWindow` started at $B = 1{,}565{,}873{,}494$, while `DegreeTenDeficitWindow` proved its bracket only for prime fields $\mathbb{Z}/p\mathbb{Z}$ and lacked a unified closed-form lower curve across the $268{,}435{,}454$-budget gap.
3. **Sub-$1/16$ three-head slope ($2 \le k < 2^{26}$) unwired in the production evaluator**: `DimensionThreeHeadWindow.smooth_classification` was not wired into `SmoothProductionMcaExecutable.knownCount`.
4. **Four-head ceiling above $B = 2n$ missing rate $1/16$ ($q = 64$) and restricted to explicit $c g^i$ cosets**: `SmoothCosetFourHeadMass` covered only $q \in \{16, 32\}$ (rates $1/4, 1/8$) on explicit parameterized domains `Fin (s * q)`.

[`CarbonMCAGenSmoothThresholdCurves.lean`](../../../ArkLib/Research/ProximityGap/Frontier/CarbonMCAGenSmoothThresholdCurves.lean) narrows each of the four gaps as listed below. Gap 1 is closed only for $B \le 536{,}870{,}913$, gap 2 by brackets and not by exact values, and gap 4 by upper bounds only. All sixteen printed axiom reports stay within `propext`, `Classical.choice`, `Quot.sound`.

| Regime ($n = 2^{30}$ unless noted) | Budget / Rate Range | Result in `CarbonMCAGenSmoothThresholdCurves` | Status |
|---|---|---|---|
| Universal spike ($1 \le k \le 2^{29}$, even or odd) | $0 \le B \le 268{,}435{,}455$ | Exact $e^* = B$ over **all** finite fields & **all** domains (`universal_spike_classification`) | **Exact** |
| Rate $1/2$ ($k = 2^{29}$) plateau | $268{,}435{,}458 \le B \le 536{,}870{,}913$ | Exact $e^* = 268{,}435{,}456$ ($\delta^* = 1/4$) over **all** fields (incl. char 2) & **all** domains (`rate_half_all_field_curve`) | **Exact** |
| Rate $1/2$ ($k = 2^{29}$) seam | $B \in \{268{,}435{,}456, 268{,}435{,}457\}$ | 1-step bracket $e^* \in \{268{,}435{,}455, 268{,}435{,}456\}$ over **all** fields & domains (`rate_half_seam_bracket`) | **1-step bracket** |
| Rate $1/16$ ($k = 2^{26}$) smooth bridge | $1{,}220{,}000{,}050 \le B \le 1{,}565{,}873{,}493$ | Closed-form `[bridgeLower B, min(671088640, ⌊B/2⌋)]` over **all** smooth fields (`smooth_rate_sixteenth_bridge_curve`); width $24$ up to $1{,}332{,}920{,}935$, width up to $10{,}576$ on $1{,}332{,}920{,}936 \le B \le 1{,}342{,}198{,}434$, then width $\lfloor 223{,}696{,}214/(B - 1{,}342{,}177{,}283)\rfloor$ falling from $10{,}575$ to $2$, and width $1$ (`{671088639, 671088640}`) on $1{,}454{,}025{,}385 \le B \le 1{,}565{,}873{,}493$ | **Bracket** |
| Extended smooth evaluator | The windows of `knownCount`, rows 1 and 2, and the three-head slope $2{,}013{,}265{,}923 \le B \le 2^{31}$ for $2 \le k \le 2^{26}$ with $3(n - \lfloor B/3\rfloor) \le n + 2k$ | `extendedKnownCount` + `extendedKnownCount_correct` against `RankReview.mcaAnswer`; returns `none` elsewhere | **Exact where defined** |
| Smooth 4-head ceiling ($q \in \{16, 32, 64\}$) | $1 \le B \le 4n + 7 - 28s$ (up to $3{,}825{,}205{,}255$ at rate $1/16$), length $sq \le 2^{62}$ | Lifted to arbitrary `[ReedSolomon.Smooth D]`; new $q = 64$ rate-$1/16$ bound $\delta^* \le 742{,}391{,}809/2^{30}$ on $B \le 2{,}327{,}838{,}727$ (`smooth_four_head_ceiling`, `production_rate_sixteenth_above_2n_plateau`). It is $12{,}582{,}911$ errors below the value $754{,}974{,}720$ of the generic $m = 4$ row; that comparison is arithmetic and not a Lean statement. For $B \le 2{,}227{,}175{,}427$ the $m = 3$ row, $\max(671{,}088{,}640, \lfloor B/3\rfloor)$, is at least as small. | **Upper bound only** |
| General $m$-head ceiling ($1 \le m \le \min(k, n - k)$), any length and injective domain | $B < m(n-k)$, $|F| \le 2^{256}$ | $\delta^* \le \max(\lceil \frac{(m-1)(n-k)}{m} \rceil, \lfloor B/m \rfloor)/n$ (`general_many_head_ceiling`), a repackaging of `ExceptionalHeadLocatorMass.over_budget_128` | **Upper bound only** |
| Non-Fermat dyadic $n = 2^{a(2m+3)} \ge 2^{30}$ | $n/16 \le k \le n/4$, smooth $\mathbb{F}_p$, tolerance $1/Q$ with $B = \lfloor p/Q\rfloor$ in the two-head window $2\,\mathrm{lowerErr} \le B \le 2(\mathrm{upperErr}+1)+1$ of `ThreeRatesTwoHeadCorollary` | Automatic $2n < p$ (`prime_smooth_char_gt_two_mul_of_odd_factor`) + exact $\lfloor B/2 \rfloor / n$ (`smooth_prime_two_head_nonfermat_dyadic`) | **Exact in that window** |

> **Honesty note**: Inside the rate-$1/16$ bridge $1{,}297{,}438{,}040 \le B \le 1{,}565{,}873{,}493$ and above $B = 2n$ ($B \ge 2{,}147{,}483{,}649$), our results establish certified two-sided brackets and upper ceilings respectively rather than single-integer exactness; similarly, at rate $1/4$ ($894{,}784{,}858 \le B$) and rate $1/8$ ($1{,}163{,}220{,}312 \le B$), closing the matching 3-head and 4-head safe-side interpolation caps remains open.

---

## 2. Key Mathematical Insights

### 2.1 Why Rate $1/2$ Holds Over Every Finite Field and Every Domain
In [`SharpApolarMCA.lean`](../../../ArkLib/Research/ProximityGap/Frontier/SharpApolarMCA.lean), `family_bound` (power $3$, $d = 2^{29}-1 = 536{,}870{,}911$) gives $\#\mathrm{bad} \le \max(e+1, 3(\lfloor e/(536{,}870{,}913 - 2e) \rfloor + 1))$ over *any* finite field and *any* injective domain of size $2^{30}$. For every $2 \le e \le 268{,}435{,}454$, $536{,}870{,}913 - 2e \ge 5$, so $3(\lfloor e/5 \rfloor + 1) \le e + 1$; at $e = 1$, `family_bound_power 2` gives $\max(2, 2) = 2$; at $e = 0$, `SpikeFloor` gives $1$. By dimension monotonicity (`DimensionRaiseMCA.eps_mono_dimension`), this exact $e+1$ cap holds for *all* $1 \le k \le 2^{29}$ (even or odd). At the plateau step $e = 2^{28}$, [`TwoHeadLinearBudget.lean`](../../../ArkLib/Research/ProximityGap/Frontier/TwoHeadLinearBudget.lean) (`errors`) requires only $2(e+1) \le n$, $n \le k + 2e$, and $k + e + 1 \le n$ — all satisfied at $k = 2^{29}, e = 2^{28}$ with zero field-characteristic or smoothness hypotheses!

### 2.2 Rate $1/16$ Smooth Four-Head Ceiling ($q = 64$) and Subgroup Equivalence
In [`SmoothCosetCubicSeed.lean`](../../../ArkLib/Research/ProximityGap/Frontier/SmoothCosetCubicSeed.lean), the cubic coincidence identity $(t-1)(t-w)(t-w^8) - w^2(t-w^2)(t-w^9)(t-w^{10}) = (1-w^2)(t-w^3)(t-w^5)(t-w^7)$ holds on *every* subgroup of order $q = 16r$ ($r \ge 1$), partitioning $\mathrm{Fin}\,q$ into buckets $(3, 3, 3, q-9)$. Instantiating $r = 4, q = 64$ ($s = 2^{24}$, $k = 4s = 2^{26}$, $n = 64s = 2^{30}$) yields the rate-$1/16$ four-head ceiling $(4n + 21s - (7C + 6))/|F|$ for $7s - 2 \le C \le \lfloor (79s - 6)/4 \rfloor$. Using Lagrange's theorem on $H \le F^\times$ together with [`SmoothDomainMcaEquivalence.lean`](../../../ArkLib/Research/ProximityGap/Frontier/SmoothDomainMcaEquivalence.lean), every abstract `[ReedSolomon.Smooth D]` inherits the identical MCA profile.
