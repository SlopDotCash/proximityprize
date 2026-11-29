# Piecewise-Chord Quartic Capacity at Half Rate: a Characteristic-`> 6,404` Bad-Scalar Cap and a 17.6M-Step First-Prime Four-Head Necessity Theorem

## Summary

At rate $1/2$ on length-$2^{30}$ Reed–Solomon codes (`n = 1,073,741,824`, `k = 536,870,912`,
`d = 536,870,911`), the kernel-checked unrestricted auxiliary method in
[HalfRateUnrestrictedJetBudget.lean](../../../ArkLib/Research/ProximityGap/Frontier/HalfRateUnrestrictedJetBudget.lean)
and [HalfRatePopulationCover.lean](../../../ArkLib/Research/ProximityGap/Frontier/HalfRatePopulationCover.lean)
used a **single** discrete tangent chord `r \in \{b - 1, b\}` across the entire weight range
`w \in [b d, 3 t - 1]` for each nonlinear value degree `b \in \{2, 3, 4\}`. For `b = 4`, applying
the `r \in \{3, 4\}` chord down to `w = 4 d` hits the asymptotic ceiling
`(5/19) n = 282,563,637.89`, so that method stopped at `282,513,456` errors
(`HalfRatePopulationCover.family_cap`, `second_prime_floor`), while the kernel-checked first-prime
four-head reduction in
[HalfSuccessorFourHeadCover.lean](../../../ArkLib/Research/ProximityGap/Frontier/HalfSuccessorFourHeadCover.lean)
and [HalfSuccessorPuncturedList.lean](../../../ArkLib/Research/ProximityGap/Frontier/HalfSuccessorPuncturedList.lean)
covered only the single successor step `e = 268,435,457`.

[CarbonMCAP1HalfQuarticInterval.lean](../../../ArkLib/Research/ProximityGap/Frontier/CarbonMCAP1HalfQuarticInterval.lean)
introduces **piecewise-chord weight splitting** at a unified triple-jet quartic surface
(`s_{\mathrm{surf}} = 800`, `v_{\mathrm{surf}} = 4`, `r_{\mathrm{surf}} = 3`, `p > 6,404`) at
`e_0 = 286,040,499` (`t_0 = 787,701,325`). Two groups of kernel-checked results follow from one
shared surface and nonlinear population bound (integer constants are re-derived in
[probe_carbon_mcap1_half_quartic_interval.py](../../../scripts/probes/probe_carbon_mcap1_half_quartic_interval.py)):

1. **Bad-scalar cap in every characteristic above `6,404` (`quartic_family_cap`,
   `quartic_eps_bound`, `second_prime_floor_upgrade`)**: on every injective length-`2^{30}` domain
   over every finite field of characteristic `p > 6,404`, every received pair at up to
   `286,040,499` errors has at most `1,144,162,000` bad scalars, i.e.
   `\varepsilon_{\mathrm{MCA}}(286,040,499 / 2^{30}) \le 1,144,162,000 / |F|`. Specialized to
   `ZMod PrizeShapePrimeP30Second.P` this gives `286,040,500 / 2^{30} \le \delta^*_{\mathrm{MCA}}`
   at every positive interleaving width, `+3,527,043` Hamming errors above
   `HalfRatePopulationCover.second_prime_floor`.

   **This is not the best kernel-checked second-prime half-rate floor.**
   `SecondPrimeRatesAssembly.second_prime_three_rates` (conditional on
   `NonlinearComponentCap logDerivPrice`) applied to the unconditional
   `LogarithmicComponentCap.logarithmic_component_cap`, both already on `main`, gives
   `306,780,001 / 2^{30} \le \delta^*_{\mathrm{MCA}}` for the same code. What this module adds on
   that side is generality in the characteristic and a smaller count: the logarithmic-cap route
   needs `\mathrm{char}\,F > 36 (14 \cdot 766,961,824 - 1) = 386,548,759,260` and bounds the count
   by `2^{31}`, whereas `quartic_family_cap` needs only `p > 6,404` and bounds it by
   `1,144,162,000` (at the smaller error count). The written second-prime safety through
   `313,250,000` errors (lower endpoint `313,250,001` in the `full-prize-review.md` table) and the
   cyclic-cubic witness at `380,283,564` in `SecondPrimeCyclicCubics.lean` are unchanged.
2. **First-prime half-rate four-head necessity across 17,605,043 error counts
   (`four_collinear_cover_interval`, `four_head_coincidence_score_bound`,
   `four_head_min_reduced_degree`)**: for every error count `e \le 286,040,499` (the counts inside
   the open first-prime bracket are `e = 268,435,457 + j`, `0 \le j \le 17,605,042`),
   on every injective length-`2^{30}` domain in characteristic `p > 6,404`, any over-budget
   bad-scalar family (`|G| > 2^{30}`) is covered with zero scalar exceptions by **four** distinct
   collinear affine heads of core size `\ge t - 1` and nonconstant primitive direction
   (`s_{\mathrm{dir}} \ge 1`), and yields a punctured four-word list of agreement `\ge t - 1`.
   Dividing the factor tuple `(0, P_1, P_2, P_3)` by `G_0 = \gcd(P_1, P_2, P_3)` yields four
   distinct reduced polynomials `(0, P'_1, P'_2, P'_3)` with no common root on the domain,
   satisfying

   $$|G| + 12(t - 1) + 8 m' + 8 s_{\mathrm{dir}}
     \le 4n + 8d + 3 \sum_{x \in I} \mathrm{fiberExcess}(P', x),$$

   where `m' = \max_i \deg P'_i \le d - s_{\mathrm{dir}}` and `\mathrm{fiberExcess}(P', x) \in \{0, 1, 2\}`
   is the largest fiber multiplicity minus `1` at `\mathrm{dom}(x)`. With
   `\sum_x \mathrm{fiberExcess} \le 6 m'` this gives `2,147,483,621 - 12 j \le 10 m'`, hence
   `m' \ge 193,622,312` throughout the interval (`m' \ge 214,748,363` at `e = 268,435,457`). The
   same count actually gives the constant `2,147,483,641`; the Lean statement records the slightly
   weaker `2,147,483,621`.

   These are **necessary conditions only**: they do not decide whether an over-budget family
   exists at any of these counts, and no converse (construction from a four-tuple) is proved here.
   The written reduction in [four-head-partition-allocation.md](four-head-partition-allocation.md)
   covers the longer interval `268,435,457 \le e \le 286,331,153` and states an equivalence with
   an explicit 15-partition allocation test (its sufficiency direction is kernel-checked in
   `FourHeadPartitionAllocation.realize`; its necessity direction uses a written geometric
   bridge). The present module kernel-checks the four-head cover (necessity) on the first
   `17,605,043` of those `17,895,697` counts; it does not formalize the allocation test.

## Taxicab-CRT Denominator-Free Piecewise Chords

The discrete site-order cost `\binom{\mu - r + 1}{2}` is concave with respect to the reverse-Hessian
site charge `c(r) = r(3r - 2)`, whose consecutive differences at `r_0 \in \{1, 2, 3\}` are
`6 r_0 + 1 \in \{7, 13, 19\}`. Choosing `\mu = 288`, for which

$$6\mu + 1 = 1{,}729 = 7 \times 13 \times 19,$$

we obtain `\mu \equiv 1 \pmod 7`, `\mu \equiv 2 \pmod{13}`, and `\mu \equiv 3 \pmod{19}`
simultaneously. Consequently **all three** consecutive tangent chords have exact integer
coefficients with denominator `1` over `0 \le r \le 4`:

- `r_0 = 1`: `\binom{289}{2}(s + 1) \le \binom{289 - r}{2} B + m\binom{289}{2} + B(41\,c(r) + 247)`,
- `r_0 = 2`: `\binom{289}{2}(s + 1) \le \binom{289 - r}{2} B + m\binom{289}{2} + B(22\,c(r) + 399)`,
- `r_0 = 3`: `\binom{289}{2}(s + 1) \le \binom{289 - r}{2} B + m\binom{289}{2} + B(15\,c(r) + 546)`.

At `s = 245,000,000`, `m = 800`, `J = 422` (`N = 423`), splitting the quartic weight window
`[4d, 3 t_0 - 1]` at `w_{\mathrm{mid}} = 2,195,998,218` certifies positive surplus using `r_0 = 2`
on `[4d, w_{\mathrm{mid}}]` and `r_0 = 3` on `[w_{\mathrm{mid}}, 3 t_0 - 1]`, while `b = 2` uses
`r_0 = 1` and `b = 3` uses `r_0 = 2`. Every nonlinear irreducible factor then carries at most
`b \cdot 245,168,378` bad scalars (`quartic_nonlinear_population`).

## Verification Status

- **Kernel-checked**: every theorem named above (zero `sorry`; `propext`, `Classical.choice`,
  `Quot.sound` only). The statements are about the repository's `epsMCA`, `mcaDeltaStar`,
  `ReedSolomon.code` and `BadScalarRichPointFamily` definitions.
- **Second prime, half rate**: the kernel-checked first-failure lower bound available from `main`
  is `306,780,001` (logarithmic-cap assembly, see item 1); this module's own floor is
  `286,040,500`. The written lower bound `313,250,001` and the kernel-checked failure at
  `380,283,564` are unchanged.
- **First prime, half rate**: the first-failure bracket `[268,435,457, 313,174,699]` is
  unchanged. Safety at `268,435,457` is still equivalent to the absence of a punctured four-word
  list (`HalfSuccessorListEquivalence.first_prime_iff`); this module adds kernel-checked necessary
  structure for a failure anywhere in `[268,435,457, 286,040,499]`.
- **Probe**: the delivered probe asserted `1,936,223,117` and `2,147,483,621` as exact values of
  the count in item 2 and failed; it was corrected to check the exact values `1,936,223,137` and
  `2,147,483,641` together with the weaker constants used in Lean, and to use the actual second
  prime `2^{30}(2^{129} + 13) + 1`.
