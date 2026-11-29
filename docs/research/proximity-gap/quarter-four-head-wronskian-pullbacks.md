# Four-Pencil Average Theorem and Arithmetic Certificates for 4-Head Collinear Attacks (`[469,762,049, 480,946,858]`)

## Summary

This note accompanies [`QuarterFourHeadWronskianPullbacks.lean`](../../../ArkLib/Research/ProximityGap/Frontier/QuarterFourHeadWronskianPullbacks.lean) and [`probe_quarter_four_head_wronskian.py`](../../../scripts/probes/probe_quarter_four_head_wronskian.py).

It extends the large-characteristic Wronskian GCD and Kummer-determinant bookkeeping of [`QuarterSplitWronskianSuborbits.lean`](../../../ArkLib/Research/ProximityGap/Frontier/QuarterSplitWronskianSuborbits.lean), [`QuarterIntervalWronskianPullbacks.lean`](../../../ArkLib/Research/ProximityGap/Frontier/QuarterIntervalWronskianPullbacks.lean) and the 4-head cross-ratio dichotomy ([`QuarterFourHeadCrossRatioBarrier.lean`](../../../ArkLib/Research/ProximityGap/Frontier/QuarterFourHeadCrossRatioBarrier.lean)) from 3-head pencils to 4-head collinear configurations on the quarter-rate interval `[469,762,049, 480,946,858]` at $n = 2^{30}$, for both constant-cross-ratio 4-fiber maps $\phi = U / V$ and arbitrary-cross-ratio 4-head configurations.

**Status in one paragraph.** The Lean module imports only Mathlib and never mentions a Reed–Solomon code, an MCA event or `epsMCA`. It kernel-checks (i) two genuine standalone lemmas (a polynomial gcd factorization over any field and an exact counting identity on any finite index set), and (ii) arithmetic implications of the form "if the stated Wronskian / adjunction / genus / Kummer-height inequalities hold for these integers and reals, then the stated numeric floor follows". The inequalities in (ii) are **hypotheses** of the Lean theorems; that a real 4-head attack over $\overline{\mathbb{F}}_p$ satisfies them is written mathematics (function-field pullback arguments in the companion notes), not Lean. Even granting those written steps, the conclusions are **necessary conditions** on a hypothetical attack (subdegree, genus, excess and inner-degree floors); no attack is excluded and no MCA safety statement at any radius follows from this module.

## Main Results

Each item is tagged **[Lean, unconditional]** (a kernel-checked theorem with no modelling hypotheses) or **[Lean arithmetic; hypotheses from written argument]**.

1. **Four-canonical-sub-pencils factorization over any field $K$ (`four_canonical_subpencils_factorization`) [Lean, unconditional]:**
   For nonzero $P, Q, R \in K[X]$ with $P \ne Q$, $P \ne R$ (four collinear heads $(0, P, Q, R)$, $D := \max \deg$), there exist a common factor $H \ne 0$, reduced $P_1, Q_1, R_1$, nonzero $g_0, g_1, g_2, g_3$ and coprime pairs $(U_i, V_i)$ with $P_1 = g_3 U_3 = g_2 U_2$, $Q_1 = g_3 V_3 = g_1 U_1$, $R_1 = g_2 V_2 = g_1 V_1$, $Q_1 - P_1 = g_0 U_0$, $R_1 - P_1 = g_0 V_0$, such that the four $g_i$ are **pairwise coprime** and $\max(\deg U_i, \deg V_i) + \deg g_i + \deg H \le D$. (In the proof $H = \gcd(P, Q, R)$ and the $g_i$ are the four triple-coincidence gcds; the coprimality comes from a three-term Bézout identity $a P_1 + b Q_1 + c R_1 = 1$.)

2. **Four-pencil site-count identity (`four_canonical_subpencils_pointwise`, `four_canonical_subpencils_site_sum`) [Lean, unconditional]:**
   For any $v : I \to \mathrm{Fin}\,4 \to F$ on a finite index set,
   $$\sum_{i=0}^3 W_i = 2 n_{211} + 4 n_{22} + 3 n_{31}, \qquad \sum_{i=0}^3 T_{31,i} = n_{31}.$$

3. **Four-pencil average theorem (`four_pencil_average_barriers`) [Lean arithmetic; hypotheses from written argument]:**
   Hypotheses on natural numbers: $W_i \le 3 m_i$, $\sum_i m_i + n_{31} + 4h \le 4 \cdot 268{,}435{,}454$ with $n_4 \le h$, $\sum_i W_i = 2 n_{211} + 4 n_{22} + 3 n_{31}$, and the overrun inequality $8(603{,}979{,}774 - j_4) + 1{,}073{,}741{,}825 \le 4 \cdot 2^{30} + n_{211} + n_{22} + 3 n_{31} + 4 n_4$ with $j_4 = e - 469{,}762{,}049 \le 11{,}184{,}809$. That an actual 4-head collinear overrun at $e$ errors produces integers satisfying these is the written modelling step. Conclusions:
   - Total missing roots across the 4 sub-pencils: $\sum_{i} (3 m_i - W_i) \le 6 + 16 j_4$ ($\le 6$ at `469,762,049`).
   - Total 3-head score: $\sum_{i} (2 W_i - 3 m_i) \ge 1{,}610{,}612{,}715 - 24 j_4$.
   - **Pigeonhole:** some sub-pencil has $2 W_i - 3 m_i \ge 335{,}544{,}325$ ($\approx \frac{5}{16} n$) throughout the interval; at $j_4 = 0$ some sub-pencil has $2 W_i - 3 m_i \ge 402{,}653{,}179$ ($\approx \frac{3}{8} n$) and some sub-pencil has $W_i - 2(3 m_i - W_i) \ge 402{,}653{,}177$.

4. **Constant-cross-ratio 4-fiber map $\phi = U/V$ at `469,762,049` (`const_cr_469M_*`, Wronskian $(4,3)$, $M=19$) [Lean arithmetic; hypotheses from written argument]:**
   - **Subdegree floor & rank:** from the hypothesized Wronskian inequality $536{,}870{,}904\,a \le \tfrac{7}{19} n a + 9\chi$ and adjunction bound $\chi \le 2a^2$: $a \ge 7{,}848{,}990$; and from the hypothesized orbit-count inequalities (`singleton ≤ 2`, `7,848,990 · nontrivial + singleton ≤ 134,217,727`): permutation rank $\le 19$.
   - **Divisor arithmetic (pure number theory, no hypotheses):** of the 8 divisors of $134{,}217{,}727 = 7 \cdot 73 \cdot 262657$ only $t = 19{,}173{,}961$ ($s=7$) and $t = 134{,}217{,}727$ satisfy $t - 1 \ge 7{,}848{,}990$; of the 16 divisors of $134{,}217{,}726 = 2 \cdot 3 \cdot 2731 \cdot 8191$ only $t \in \{22{,}369{,}621,\ 44{,}739{,}242,\ 67{,}108{,}863,\ 134{,}217{,}726\}$ ($s \in \{6, 3, 2, 1\}$) do.
   - **Genus & orbifold-excess numerics:** from the hypothesized Wronskian and weighted-variance inequalities, the pair-curve genus parameter satisfies $g(Y) \ge 87{,}789{,}411{,}477{,}551$ on all 8 surviving stages ($> 1.053 \times 10^{15}$ at $s = 1$, $n_4 = 0$) and the stage excess satisfies $E > 1.386$ at $s = 7$, $E > 1.081$ at $s = 6$, and $E_{\mathrm{full}} > 0.124223$ on all 8 surviving stages (the last via the further hypothesis $E \le s \cdot E_{\mathrm{full}}$ of `const_cr_469M_excluded_signatures`). Here "$g(Y)$" denotes the real quantity `(euler + 2) / 2` and "$E$" a real variable of the Lean statements; no curve, cover or genus is defined in the module. Separately, $1 - \tfrac12 - \tfrac13 - \tfrac1c < 0.124223$ for $c \le 23$, $1 - \tfrac12 - \tfrac14 - \tfrac1c < 0.124223$ for $c \le 7$, $1 - \tfrac13 - \tfrac13 - \tfrac1c < 0.124223$ for $c \le 4$, and $1 - \tfrac1{b_1} - \tfrac1{b_2} - \tfrac1{b_3} < 1.081$ always. Reading these as "the cover cannot have signature $(2,3,c)$, …" or "cannot be a 3-branch (Belyi / triangle) cover at $s \in \{6, 7\}$" uses the written identification of $E$ with the orbifold excess of an actual cover.

5. **General (arbitrary cross-ratio) 4-head numerics at `469,762,049` (`general_469M_best_subpencil_bounds`, Wronskian $(6,5)$, $M=41$) [Lean arithmetic; hypotheses from written argument]:**
   For the best sub-pencil from item 3, the hypothesized inequalities give $a \ge 2{,}864{,}403$, $g(Y) > 96{,}113{,}263{,}727{,}536$ and $E > 0.021571$.

6. **Inner-degree floors (`const_cr_non_dihedral_floor_480M`, `general_4head_non_dihedral_floor_469M`, `general_4head_non_dihedral_floor_480M`, with `kummer_extended_height_floors`, `const_cr_pair_count_floor`, `pair_count_wge3_sharp`) [Lean arithmetic; hypotheses from written argument]:**

| Configuration | Error bracket | Wronskian schedule (hypotheses) | Floor on $2^r w$ (read as $\deg T$) |
|---|---|---|---:|
| Constant-CR 4-head ($\phi = U/V$) | `[469,762,049, 480,946,858]` | `(5,5), (5,4), (5,3), (4,3)` | $\ge 4{,}135{,}562$ |
| General 4-head (arbitrary CR) | `469,762,049` | `(6,6), (6,5), (12,4)` | $\ge 2{,}097{,}152$ |
| General 4-head (arbitrary CR) | `[469,762,049, 480,946,858]` | `(8,7), (10,6)` | $\ge 524{,}288$ |

7. **Characteristic headroom (`characteristic_headroom_four_head`) [Lean, numeric]:** $16 n D < 2^{62}$, $2^{62} < p_1$ and $2^{62} < p_2$. That this headroom makes the Wronskian arguments valid directly in characteristic $p_1$, $p_2$ (no complex ratio transfer) is part of the written argument.

## Honesty Boundary

- **Kernel-checked:** all 16 public theorems compile against Mathlib-only imports with 0 `sorry`, 0 warnings, and `#print axioms` $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$.
- **Written, not Lean:** the passage from a rational cover over $\overline{\mathbb{F}}_p$ to the Wronskian, Kummer-determinant, adjunction and weighted-variance hypotheses uses the function-field pullback arguments in `quarter-split-suborbits.md`, `quarter-split-branch-orders.md`, and `quarter-interval-wronskian-pullbacks.md`; likewise the modelling of a 4-head overrun by the integer hypotheses of item 3.
- **Probe:** `probe_quarter_four_head_wronskian.py` re-checks the counting identity on all 256 patterns, the pairwise coprimality on 40 random triples over $\mathbb{F}_{101}$, and the subdegree, rank, divisor, excess and inner-degree numerics in exact rational arithmetic. It does not recompute the genus floors and, like the Lean module, tests no pencil, cover or MCA event.
- **Not claimed:** exclusion of 4-head collinear attacks, or any bound on `epsMCA` / `mcaDeltaStar`. The floors above constrain the shape of a hypothetical attack; they do not rule it out.
