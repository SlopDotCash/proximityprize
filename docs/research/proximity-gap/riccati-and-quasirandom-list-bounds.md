# Riccati solution lists and second-moment structure of lists just past Johnson

This note records two Lean modules. Both compile without `sorry` or custom axioms, and every `#print axioms` report is limited to `propext`, `Classical.choice`, `Quot.sound`.

**Scope. Neither module bounds the list size of a Reed–Solomon code, and neither changes any entry of the benchmark table.**

- The first module bounds a list *under the hypothesis* that all of its members solve one common Riccati differential equation. No Lean theorem shows that the codewords in a Hamming ball satisfy such an equation. That hypothesis carries the content. Any three distinct polynomials solve some common Riccati equation, so the hypothesis restricts the list only from its fourth member on.
- The second module is about abstract set systems with bounded pairwise intersections. It describes what a hypothetical family larger than the budget would have to look like. It does not prove that such a family is impossible, and it is not connected in Lean to `ReedSolomon.code`, to agreement sets, or to interleaving.

`scripts/probes/probe_riccati_and_quasirandom.py` recomputes the integer and rational arithmetic of the tables below in exact arithmetic. It does not test the theorems.

## 1. Lists of solutions of one Riccati equation

**Lean module:** [`RiccatiCrossRatioListCap.lean`](../../../ArkLib/Research/ProximityGap/Frontier/RiccatiCrossRatioListCap.lean)

This is the degree-two companion of `DrdosDiscriminantBarrier.wronskian_linear_ode_list_cap`, which treats the linear equation $A P' + B_1 P + B_0 = 0$. Here the equation is

$$A(X)\,P'(X) + B_2(X)\,P(X)^2 + B_1(X)\,P(X) + B_0(X) = 0, \qquad A \ne 0.$$

1. **Wronskian identity (`riccati_cross_ratio_wronskian_zero`).** Over any commutative ring, if $P_1,\dots,P_4$ solve the equation, then with $N = (P_4-P_1)(P_3-P_2)$ and $D = (P_4-P_2)(P_3-P_1)$ one has $A\,(N'D - ND') = 0$.
2. **Constant cross-ratio (`riccati_cross_ratio_const`).** Over a field $K$ with $\operatorname{char} K = 0$ or $\operatorname{char} K > 2d$, for solutions of degree at most $d$ with $P_3 \ne P_1$ and $P \ne P_2$ there is a constant $c \in K$ with $(P-P_1)(P_3-P_2) = c\,(P-P_2)(P_3-P_1)$.
3. **List cap (`riccati_fiber_le_one_off_collisions`, `riccati_ode_list_cap`, `riccati_ode_list_card_le`).** Let $\mathrm{dom} : I \hookrightarrow K$ be any injective domain, $y : I \to K$ any word, and $S$ a finite set of polynomials of degree at most $d$ that all solve the same Riccati equation and each agree with $y$ on at least $t$ sites. If $3d < t$, then

$$|S|\,(t - 3d) \le |I| - 3d, \qquad\text{so}\qquad |S| \le \left\lfloor \frac{|I| - 3d}{t - 3d} \right\rfloor .$$

   The proof fixes three members $P_1,P_2,P_3$ of $S$. Outside the at most $3d$ sites where two of them agree, at most one member of $S$ takes the value $y_i$, and a double count finishes.

The condition $3d < t$ lies beyond the Johnson agreement $\sqrt{nd}$ only when $9d < n$. Among the four prize rates this happens only at rate $1/16$. At rates $1/2$, $1/4$ and $1/8$ the hypothesis $3d < t$ already places $t$ inside the Johnson range.

**Rate $1/16$ instances (`production_sixteenth_riccati_cap`, `production_sixteenth_riccati_table`, `first_prime_sixteenth_riccati_J1`, `second_prime_sixteenth_riccati_J1`).** Take $|I| = 2^{30}$ and $d = 2^{26}-1 = 67{,}108{,}863$, so $3d = 201{,}326{,}589$, over a field of characteristic $0$ or greater than $134{,}217{,}726$. The general theorem and the arithmetic table give the following caps for a list whose members all solve one Riccati equation. The two named theorems instantiate the first row over $\mathbb F_{p_1}$ and $\mathbb F_{p_2}$.

| Errors $e$ | Offset past Johnson | Agreements $t$ | Cap on a list of solutions of one Riccati equation |
| ---: | ---: | ---: | ---: |
| `805,306,371` | first count past Johnson | `268,435,453` | `13` |
| `815,306,371` | `+10,000,000` | `258,435,453` | `15` |
| `825,306,371` | `+20,000,000` | `248,435,453` | `18` |
| `850,306,371` | `+45,000,000` | `223,435,453` | `39` |
| `872,415,231` | `+67,108,860` ($t = 3d+4$) | `201,326,593` | `218,103,808` |

**What would make this useful.** A list bound follows only after showing that every list at the radius in question is covered by a controlled number of such solution sets. That interpolation step is not done here.

**Relation to the written proofs.** In the repository's written Darboux-cofactor arguments a Riccati equation does arise, as the case without a moving branch value ([`quarter-list-darboux-cofactors.md`](quarter-list-darboux-cofactors.md), [`half-list-second-darboux.md`](half-list-second-darboux.md)). The count used there is sharper than the one proved here: after normalizing by three solutions, each received value has at most one hit or at least $M-1$ hits, so the total number of hits of $M$ solutions is at most $n + M(M-1)d/(M-2)$. If each solution has $t$ hits this forces $t \le n/M + d(M-1)/(M-2)$, so with $M > n > d+2$ a Riccati list of $M$ members is impossible once $t \ge d+2$. The cap in this module needs $t > 3d$. The present theorems are a kernel-checked weaker version of that step. The constant-cross-ratio identity is also on main as `QuarticHarmonicInvariants.riccati_cross_ratio_deriv`, stated for a derivation on a differential field.

## 2. Second-moment structure of set systems with bounded intersections

**Lean module:** [`ListQuasirandomConcentration.lean`](../../../ArkLib/Research/ProximityGap/Frontier/ListQuasirandomConcentration.lean)

Let $I$ be a finite set with $|I| = n$ and let $S_1,\dots,S_m \subseteq I$ satisfy $|S_i \cap S_j| \le d$ for $i \ne j$. Agreement sets of distinct codewords of a code with minimum distance at least $n-d$ have this property. The module does not formalize that link.

1. **Variance of $r$-subset degrees (`r_subset_cooccurrence_variance_bound`, `r_subset_mean_sq_dev_le`, `outlier_r_subsets_card_le`).** Assume $|S_i| = t$ for every $i$ and $r \le n$. Write $\deg_r(A) = \#\{i : A \subseteq S_i\}$. Then

$$\sum_{A \in \binom{I}{r}} \left(\deg_r(A) - \frac{m\binom{t}{r}}{\binom{n}{r}}\right)^2 \le m\left(\binom{t}{r} - \binom{d}{r}\right) + m^2\left(\binom{d}{r} - \frac{\binom{t}{r}^2}{\binom{n}{r}}\right),$$

   with the Chebyshev consequence for the number of $r$-subsets that deviate by at least $\Delta$. This is the second-moment computation behind the Johnson bound, kept as an inequality for the variance.
2. **Blocks of exact size $t$ (`exact_agreement_excess_bound`, `exact_agreement_fraction_bound`).** Assume only $|S_i| \ge t$, and $n < 2mt$. With $E = \sum_i (|S_i| - t)$,

$$E^2 + (2mt - n)\,E \le m^2(nd - t^2) + mn(t-d), \qquad (m - \#\{i : |S_i| = t\})(2mt - n) \le m^2(nd - t^2) + mn(t-d).$$

3. **Numerical instances at $n = 2^{30}$.** Each row is a statement about a hypothetical family of $m = B+1$ blocks, one more than the budget $B$, at the first agreement count past Johnson. The mean-square deviation is the left side of item 1 divided by $\binom{n}{r}$; the table lists a bound on its square root.

| Rate, budget | $m$ | $t$ | $d$ | $r=1$ | $r=2$ | $r=3$ | Share of blocks with $\lvert S_i\rvert = t$ | Lean theorems |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| $1/8$, $B_1 = 2^{30}$ | $2^{30}+1$ | `379,625,061` | `134,217,727` | `17,558` | `8,779` | `5,223` | at least `59.39%` | `rate_eighth_B1_quasirandom_r1_r2_r3`, `rate_eighth_B1_exact_t_fraction` |
| $1/2$, $B_2 = 2^{31}$ | $2^{31}+1$ | `759,250,124` | `536,870,911` | `46,770` | `45,775` | `39,007` | at least `63.98%` | `rate_half_B2_quasirandom_r1_r2_r3`, `rate_half_B2_exact_t_fraction` |
| $1/2$, $B_1 = 2^{30}$ | $2^{30}+1$ | `759,250,124` | `536,870,911` | not stated | not stated | not stated | at least `56.66%` | `rate_half_B1_exact_t_fraction` |
| $1/4$, $B_2 = 2^{31}$ | $2^{31}+1$ | `536,870,910` | `268,435,455` | `69,512` | `47,768` | `28,964` | not stated | `rate_quarter_B2_quasirandom_r1_r2_r3` |
| $1/16$, $B_2 = 2^{31}$ | $2^{31}+1$ | `268,435,453` | `67,108,863` | `50,499` | `15,598` | `5,467` | not stated | `rate_sixteenth_B2_quasirandom_r1_r2_r3` |

   The three deviation columns assume blocks of size exactly $t$. The last column assumes blocks of size at least $t$.

**Reading.** Just past Johnson the second-moment slack is small, so a family larger than the budget would have nearly uniform $r$-subset degrees for $r \le 3$, and most of its blocks would have size exactly $t$. These are necessary conditions on a counterexample. Turning them into a list bound needs a separate argument that Reed–Solomon agreement sets cannot be this uniform. Sizes and pairwise intersections alone cannot supply it: [`QuarterSupportPackingBarrier.lean`](../../../ArkLib/Research/ProximityGap/Frontier/QuarterSupportPackingBarrier.lean) (`production_on`) constructs $2^{30}+1$ blocks of size `536,870,910` with pairwise intersections at most `268,435,455` on $2^{30}$ sites, which is the rate-$1/4$ family of the table with $m = B_1 + 1$ instead of $B_2 + 1$. The argument has to use more of the algebra of the code.

The same second moments, as the degree-one to degree-three Hahn inequalities, are already on main in [`CubicHahnJohnson.lean`](../../../ArkLib/Research/ProximityGap/Frontier/CubicHahnJohnson.lean), which turns them into list caps at these radii, for example at most `1,931,589,822` words at rate $1/8$ one error past Johnson. Each family size $m = B+1$ in the table is below the corresponding cap there, so those caps do not rule the families out and the statements here are not vacuous for that reason.
