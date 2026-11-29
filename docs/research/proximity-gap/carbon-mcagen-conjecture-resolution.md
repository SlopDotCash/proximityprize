# Refutation of the draft §4.5 MCA conjecture as formalized, and the `continuousMcaPrize` predicate

- **Lean module**: [`CarbonMCAGenConjectureResolution.lean`](../../../ArkLib/Research/ProximityGap/Frontier/CarbonMCAGenConjectureResolution.lean)

## 0. What this does and does not establish

The module name says "conjecture resolution". The conjecture meant is **only** the Lean proposition
`ProximityGap.GrandChallenges.mcaConjecture`. It is refuted. This is **not** a resolution of either
Proximity Prize grand challenge, and it pins none of the open benchmark integers.

- `mcaConjecture` encodes a *draft* statement of ABF26 §4.5 that sits inside an `\ignore{…}` block of
  the paper source and is not in the compiled paper (see the docstring in
  [`GrandChallenges.lean`](../../../ArkLib/Research/ProximityGap/GrandChallenges.lean)). It quantifies
  over **every** finite field, every injective domain, every $k>0$ and every radius $\delta<1-\rho$,
  with no lower bound on the field size and no lower bound on the slack $\eta=1-\rho-\delta$.
- Every counterexample in this module uses the single radius $\delta = 1-(k+1)/n$, where the slack
  is $\eta = 1/n$. There the conjectured right-hand side is polynomial in $n$ divided by $|F|$,
  while the number of bad scalars on one line is governed by the number $\binom{n}{k+1}$ of
  $(k+1)$-point supports. Nothing here refutes, or says anything about, a polynomial bound at
  constant slack $\eta$, at the Johnson radius, or at any radius relevant to the prize thresholds.
- The mathematical engine was already on `main` before this module:
  [`BoundaryFullMass.exists_all_bad`](../../../ArkLib/Research/ProximityGap/Frontier/BoundaryFullMass.lean)
  (with `mcaError_eq_one`) and
  [`BoundaryPairSeparation.partial_mass`](../../../ArkLib/Research/ProximityGap/Frontier/BoundaryPairSeparation.lean).
  The new content is the choice of parameters, the arithmetic showing the conjectured bound drops
  below the boundary mass, a prime-existence lemma, and the wiring into the named propositions.
- A consequence for the ledger: since `mcaConjecture` is false, every theorem on `main` that takes
  it as a hypothesis (the `…_of_mcaConjecture` and `…_of_ignoredSource_mcaConjecture` families in
  `GrandChallenges.lean` and `LatticeSpec.lean`) is vacuously true and carries no information. The
  description of `mcaConjecture` as an open prize statement in `GrandChallenges.lean` is out of date.

All twelve headline declarations print only the standard axioms `propext`, `Classical.choice`,
`Quot.sound`.

## 1. Statements

In [`GrandChallenges.lean`](../../../ArkLib/Research/ProximityGap/GrandChallenges.lean), `mcaConjecture`
asks for constants $(c_1, c_2, c_3) \in \mathbb{R}^3$ such that for every Reed–Solomon code
$\mathrm{RS}[F, L, k]$ ($n = |L|$, $q = |F|$, $\rho = k/n > 0$) and every $\delta < 1 - \rho$
($\eta = 1 - \rho - \delta > 0$),
$$\varepsilon_{\mathrm{mca}}(\mathrm{RS}[F, L, k], \delta) \le \frac{n^{c_1}}{q \cdot \rho^{c_2} \cdot \eta^{c_3}}.$$

[`MCAConjectureRefutation.lean`](../../../ArkLib/Research/ProximityGap/MCAConjectureRefutation.lean)
proved the implication `CS25BreakdownBelowConjectureBound → ¬ mcaConjecture` and left the
hypothesis as a named proposition. This module proves that proposition and four further groups of
statements.

1. **`cs25BreakdownBelowConjectureBound_holds`, `not_mcaConjecture`.** For every $(c_1,c_2,c_3)$
   there is a rate-$1/2$ code of dyadic length over a binary field $\mathbb{F}_{2^b}$ and the radius
   $\delta = 1-(k+1)/n$ with $1 \le \varepsilon_{\mathrm{ca}}$ and conjectured bound $<1$. Hence
   `¬ mcaConjecture`. Despite the name of the proposition, no part of the CS25 entropy-band
   breakdown theorem is formalized; the named residual
   `CodingTheory.cs25_rs_epsCA_breakdown_lower_residual` is untouched.
2. **`not_smoothPrimeMcaConjectureLargeDomain`, `not_smoothPrimeMcaConjectureAtRate`.** The
   proposition `SmoothPrimeMcaConjectureAtRateFrom j N₀` is *defined in this module*: it restricts
   the same inequality to prime fields, smooth domains of length $n \ge \max(N_0,16)$ and one of the
   four prize rates. It is refuted for every $j$ and $N_0$, again at $\delta = 1-(k+1)/n$, over a
   prime $p$ chosen larger than $\binom{m}{2}$ with $m = 2^{2rS+4S}+1$. The refutation therefore
   needs arbitrarily large fields as well as the slack $\eta = 1/n$.
3. **`johnson_regime_mca_poly_bound`, `johnson_regime_mca_conjecture_analogue`.** For
   $2 \le k \le n-1$ and $\delta \le 1-\sqrt{(k-1)/n}-\eta_J$ with $\eta_J>0$,
   $$\varepsilon_{\mathrm{mca}}(\mathrm{RS}[F, D, k], \delta) \le \frac{342\,n}{|F|\,\rho\,\eta_J^3} \le \frac{n^{10}}{|F|\,\rho\,\eta_J^3}$$
   over every finite field and injective domain. This is a closed-form corollary of the existing
   `ReedSolomon.mcaError_affineLine_johnson_le` and `johnsonExceptionCount_lt_closed`; it is the
   known Johnson-range bound in a simplified shape, not a new radius.
4. **`continuousMcaPrize_iff_choose_le`, `not_continuousMcaPrize_of_card_ge_132`,
   `continuousMcaPrize_smooth_le_128`, `bls_continuousMcaPrize_128`,
   `not_prime246_continuousMcaPrize_128`.** For $|F| < 2^{256}$ and $n \ge 16$,
   `continuousMcaPrize D` holds iff $\binom{n}{\lfloor \rho_j n\rfloor+1} \le \lfloor |F|/2^{128}\rfloor$
   for all four rates. It fails for every domain with $n \ge 132$, a smooth domain satisfying it has
   $n \le 128$, the BLS12-381 scalar field has a smooth 128-point domain satisfying it, and
   `FourRateListPrime246.domain` does not. Whether lengths $129$–$131$ are attainable on
   non-smooth domains is not decided here, so $132$ is a proved failure bound, not a proved sharp
   cutoff.

> **Scope of item 4.** [`Collapse.lean`](../../../ArkLib/Research/ProximityGap/Collapse.lean) shows that
> `continuousMcaPrize` is a defective encoding: it is equivalent to the radius-one statement
> $\varepsilon_{\mathrm{mca}}(C,1)\le 2^{-128}$ and does not express a threshold. Item 4 classifies
> that formal predicate only. The $n = 2^{30}$ lattice thresholds are treated in
> [`SmoothProductionMcaExecutable.lean`](../../../ArkLib/Research/ProximityGap/SmoothProductionMcaExecutable.lean)
> and [`FieldUniformMcaIntervals.lean`](../../../ArkLib/Research/ProximityGap/Frontier/FieldUniformMcaIntervals.lean).

---

## 2. Mathematical Proofs

### 2.1 Unconditional `CS25BreakdownBelowConjectureBound` and `¬ mcaConjecture`

Given $(c_1, c_2, c_3) \in \mathbb{R}^3$, set $S = \lceil |c_1| + |c_2| + |c_3| \rceil_+$, $M = 2S + 2$, $r = 4M + 4$, $b = Mr$, $n = 2^r$, $k = 2^{r-1}$, $F_C = \mathbb{F}_{2^b}$ (`GaloisField 2 b`), and $\delta = 1 - (k+1)/n < 1 - k/n$ ($\eta = 1/n$, $\rho = 1/2$).

1. **Dense minimal supports**: Since $2b = 2M(4M+4) \le 2^{4M+3} - 1 = k - 1 = \min(k+1, n-(k+1))$, `BoundaryFullMass.dense_of_bits` yields $(2^b - 1)^2 < \binom{n}{k+1}$.
2. **Full affine-line CA breakdown ($1 \le \varepsilon_{\mathrm{ca}}$)**: `BoundaryFullMass.exists_all_bad` furnishes $Q \in F_C[X]$ such that every $\gamma \in F_C$ triggers `mcaEvent` for $u = (Q \circ D, D^k)$ at radius $\delta$, so every point on the affine line $u_0 + \gamma u_1$ is $\delta$-close to $\mathrm{RS}[F_C, D, k]$. Meanwhile, $u$ is not jointly $\delta$-close to $\mathrm{RS}[F_C, D, k]$: joint agreement on $S$ ($|S| \ge k+1$) would give $\deg P < k$ agreeing with $X^k$ on $|S| \ge k+1$ distinct points, forcing $X^k - P$ (monic of degree $k$, hence nonzero) to have $\ge k+1$ roots. By `one_le_epsCA_of_line_covered`, $1 \le \varepsilon_{\mathrm{ca}}$.
3. **Conjecture bound $< 1$**: Since $c_i \le S$, $\rho = 1/2$, and $\eta = 1/n = 2^{-r}$, elementary `rpow` monotonicity bounds the conjecture RHS by $2^{2rS + S} / 2^b < 1$ since $2rS + S < (2S + 2)r = b$.

### 2.2 Smooth Prime-Field All-4-Rate Refutation

Fix any sponsor rate index $j \in \{0, 1, 2, 3\}$ ($\rho_j = 2^{-(j+1)} \ge 1/16$) and any length floor $N_0 \in \mathbb{N}$. Given $(c_1, c_2, c_3)$, set $S = \max(N_0, \lceil |c_1| + |c_2| + |c_3| \rceil_+)$, $r = 24S + 24$, $n = 2^r > r \ge N_0$, $k = n / 2^{j+1}$, $B_0 = 2^{2rS + 4S}$, and $m = B_0 + 1$.

1. **Support supply**: Since $2rS + 4S + 1 = 48S^2 + 52S + 1 \le 2^{24S + 20} = 2^{r-4}$, we have $m \le 2^{2^{r-4}} \le 2^{\min(k+1, n-k-1)} \le \binom{n}{k+1}$.
2. **Smooth prime construction**: Set $K = \max(2, \binom{m}{2})$, $M = K!$, $N = M^{2^{r-1}} + 1$, and let $p = \mathrm{minFac}(N)$. Every prime $\le K$ divides $M$, so $p > K \ge \binom{m}{2}$. In $\mathbb{Z}/p\mathbb{Z}$, $M^{2^{r-1}} \equiv -1 \not\equiv 1 \pmod p$ ($p > 2$) and $M^{2^r} \equiv 1 \pmod p$, so $\mathrm{ord}_p(M) = 2^r \mid p - 1$. By `SmoothPowerMcaDescent.exists_prime_domain`, $\mathbb{F}_p$ admits a smooth domain $D : \mathrm{Fin}\,n \hookrightarrow \mathbb{F}_p$.
3. **Pair separation vs. conjecture bound**: At $\delta = 1 - (k+1)/n$, `BoundaryPairSeparation.partial_mass` gives $\varepsilon_{\mathrm{mca}} \ge m/p = (B_0 + 1)/p$, whereas `mcaConjectureBound` is at most $(n^S \cdot 16^S \cdot n^S)/p = B_0/p < (B_0 + 1)/p$.
   *(Remark, not formalized in this module: `SmoothPowerMcaDescent.exists_smooth_base` transports the boundary mass of a base code of length $h$ to every smooth multiple $N = s h$ at the same radius, where the slack is $1/h$. This does not refute the conjecture at bounded $h$: the transported numerator is at most $\binom{h}{k+1}$, which the conjectured bound exceeds for every $N \ge h$ once $c_1$ is chosen large enough. The refutations above let the length itself grow with the constants.)*

### 2.3 Johnson-Regime Polynomial Counterpart

For $2 \le k \le n - 1$, $d = k - 1 \ge 1$, and $\delta \le 1 - \sqrt{d/n} - \eta$ ($\eta > 0$), note $\eta \le 1$, so $t = \max(\lceil \sqrt{d/n}/(2\eta)\rceil_+, 3) + 1/2 \le 4/\eta$ and $d/n \ge (k/n)/2$. Chaining `ReedSolomon.mcaError_affineLine_johnson_le` with `johnsonExceptionCount_lt_closed` yields
$$E_0 < \frac{8}{3} \frac{n t^3}{d/n} \le \frac{8}{3} \frac{n (64/\eta^3)}{\rho/2} = \frac{1024}{3} \frac{n}{\rho\,\eta^3} \le \frac{342\,n}{\rho\,\eta^3},$$
and since $342 \le 2^9 \le n^9$ for $n \ge 3$, $342\,n \le n^{10}$.
