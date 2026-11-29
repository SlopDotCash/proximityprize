# Cyclotomic Orbit-Class Dispersion, Depth-7 (`126871`) Orbit-Class Variance Equivalence, and Combinatorial Newton–Girard Recurrence

**Module:** `ArkLib/Research/ProximityGap/Frontier/CarbonBGKM5DepthSevenOrbitAndNewton.lean`  
**Probe / Style Audit:** `scripts/probes/probe_carbon_bgk_m5_orbit_newton.py`  
**Honesty Status:** Unconditional structural theorems + kernel-certified cyclotomic dispersion bounds (zero `sorry`, zero new `axiom`; standard `{propext, Classical.choice, Quot.sound}` only; depth-7 `126871` injective variance bound remains open).

**Scope (merge review, 2026-11-27).** The module compiles and all eleven `#print axioms` reports are
limited to `{propext, Classical.choice, Quot.sound}`. Every statement is about auxiliary additive
statistics of the subgroup $G = \mu_n$ (representation counts, subset-sum counts, character sums
`eta` / `subsetFourier`). **No theorem in the file mentions the Reed–Solomon code, `mcaError`, bad
scalars, or list size**, so nothing here changes an MCA or list-decoding bound by itself. Precisely:

- §1 is a relabelling bijection (`repCount_eq_pairOrbitProfile`) plus the counting corollaries of the
  already-landed cap `MobiusSubgroupBound.production_graph_graded` (`≤ 3,143,679`, `p > 2^{40}`).
  The stronger cap `repCount ≤ 2,495,902` (`p > 2^{41}`) of
  `CarbonBGKM4ConfluentStepanovAndMoments.production_gvRepBound_unconditional` is **not** instantiated
  in this file; the "`≥ 431` occupied classes / `≥ 1,071,245,921` leaked units" figures below are what
  `cyclotomic_leakage_and_classes_of_cap` *would* give at `M = 2,495,902` and are not kernel-checked
  here. The kernel-checked figures are `342` classes and `1,070,598,144` leaked units.
- §2 is an exact Parseval/orbit identity and a **restatement** (`depthSeven_126871_iff_orbitMass`) of
  the depth-7 target as an equivalent inequality in orbit-class masses. The target itself is neither
  proved nor refuted.
- §3 is the Newton–Girard identity in character space, valid for every finite set $G \subseteq F$.

---

## 1. Summary of Results

This note and companion Lean 4 module establish three self-contained pillars for the smooth dyadic subgroup CORE ($G = \mu_n \subset \mathbb{F}_p^\times$, $n = 2^{30}$), built exclusively on prebuilt canonical substrate modules ([MobiusSubgroupBound.lean](../../../ArkLib/Research/ProximityGap/Frontier/MobiusSubgroupBound.lean), [SubgroupGaussSumSecondMoment.lean](../../../ArkLib/Data/CodingTheory/ProximityGap/SubgroupGaussSumSecondMoment.lean), [_PrizeShapePrimeP30.lean](../../../ArkLib/Research/ProximityGap/Frontier/_PrizeShapePrimeP30.lean), and [_PrizeShapePrimeP30Second.lean](../../../ArkLib/Research/ProximityGap/Frontier/_PrizeShapePrimeP30Second.lean)):

### 1.1 Cyclotomic Bose–Mesner Orbit Dispersion, $> 16\times$ Leakage Above `65,663,244`, and $\ge 342$ Occupied Cyclotomic Classes (`§1`)

In [_BGKCyclotomicIntersectionIntegralityAudit.lean](../../../ArkLib/Research/ProximityGap/Frontier/_BGKCyclotomicIntersectionIntegralityAudit.lean), total row mass $n$ and Cauchy–Davenport left the extremal two-cell row $(2^{30} - 1,\, 1)$ admissible, forcing only **one unit** of off-class leakage against the `65,663,244`-unit primitive Wick saving (`8264 / 135135`).

- **`repCount_eq_pairOrbitProfile` & `sum_erase_zero_pairOrbitProfile`**: For every $t \ne 0$, the additive representation count $\mathrm{repCount}(G, t) = \#\{x \in G : t - x \in G\}$ equals the cyclotomic orbit multiplicity $k_{t^n} = \mathrm{pairOrbitProfile}(G, n, t^n) = \#\{s \in G : (1 + s)^n = t^n\}$, with exact off-zero total mass $\sum_{u \ne 0} k_u = |G| - 1$.
- **`production_pairOrbitProfile_le` & `production_cyclotomic_dispersion_unconditional`**: Using `MobiusSubgroupBound.production_graph_graded`, every nonzero cyclotomic class $u \ne 0$ at $n = 2^{30}$ ($p > 2^{40}$, including both certified production primes $P_1, P_2$) satisfies $k_u \le 3{,}143{,}679$, proving unconditionally:
  1. $135{,}135 \, k_u < 126{,}871 \cdot 2^{30}$ for **every** $u \ne 0$ (closing single-class concentration by $> 320\times$);
  2. Off-class leakage $(2^{30} - 1) - k_u \ge 1{,}070{,}598{,}144 > 16 \cdot 65{,}663{,}244$ out of every class;
  3. At least **$342$ distinct nonzero cyclotomic classes** are occupied in $1 + G$ ($215\times$ beyond Cauchy–Davenport), while `cyclotomic_leakage_and_classes_of_cap` upgrades this immediately to $\ge 1{,}071{,}245{,}921$ leaked units and $\ge 431$ occupied classes when instantiated at $M = 2{,}495{,}902$.

---

### 1.2 Quotient-Free Orbit-Class Subset-Sum Variance Identity and Depth-7 (`126871`) Equivalence (`§2`)

- **`card_mul_sum_subsetSumCount_sq_eq_orbitMass`**: Grouping $r$-subsets $S \subseteq G = \mu_n$ by the cyclotomic invariant $u = (\sum_{x \in S} x)^n$ (`subsetOrbitMass G n r u`) proves exact $|G|$-divisibility $|G| \mid S_u$ for every $u \ne 0$ and the quotient-free orbit-class quadratic identity:
  $$|G| \sum_{y \in \mathbb{F}} a_y(G, r)^2 = |G|\,S_0^2 + \sum_{u \in \mathbb{F} \setminus \{0\}} S_u^2.$$
- **`card_mul_nonzero_injectivePeriod_eq_orbitMass` & `depthSeven_126871_iff_orbitMass`**: Expresses the nonzero-frequency $L^2$ energy of `injectivePeriod ψ G r b = r! · subsetFourier ψ G r b` purely in terms of $(S_0, (S_u)_{u \ne 0})$, proving at $r = 7$ (`D_7(b) = 7!\,e_7(b)`) the exact equivalence:
  $$\sum_{b \ne 0} \|D_7(b)\|^2 \le 126{,}871\,|\mathbb{F}|\,|G|^7 \iff (7!)^2\left(|\mathbb{F}|\Bigl(|G|\,S_0^2 + \sum_{u \ne 0} S_u^2\Bigr) - |G|\binom{|G|}{7}^2\right) \le 126{,}871\,|\mathbb{F}|\,|G|^8.$$

---

### 1.3 Combinatorial Telescoping Proof of Character-Space Newton–Girard (`§3`)

- **`subsetFourier_newton_girard` & `injectivePeriod_newton_girard`**: Splitting each product $\eta_{(j+1)b}\,e_{r-1-j}(b)$ over $x \in G$ and $T \in \binom{G}{r-1-j}$ into fresh pairs ($x \notin T$) and repeated pairs ($x \in T$) establishes an exact phase-preserving bijection $(x, T) \mapsto (x, T \setminus \{x\})$ between repeated pairs at step $j$ and fresh pairs at step $j + 1$. Telescoping the alternating sum leaves only the fresh $j = 0$ term $r\,e_r(b)$, proving unconditionally for every finite set $G \subseteq \mathbb{F}$ and $r \ge 1$:
  $$r \cdot \mathrm{subsetFourier}(\psi, G, r, b) = \sum_{j=0}^{r-1} (-1)^j \,\eta_{(j+1)b}\,\mathrm{subsetFourier}(\psi, G, r - 1 - j, b),$$
  and $\mathrm{injectivePeriod}(\psi, G, r, b) = (r - 1)! \sum_{j=0}^{r-1} (-1)^j \eta_{(j+1)b}\,\mathrm{subsetFourier}(\psi, G, r - 1 - j, b)$.
