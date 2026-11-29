# Weighted Cubic-Matrix Deficit Bounds and Production List Floors at Budget `2n`

- **Lean module**: [`CarbonListWeightedCubicDeficit.lean`](../../../ArkLib/Research/ProximityGap/Frontier/CarbonListWeightedCubicDeficit.lean)
- **Arithmetic probe**: [`probe_carbon_list_weighted_cubic.py`](../../../scripts/probes/probe_carbon_list_weighted_cubic.py)
- **Honesty classification (`DOSSIER.md` §6)**: **Unconditional component** (kernel-checks the normalized cubic-matrix $M_4$ list bounds of [`spectral-deficit-list.md`](spectral-deficit-list.md) at rates $1/8$ and $1/16$, plus the quarter-rate `≤ 900`-overlap pair extraction at `536,870,914` errors).
- **Scope (merge review, 2026-11-28).** The module compiles and its six `#print axioms` reports are limited to `{propext, Classical.choice, Quot.sound}`. The new kernel-checked list bounds are `+2` errors (rate $1/8$) and `+1` error (rate $1/16$) over `SupportDeficitMatrix.production_at_errors`; the rate-$1/2$ and rate-$1/4$ entries are reused from existing modules. They **do not move the benchmark table**: the current list floors in [`full-prize-review.md`](full-prize-review.md) are `709,206,475` (rate $1/8$, second prime) and `819,801,883` (rate $1/16$, both primes), established by written arguments with exact verifiers. The quarter-rate pair theorem of §3 is a statement about abstract set families; passing from an over-budget ball to such a family is the standard agreement-support argument and is not part of that theorem.

## 1. Summary of Kernel-Checked Results

[`SupportDeficitMatrix.lean`](../../../ArkLib/Research/ProximityGap/Frontier/SupportDeficitMatrix.lean)
previously formalized the basic fourth-moment inequality $m(1 - \kappa^2) \le 2L(L - 1)(L + 1)^2$,
certifying budget-$2n$ safety at $n = 2^{30}$ through `314,491,712` (rate $1/2$), `694,116,789`
(rate $1/8$), and `805,306,402` (rate $1/16$) errors. The stronger normalized cubic-matrix argument
in [`spectral-deficit-list.md`](spectral-deficit-list.md) (§"Controlling large deficits by the
cubic matrix") — which gave the second-prime list floors `694,116,792` and `805,306,404` recorded
at the time (since superseded in [`full-prize-review.md`](full-prize-review.md)) — was previously
verified only in Python (`probe_spectral_deficit_list.py`).

[`CarbonListWeightedCubicDeficit.lean`](../../../ArkLib/Research/ProximityGap/Frontier/CarbonListWeightedCubicDeficit.lean)
provides a complete, axiom-clean (`⊆ {propext, Classical.choice, Quot.sound}`) Lean formalization:

| Production rate ($n = 2^{30}$) | Previous Lean `AtErrors` (`B = 2n`) | New Lean `AtErrors` (`B = 2n`) | Implied P2 first-failure floor | Gain over strict Johnson |
| :--- | ---: | ---: | ---: | ---: |
| Rate $1/2$ ($k = 2^{29}$) | $314{,}491{,}712$ | **$314{,}491{,}712$** | **$314{,}491{,}713$** | $+13$ |
| Rate $1/8$ ($k = 2^{27}$) | $694{,}116{,}789$ | **$694{,}116{,}791$** | **$694{,}116{,}792$** | $+29$ |
| Rate $1/16$ ($k = 2^{26}$) | $805{,}306{,}402$ | **$805{,}306{,}403$** | **$805{,}306{,}404$** | $+33$ |

Every bound holds unconditionally over **every field**, **every injective $2^{30}$-point domain**,
and **every positive interleaving width** (`production_weighted_at_errors`), and transfers
monotonically to all smaller integer error counts (`atErrors_mono`,
`second_prime_upgraded_four_rates`).

## 2. Proof Architecture (Weyl-Free & Square-Root-Free)

Let $D \in \mathbb{R}^{m \times m}$ ($m = 2n + 1$) be symmetric, entrywise in $[0, \kappa]$ ($\kappa < 1$)
with zero diagonal, $\operatorname{rank}(I - D) \le n$, and $x^{\mathsf T} D x \le \|x\|_2^2 + \epsilon (\sum_i x_i)^2$
($L = 1 + m\epsilon$, $C = (L - 1)(L + 1)^2$):

1. **Returning $3$-walks & normalized defect (`cube_entry_ge_returning_walks`, `normalized_defect_mul_le`)**:
   With $r_i = \sum_k D_{ik}^2$, $b_i = \max(0, 1 - r_i)$, and $W_{ij} = D_{ij}^3 / \max(1, r_i, r_j)$,
   every entry satisfies $(D^3)_{ij} \ge D_{ij}(r_i + r_j - D_{ij}^2)$ and
   $D_{ij}^4 - D_{ij}^6 - (b_i + b_j) D_{ij}^4 \le W_{ij}((D^3)_{ij} - D_{ij})$.
   Summing over $(i, j)$ and using $b_i r_i \le b_i$ yields
   $$(1 - \kappa^2) M_4 \le \sum_{i, j} W_{ij}\bigl((D^3)_{ij} - D_{ij}\bigr) + 2\kappa^2 \sum_i b_i.$$
2. **Orthonormal eigenbasis Schur–Jensen & operator bound (`weighted_fourth_matrix_bound`)**:
   Row sums of $W$ satisfy $\sum_j W_{ij} \le \kappa r_i / \max(1, r_i) \le \kappa$, hence
   $|\operatorname{form} W x| \le \kappa \|x\|_2^2$. Expanding $D^3 - D$ and $r_i = (D^2)_{ii}$ in
   the orthonormal eigenbasis of $D$ gives $\sum_{i,j} W_{ij}((D^3)_{ij} - D_{ij}) \le \kappa \sum_\ell |e_\ell^3 - e_\ell|$
   and $\sum_i \max(0, 1 - r_i) \le \sum_\ell \max(0, 1 - e_\ell^2)$ directly from doubly stochastic
   weights $U_{i\ell}^2$.
3. **Weyl-free eigenvalue partition (`spectral_cubic_and_defect_bounds`)**:
   Partitioning the spectrum directly into $\{e_\ell \le 1\}$ and $\{e_\ell > 1\}$ via the rank-one
   eigenvector inequality $e_\ell - 1 \le \epsilon z_\ell$ ($\epsilon \sum_\ell z_\ell = L - 1$)
   avoids Courant–Fischer interlacing and `Real.sqrt`: for any rational/integer upper witness $R \ge 0$
   satisfying $C(m - 1 + L) \le R^2$, Lagrange's double-sum Cauchy–Schwarz identity yields
   $\sum_{e_\ell \le 1} |1 - e_\ell^2| \le R$, $\sum_\ell |e_\ell^3 - e_\ell| \le L(L^2 - 1) + C + R$,
   and $2 \sum_\ell \max(0, 1 - e_\ell^2) \le R + L^2 - 1$.

## 3. Quarter-Rate Low-Overlap Pair Theorem (`quarter_over_budget_forces_low_overlap_pair`)

At $n = 2^{30}$, $k = 2^{28}$, and $e = 536{,}870{,}914$ ($t = 536{,}870{,}910$), assuming all pairs
in a $(2n + 1)$-family meet in $\ge 901$ coordinates sets $\kappa = (268{,}435{,}455 - 901) / 268{,}435{,}455$,
yielding $m(1 - \kappa^2) > 14{,}415.9 > 14{,}400.0 = 2L(L - 1)(L + 1)^2$, a kernel-checked contradiction.
Hence every over-budget quarter-rate ball contains a pair of chosen supports meeting in $\le 900$
sites and covering $\ge 1{,}073{,}740{,}920 = n - 904$ coordinates.
