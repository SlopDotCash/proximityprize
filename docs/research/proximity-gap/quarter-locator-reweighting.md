# Quarter-rate witnesses with fewer locator modes

On each named field at length $n=2^{30}$ and rate $1/4$, one scalar received word has a closed list exceeding the designated budget at the error count below. Repeating the scalar row gives the same witness at any positive interleaving width. These are upper bounds on first failure. [Earlier four-fiber construction](rotated-locator-union.md) · [Certificate verifier](../../../scripts/probes/probe_quarter_reweighted_locators.py)

| Field | Errors | Distinct words at least | Budget | Earlier ceiling |
|---|---:|---:|---:|---:|
| First prime | **771,728,657** | 1,074,017,513 | 1,073,741,824 | 771,728,668 |
| Second prime | **771,741,384** | 2,147,714,487 | 2,147,483,648 | 771,741,388 |

Use the four reserved fibers of the order-64 quotient, with $h=n/64$. For every selected ordinary 17-subset $T$, its fixed root product determines the same constant $c=L_T(0)$ of the monic locator $L_T$. Each signed mode at a reserved fiber specifies one value of that locator. For a selection $S$ of modes, let $w_i$ be a mode's number of subsets, and let $w_{ij}$ be the intersection of two modes at different anchors. Then
\[
\left|\bigcup_{i\in S} C_i\right|\ \ge\
\sum_{i\in S}w_i-\sum_{\{i,j\}\subset S}w_{ij}.
\]
The selection in the verifier exchanges some modes near the single-count cutoff for modes with fewer repeated subsets. The fixed rank masks specify every retained mode. Verifying that initial bound requires only the earlier signed single and pair recurrences. The search used the change in the displayed lower bound under a swap.

| Product exponent | Modes | Single incidences | Pair repeats | Sites per mode |
|---:|---:|---:|---:|---:|
| 12 | 2,162 | 1,088,872,068 | 14,893,542 | 23,280 |
| 15 | 4,769 | 2,166,222,587 | 18,582,533 | 10,553 |

For each palette of $K$ modes allocate $g=\lfloor(3h+1)/K\rfloor$ disjoint sites per mode at the corresponding anchor. The per-fiber counts fit into $h$ sites, and the remaining reserved sites contain $h-1$ distinct common roots. Let $H$ vanish there. The polynomial $H(X)(Y^{17}+c-L_T(Y))/Y$ with $Y=X^h$ has degree at most $16h-1$. Its center is $H(x)(y^{17}+c-v)/y$ with the assigned locator value $v$ at a selected site and $v=0$ elsewhere. The $17h$ ordinary sites of $T$, the $h-1$ common roots and the $g$ assigned sites are disjoint agreement sets. Distinct locators yield distinct codewords, so the single-minus-pair counts give the claimed closed lists. [Polynomial and signed-mode proof](rotated-locator-union.md#one-center-for-the-selected-sets)

## Exact selected union

Let $N_j$ count subsets that occur at exactly $j$ selected anchors. Each has a unique signed mode at each anchor. If $W$ and $P$ are the single and pair totals above, the exact size $U$ of the selected union is
\[
 U=W-P+N_3+3N_4 .
\]
Indeed $j-\binom j2$ has values $0,1,1,0,-2$ for $0\le j\le4$.

The [higher intersection counter](../../../scripts/probes/probe_quarter_exact_union.cpp) uses opposite anchors. Represent a support by its exponents relative to the starting anchor. At the opposite anchor the inverse pair indexed by $j$ becomes the pair indexed by $32-j$, independent of its orientation. The new exponent sum is the old one minus $17\cdot32$ plus $64$ for each exponent below $32$, modulo $128$. Thus we can reject entire occupancy patterns by the opposite signature, then split the singleton inverse pairs in two groups and match orientations by exponent sum modulo $64$. Doubled pairs have fixed orientations. Once both signs pass, compute the two adjacent modes directly from the oriented support. Each oriented support has exactly one initial signature, occupancy and orientation assignment.

| Product exponent | Pair | At both anchors | Exactly one further hit | Both further hits |
|---:|---:|---:|---:|---:|
| 12 | 0, 2 | 6,418,713 | 15,484 | 2,673 |
| 12 | 1, 3 | 6,479,457 | 15,484 | 2,673 |
| 15 | 0, 2 | 8,459,493 | 22,992 | 9,485 |
| 15 | 1, 3 | 8,459,493 | 22,986 | 9,485 |

The opposite counts agree with the pair recurrence. A triple contains just one opposite pair, so add the two penultimate entries per field. A quadruple contains both pairs, so take the last entry once. This recovers **38,987** and **74,433** words over the pair bounds. The resulting counts are exact for these selected families. Other messages could also be in the closed lists.

## Optimality for a fixed selection

Keep these selected modes, the same family of ordinary supports, the $h-1$ common roots and the center formula above. At the remaining reserved sites allow each selected mode any integer number of assignments at its own anchor, with unused sites set to $v=0$. Even if we discard arbitrary messages while keeping more than the budget, the greatest **minimum** gain over $18h-1$ agreements is exactly **23,280** and **10,553** respectively.

First, different modes at an anchor give different field values in this family. Each of the sixteen leaf exponents lies in $[0,8]$, since the root is reserved and four remaining nodes on a path each contribute at most two. Write $z$ for the quotient generator. Reflection changes $1-z^j$ by a power of $z$ since $-1=z^{32}$. At even nodes use $1-z^{2t}=(1-z^t)(1-z^{32+t})$ and reflect the second factor. This gives exactly the tree's leaf exponents on the factors $1-z^r$ for odd $1\le r<32$, up to a power of $z$. Raising the ratio to power $64$ removes the phase. The [order-64 unit check](mu64-unit-lattice-transfer.md) forces all leaf differences to vanish. The remaining signed exponents, if different, differ by $64$ modulo $128$ and give opposite nonzero values.

For a selected mode $i$, let $E_i$ be the supports that hit it and no other selected mode. The pair counter records all intersections incident to $i$, so
\[
 |E_i|\ge w_i-\sum_{j\ne i} w_{ij}.
\]
The minimum of this lower bound is **411,198** in the first field and **389,462** in the second. These exceed the corresponding margins $U-\mathrm{budget}$ of $275,689$ and $230,839$. Hence every retained family larger than the budget contains a member of every $E_i$. Such a member agrees exactly on its ordinary support, the common roots and sites assigned to $i$. It cannot agree at an unused reserved site because its locator is nonzero there. Consequently minimum gain $g'$ costs at least $K g'$ sites. There are just $3h+1$ available, giving the claimed optimum by integer division. This leaves open a different selection of modes, new locator values or a different center.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/QuarterExactUnion.lean) proves the union identity, the arithmetic conditional on the counts, and the allocation bound given the exclusive classes. The production censuses and unit checks are executable evidence. The verifier also compares direct subset enumeration against the higher counts on four small boards.

The checks use Python 3 and a C++20 compiler.

```sh
python3 scripts/probes/probe_quarter_reweighted_locators.py
python3 scripts/probes/probe_mu64_unit_lattice.py
```
