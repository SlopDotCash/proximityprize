# Improved uniform rate-half list cutoffs at base lengths 256 and 1024

At rate $1/2$ and 128-bit tolerance ($\varepsilon = 2^{-128}$), `SmoothPrizeCapacityTable`
and `SmoothReservedListBoundary` previously established uniform list failure across smooth
domains of length $n = 256m \ge 256$ over fields $|F| < 2^{256}$ at relative radius
$127/256$ ($126m + 1$ integer errors), leaving open in `SmoothBaseSubfieldObstruction`
whether any admissible field above $8.62 \times 10^{55}$ can attain the base-length
threshold $127/256$ by remaining safe at $126$ errors.

Lean now refutes base attainment at rate $1/2$ unconditionally and lowers both the
base-length and all-dyadic-length rate-$1/2$ cutoffs across every finite field of order
$|F| < 2^{256}$ and every positive interleaving width. [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/CarbonListConstHalfBase256.lean) · [Integer probe](../../../scripts/probes/probe_carbon_listconst_half_base256.py)

| Regime ($|F| < 2^{256}$, rate $1/2$) | Previous bound | New bound | Lean-certified population | Probe exact-DP population |
|---|---|---|---|---|
| Base length $n = 256$ | $127$ errors ($127/256$) | **$126$ errors ($63/128$)** | $> 1.115 \times 10^{40}$ | $> 1.036 \times 10^{42}$ |
| Finite length $n = 256m$ ($m \ge 1$) | $126m + 1$ errors | **$125m + 1$ errors** | $> 1.115 \times 10^{40}$ | $> 1.036 \times 10^{42}$ |
| Uniform for $n > 256$ ($m \ge 2$) | $253/512$ | **$251/512$** | $> 1.115 \times 10^{40}$ | $> 1.036 \times 10^{42}$ |
| Saturation $n = 1024m$ (lists $> |F|^2$) | $510m + 1$ errors ($511/1024$) | **$509m + 1$ errors ($255/512$)** | $> 5.35 \times 10^{169}$ | 5-point window ($> 5.35 \times 10^{169}$) |

**Scope (merge review, 2026-11-28).** The module compiles and its nine `#print axioms` reports are
limited to `{propext, Classical.choice, Quot.sound}`. The exported theorems state budget failure
(`prizeThreshold * |F| < Lambda`, or `|F|^2 < Lambda` at depth 8) and the bound on
`RankReview.listAnswer`; the "Lean-certified population" column is the window count of the private
DP certificate divided by the number of buckets, which the proofs use but no theorem states. The
"Probe exact-DP population" column is Python only. At the benchmark length $n = 2^{30}$
($m = 2^{22}$) the theorems bound the first rate-$1/2$ list failure by **524,288,001** errors for
every field with $|F| < 2^{256}$. This is **weaker than the kernel-checked failures** at
500,520,279 (first prime) and 502,025,926 (second prime) errors in
[`SignedNamedLists.lean`](../../../ArkLib/Research/ProximityGap/Frontier/SignedNamedLists.lean),
which are the upper ends of the half-rate list intervals in
[`full-prize-review.md`](full-prize-review.md), so the module does not move the benchmark table.
Its new content is the field-uniform statement for every smooth length $256m$ and the refutation of
base-length attainment of $127/256$ (`rate_half_no_base_attainment`).

## Depth-6 and depth-8 reciprocal norm trees

Write $n = Mm$ with $M = 4 \cdot 2^d$, $b = 2 \cdot 2^d = M/2$, and smooth coset
coordinates $a \cdot g^t$ ($\operatorname{ord}(g) = Mm$). Scaling by $a^{-1}$ and putting
$z = g^m$ gives $z^M = 1$ and $z^b = -1$ in $F$, regardless of field characteristic.
The $M - 2 = 4 \cdot 2^d - 2$ quotient elements outside $\{1, -1\}$ form $2 \cdot 2^d - 1$
reciprocal pairs $\{z^j, z^{M-j}\}$ arranged in a complete binary halving tree of depth $d$
with $2^d$ odd leaves (`Position d` and `Mask d`).

For $d \ge 1$, every mask $x \in \mathrm{Mask}\,d$ with uniform original leaf vector
$\mathrm{flat}\,d\,v$ has even ordinary exponent sum: evaluating the norm-product identity
at the integer leaf assignment $-1$ yields $(-1)^{\sum j} = ((-1)^v)^{2^d} = 1$. Hence
$z^{\sum j}$ takes at most $b = 2 \cdot 2^d$ values. Within each product bucket, the
halving-tree factorization $(1 - z^{2j})(1 - z^{M-2j}) = (1 - z^j)(1 - z^{M-j})(1 + z^j)(1 + z^{M-j})$
makes $L_T(1)^2$ constant across all subsets $T$ of size $b + 1$ realizing $\mathrm{flat}\,d\,v$,
restricting $L_T(1)$ to at most two field elements $\{r_0, -r_0\} \subseteq F$.

By two-stage pigeonhole, whenever $M \cdot B < |\mathrm{flatSet}\,d\,v\,(b + 1)|$, more
than $B$ distinct $(b + 1)$-subsets of $\mu_M \setminus \{1, -1\}$ share both $L_T(0) = c$
and a single value $L_T(1) = v_*$. Multiplying $Q_T(X^m) = (X^{(b+1)m} + c - L_T(X^m))/X^m$
by the degree-$(m-1)$ monic vanisher $H(X)$ of $m - 1$ sites on the fiber $X^m = -1$, and
setting the center on all $m$ sites of the fiber $X^m = 1$ to $H(x)(1 + c - v_*)$, yields
$(b + 1)m + (m - 1) + m = (b + 3)m - 1$ agreements per codeword, or $(b - 3)m + 1$ errors.

To certify the subset counts in Lean without large packed integers or raised elaboration
budgets, `CarbonListConstHalfBase256` tracks a 5-point window around the mean cardinality
$\lfloor v(2^{d+1}-1)/(d+1) \rfloor$ at each level $0 \le d \le 7$:

- At $d = 6$ ($M = 256, b = 128$), the exact population of $\mathrm{flat}\,6\,7$ at size $129$ is
  $265{,}450{,}634{,}053{,}796{,}770{,}916{,}538{,}646{,}158{,}658{,}818{,}918{,}213{,}748$, and the
  5-point window already retains $2{,}855{,}928{,}204{,}958{,}610{,}272{,}006{,}455{,}846{,}553{,}625{,}806{,}503{,}936 > 32 \cdot 256 \cdot 2^{128}$.
- At $d = 8$ ($M = 1024, b = 512$), the 5-point window for $\mathrm{flat}\,8\,9$ at size $513$
  retains $> 5.48 \times 10^{172} > 1024 \cdot 2^{512}$ subsets, yielding $> 5.35 \times 10^{169}$
  distinct codewords in a single ball.

Consequently `rate_half_no_base_attainment` proves that no smooth domain of length $\ge 256$
over $|F| < 2^{256}$ can satisfy the 128-bit list budget on $[0, 127/256)$: the case $i = 0$
of `SmoothBaseSubfieldObstruction.attainment_requires` is vacuous. Optimality of $63/128$ at
$n = 256$ (whether $125$ errors remains within budget over sufficiently large fields) and the
base-length attainability questions at rates $1/4$ and $1/16$ remain open.
