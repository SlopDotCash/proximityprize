# A single excess threshold for the half-rate retained factor

Under the hypotheses of [the repeated cubic argument](repeated-cubic-half.md),
consider the retained irreducible last-linear factor of total degree
16 and derivative weight eight. For each agreement count $t$ below
the same high-contact population bound holds. This is a written
proof for one terminal factor. A full list bound also requires the
primary interpolation, other deletion tests and aggregate charges.

## Moment bound

Write $D=2^{29}-1$, $n=2^{30}$, $\gamma=t-D+4$ and
$e=\Delta+8-16D$. Take
$$
 U=7400000,\qquad Q=45402/100000,\qquad E=1102203000 .
$$
Use lower grade 48 throughout, since the total degree is 16. No
upper bound on the grade is needed.

For $e<E$ call words tight when some $t$ hits have contact sum
at least $\Delta+\gamma-U$. Choose such hits. Discard at most 13
polynomial roots of the chosen coefficient among these words.
For every distribution on the remaining tight words, their hit
probabilities satisfy $\sum p_a^2>Qn$.

Indeed apply [the stopped moment test](stopped-half.md#choosing-an-excess-threshold-by-grade)
with the [extra cubic discriminant order](repeated-cubic-half.md#a-local-constraint-on-the-cubic).
The excess enters the test via the remaining height budget, bounded
by $(16-r-m_0)D+E$ by weighted degree additivity after discarding the
degree-one groups. Here $r$ is the shortest positive-slot length
at weight eight and $m_0$ is the sum of the retained parts. There
is no need to assume $E<D$ or $E<n$ in this argument. For example,
content orders above $r$ still increase the upper contact bound by
one per step, paid by the content multiplier since $p_a\le1$.

The [verifier](../../../scripts/probes/fourth_order_lists/deep_cubic_half.py)
gives 46 rows relative to the original
[hit-moment table](../../../scripts/probes/fourth_order_lists/linear_hit_moment.py).
Each key consists of $r$ and a string with one digit per part of the
multiplicity partition. Values at scale $10^8$ give $c,s,q,w$, then
the upper triangular pair entries and the evaluation entries, in
increasing multiplicity order. Numerical linear programming supplied
candidate multipliers. Verification uses only the displayed rational
data and exact arithmetic. It checks all 233 partitions, including
all 547 local cases for the repeated cubic. For each partition the
local quadratics are nonnegative on $[0,1]$, the height constraints
hold and the summed contradiction margin under $\sum p_a^2\le Qn$
is positive. In all three runs its minimum is at $r=6$ and parts
$(1,1,2,2,2)$.

## Comparisons and charges

For $e\ge E$ use the [full comparison](stopped-half.md)
with Linear and extra slope $12/5$. At the smallest $t$,
$5(\gamma+E)-12D=209533>0$. For $e<E$ use one quarter of Linear,
$(1280000,937200,1724360,173800,6038800)$, on each of two populations.
Non-tight words use allowance $\gamma-U$. Remaining tight words use
allowance $\gamma$ and the weighted comparison with variance threshold
$Q-(t/n)^2>0$. The extra slopes are $1/6$ and $1/3$, respectively.
In each case the comparison
gives a proper cut because the factor is irreducible. The separate
low-contact test is Light with allowance four.

| $t$ | Minimum dual floor | Large excess | Non-tight | Weighted tight | Light |
|---|---:|---:|---:|---:|---:|
| 723200000 | 6702166 | 2612 | 7226 | 5050 | 2206870 |
| 723210000 | 6682824 | 12413 | 17027 | 11436 | 2216870 |
| 723225000 | 6653811 | 27115 | 31728 | 21016 | 2231870 |

These are floors after the normalizations of the stopped test.
For words with some hit sum above $\Delta+4$, use the
[proper high-contact bound](linear-hit-moment.md#population-from-a-proper-high-contact-cut)
with the usual $\Delta+4<p$ assumption. The two smaller charges and
all exclusions cost
$$
 2\cdot150475408867067880977008061793313757+13
 <601901635468271523908032247173255026,
$$
so the large-excess charge dominates. Including Light gives
$602753255654021009871739180639129458$.

Run all three checks with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/deep_cubic_half.py

For a full schedule call `deep_cubic_half.retained(t)` at the desired
agreement count. Its return value excludes Light, which is already
included in the aggregate charge.
