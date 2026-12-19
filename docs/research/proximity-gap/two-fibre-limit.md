# The two-fibre label allocation is sharp

The [two-fibre construction](named-two-fibres.md) at half rate gives
2,294 and 820 extra sites on the first and second named fields.
**Neither number can increase** by expanding the two formal label families,
changing phase, or splitting the extra sites of a support between fibres.
This is a limit on that allocation scheme. It makes no upper bound on
the actual list of an arbitrary word.

The underlying idea of reserving sites comes from
[Al Kindi](https://opencryptology.org/2026/2245.pdf). The distinction
between a whole fibre and individual sites matters here, as in
[TB-IOPP, Lemma 4](https://opencryptology.org/2026/3043.pdf).
We count sites, including the single site left over from the common roots.

## Allocation model

Use the same $128$-point quotient, $h=2^{23}$, locator size 68,
constant negative-doubling path count three and fixed expansion phase
$S$ as in the [full-phase count](named-pole-transport.md).
There are $68h$ ordinary hits. All $h-1$ common roots lie over $1,-1$
and are disjoint from the ordinary hits of each credited support. This
leaves $h+1$ free positions in total over $1,-1$.
Relax the capacity constraints on the separate fibres.

* On the opposite fibre one position can be given to a single signed
  label $(\Delta,\sigma)$ from the
  [opposite-value identity](named-cubic-opposite.md#the-sign-at-the-opposite-site),
  with no cost cutoff. A support containing the exponent 64 already uses
  this fibre and cannot earn extra credit here.
* At the pole one position serves a single vector of differences
  $d_i=a_i-b_i$ on the oriented inverse pairs. Allow the extra selection
  bit $b_*$ at exponent 64. Its value is determined by the parity of
  $68-\sum d_i$. The log derivative at one depends only on these
  differences since the extra root $-1$ contributes zero to the
  signed statistic. The phase fixes the nonzero locator value at one.
  We allow pole credit even when $b_*=1$ would put an ordinary hit on
  a common root. Relaxing this restriction can only raise our upper bound.

Equal labels give equal required symbols. We do not grant credit to
*different* formal labels merely because they could give identical field
values. Proving such a merger, changing the path constraints, or finding
incidental agreements outside this allocation would require a separate
argument.

## Splitting sites cannot help

For each label let $x$ or $y$ be its allocated number of positions.
A support needing gain $g$ has $x+y\ge g$ across its two endpoints,
using a dummy endpoint of weight zero when needed. For
$i=0,\ldots,g-1$ take left labels with $x>i$ and right labels with
$y>g-1-i$. Every such cut covers every successful support. The sum
of their sizes is at most the number of allocated sites. Some cut
therefore has size at most $K=\lfloor(h+1)/g\rfloor$.
[Lean proves this cut lemma](../../../ArkLib/Research/ProximityGap/Frontier/TwoFibreCut.lean).
Even counting the same support twice, the sum of the largest $K$
label populations on the two sides bounds the number served.

## Counting the large labels

Each nonzero even phase is equivalent to its lowest set bit by an odd
change of generator modulo 128. This permutes the oriented pairs,
possibly interchanging their two entries or their child order. Thus it
permutes difference labels up to sign. For opposite labels, $\Delta$
is permuted up to sign. For fixed $\Delta$, the opposite-value formula
distinguishes the two signs. Equivalently, over the complex roots the
odd change acts by a field automorphism on that formula and preserves
the sign partition. The reverse multiplier gives the inverse. Only seven
phase representatives are needed.

For the opposite fibre, use the existing
[phase recurrence](../../../scripts/probes/named_pole_transport.py)
on both subtrees of height five, allowing all costs up to 30. There are
15 internal pairs per subtree, so this includes every difference vector.
The 33,037 retained vectors before the root join are counted with
multiplicity. Given the two oriented child path sums $u,v$, the root bits
are $a=3-u,b=3-v$. The right size $s$, half phase $e$, sign $b_R$ and
occupancy $r$ force the left size $68-s-a-b$ and half phase
$16(a-b)+3e-S/2$ modulo 64. For prescribed final difference $q-r$
and sign $s_*$ the left occupancy is $q$ and the left sign is
$s_*+b_R+b+q$ modulo two. These matches are injective in both directions.

For the pole, fix the whole difference pattern in a subtree. Tabulate
counts by oriented path sums $u,v$ and size $s$. Starting at an empty
tree with one empty selection, join two children only at matching path
sums. A parent choice $i,j$ changes the sums to $u+i,v+j$, adds $i+j$
to the combined size and prescribes $d=i-j$. Group equal tables and
keep their phase histogram. At level $l=1$ the weight is zero. At higher
odd levels it is 64 and at even levels $2^{l-1}$. To combine the phases
add $d$ times this weight to $-S_L+(2^{8-l}-1)S_R$ modulo 128.
The five levels retain 3, 9, 57, 2,197 and 3,150,371 patterns,
respectively. At the root try $b_*=0,1$, add $64b_*$ to the phase,
and require $a=3-u-b_*$, $b=3-v-b_*$ to be bits. The size on the other
side is $68-s-a-b-b_*$. This is again an injective matching for each
fixed root choice.

For both joins let $X,Y$ be the child count tables. By Cauchy–Schwarz
any one matched population is at most $\|X\|_2\|Y\|_2$.
The [root join](../../../scripts/probes/two_fibre_join.cpp) and
[driver](../../../scripts/probes/probe_two_fibre_limit.py) compare the
squared norms as integers. We discard populations below 130,000 and
check that the last selected label clears this threshold in every row.
For the opposite join the verified squared norms are at most 6,549,520.
The product of two norms squared, and the total multiplicity bounded
by $10\cdot33037^2$, fit the signed 64-bit arithmetic used there.

## Upper bounds at one more site

| Phase | First budget, $g=2295$, $K=3655$ | Second budget, $g=821$, $K=10217$ |
|---:|---:|---:|
| 0 | 1,072,868,934 | 2,145,840,226 |
| 2 | 1,058,262,278 | 2,127,276,081 |
| 4 | 1,072,608,715 | 2,140,637,405 |
| 8 | **1,073,684,424** | 2,142,656,445 |
| 16 | 1,071,747,613 | 2,144,234,753 |
| 32 | 1,070,258,471 | 2,142,337,108 |
| 64 | 1,072,815,352 | **2,147,155,924** |

The best upper bounds fall short of the two budgets by 57,400 and
327,724. The earlier construction attains the preceding gains. The
associated list first-failure ceilings remain 494,925,579 and 494,927,053.

Run <code>python3 -B scripts/probes/probe_two_fibre_limit.py</code>
with a C++17 compiler available as <code>c++</code>. The enumeration
is external to Lean. The order-32 control checks the existing
opposite-fibre recurrence. The new root join and pole enumeration run
on the 128-point quotient.
