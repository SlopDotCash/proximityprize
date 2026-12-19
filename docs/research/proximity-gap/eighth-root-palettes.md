# Eight reserved fibres for the two eighth-rate list constructions

At $n=2^{30}$, dimension $k=2^{27}$ and list budget
$\lfloor p/2^{128}\rfloor$, **one received word** gives the following
lower bounds on list size. The construction works on every smooth
multiplicative coset, at every positive interleaving width.

| Field | Errors at most | List at least | Above budget | Previous error ceiling |
|---|---:|---:|---:|---:|
| $p_1$ | **918,552,532** | **1,078,591,570** | 4,849,746 | [918,552,539](fourth-root-palettes.md) |
| $p_2$ | **918,552,563** | **2,170,772,363** | 23,288,715 | [918,552,565](pole-overlap-refinement.md) |

The primes are $365375409332725729550921208179070755120141565953$
and $730750818665451459101842416358141509841924915201$. This gives
upper bounds on first list failure. The exact thresholds and the MCA
problem are separate.

The [subgroup lift](https://opencryptology.org/2026/2245) suggested
using several values of the quotient variable for extra hits.
The new step is to describe a locator evaluation by a product of a
small set of binomials. This lets one value serve many more supports,
even when their trees differ at several depths.

## One quotient and one word

Take $h=2^{22}$, $N=256$, $\zeta$ of order $N$ and $Y=X^h$ on the
normalized domain. Reserve the eight fibres with exponents divisible
by 32. Use [negative-doubling supports](named-cubic-opposite.md#two-trees-on-the-same-support)
$T$ of size 36, path target one, with expansion sum $S=0\bmod 256$
and no reserved exponent. Use this phase for **both** primes. Write
$$
 L_T(Y)=\prod_{j\in T}(Y-\zeta^j),\quad
 R(Y)=Y^{36}-2Y^3+Y^2+Y+1,\quad D(Y)=Y(Y^3-1).
$$
Expanding to the 128 leaves gives $L_T(0)=1$ and
$L_T\equiv Y^2+Y\bmod(Y^3-1)$ as in the
[common remainder proof](quarter-fibre-reserve.md#one-common-remainder-and-one-received-word).
Therefore $Q_T=(R-L_T)/D$ has degree at most 31. At a reserved
$\alpha\ne1$, $D(\alpha)\ne0$ so fixing $L_T(\alpha)$ fixes
$Q_T(\alpha)$. At 1 use the separate pole rule.

Choose $g$ and put $K=\lfloor h/g\rfloor$. At each of the eight
serving values use at most $K$ classes and allocate $g$ distinct sites
per class within its fibre. In total use at most $7K$ classes. There
are at least $h$ sites left over on reserved fibres. Pick $h-1$ of
these and let $H$ be their monic vanisher. Send $H(X)Q_T(X^h)$, of
degree at most $32h-1$. Receive $H(x)R(x^h)/D(x^h)$ on ordinary
fibres, zero on the common zeros and $H(x)$ times the class value on
its allocated sites. Fill any other sites arbitrarily. Multiple
classes may have equal values, and a support served at several roots
is counted only once.

Every message agrees on at least $36h+(h-1)+g$ sites. The ordinary
hit fibres recover $T$ exactly since neither $D$ nor $H$ vanishes
there. Thus distinct supports give distinct messages. A change of
variable handles any coset. Repeating a scalar coordinate handles any
positive width.

## Two old populations with the stronger exclusion

Use $C$ for the sum of absolute differences of sibling occupancies
in the signed opposite label. Explicitly, if
$a(j)=1_T(j)+1_T(-j)$ then
$C=\sum_{j=1}^{63}|a(j)-a(j+128)|$. Let
$c=|\{j\in T:-j\notin T\}|$.

* At $1$ take the largest $K$ [pole patterns](reciprocal-pole-eighth.md#supports-remainders-and-the-two-labels)
  with $c\le16$.
* At $-1$ keep the [opposite classes](pole-overlap-refinement.md#counting-the-intersection)
  with $C\le6$, deleting **all** their supports with $c\le16$.
* At the other six roots require $C\ge7$ and $c\ge17$. Hence only
  these six populations can overlap one another.

In the two old recurrences set all occupancies of the top two levels
to zero. At each join the remaining height must suffice to reach the
target even without those levels. This is equivalent to filtering the
final join on zero occupancies for the root pair and both child pairs.
The opposite histogram has 44,935,386 coarse classes, 11,056,944,934
phase-zero supports and 32,840,202 deletions. For each coarse size
$w$ the census counts the number of classes $a$ and the exact
surviving mass $b$. Visit those bins in order of decreasing $b/a$,
breaking ties by larger $w$. If $s$ slots are left for a partial
bin, its $s$ largest classes contain at least $\lceil sb/a\rceil$
survivors. This uses only the mean.

## A binomial label at a new serving value

In a split, replace $z=\zeta^j$ by both solutions of $Y^2=z^{-1}$.
At $\alpha=\zeta^{-t}$ the change of locator value is
$$
 R_\alpha(z)=\frac{\alpha^2-z^{-1}}{\alpha-z},\qquad
 \frac{R_\alpha(z)}{\alpha}
   =\frac{1-\zeta^{2t-j}}{1-\zeta^{j+t}} .
$$
Use $t=64$ for the fourth root and $t=224$ for the eighth root.
The product of the two normalized factors for $j$ and
$\tau(j)=t-j$ is 1. At a fixed point the normalized factor is itself
1. This follows by substitution, or from
[the field lemmas](../../../ArkLib/Research/ProximityGap/Frontier/EighthRootPalettes.lean).
The start set is the 16 depth-three nodes, all odd multiples of 8,
with zero expansion phase. Depth zero consists of 64 and 192.

1. Undo arbitrary splits at depth two, removing both children per
   retraction. Split any available nodes at depths three and four.
2. Split available depth-five nodes in whole $\tau$ pairs. Stop at
   depth six. At these depths every denominator and numerator in the
   normalized expression is nonzero.
3. The number of splits minus retractions must be 20. The sum of
   split exponents minus retracted exponents must be zero modulo
   256, since splitting at $j$ subtracts $j$ from the expansion sum.

All trees have the same unnormalized scalar $\alpha^{20}$ relative
to the initial locator. For a retraction invert the normalized factor.
Depth-five pairs cancel. Expand each remaining binomial using
$1-\zeta^{2u}=(1-\zeta^u)(1-\zeta^{u+128})$ down to exponents
congruent to 4 modulo 8. For $128<j<256$ replace $1-\zeta^j$ by
$\zeta^{128+j}(1-\zeta^{256-j})$. The resulting key is the power of
$\zeta$ modulo 256 and 16 signed exponents, for $j=4,12,\ldots,124$.
Equality suffices for a common value. We need no independence of
these binomials and make no converse claim.

Multiply every exponent by $u=1,3$ for fourth roots and $u=1,3,5,7$
for eighth roots, including the exponent of $\alpha$. The same
product identities hold with $\zeta$ replaced throughout by $\zeta^u$.
This transports each class, both costs, phase and path condition.
It does not require a field automorphism.

## Counting the six populations

The [C++17 counter](../../../scripts/probes/probe_eighth_root_classes.cpp)
uses two components. Their depth-three nodes are
$\{\pm a+64j:0\le j<4\}$ for $a=8,24$. The depth-two parents of
each are disjoint, and so are the descendants. At every occupied
level each component is closed under negation and translation by
128, and at depth five also under $\tau$. Thus $C$ and $c$ add.
The children of a depth-five split come as an antipodal pair,
contributing zero to $C$ and two to $c$ if the inverse parent was
not split. Saturating $C,c$ at 7 and 17 preserves the two filters.

Enumerate the legal local choices, keeping net sizes from $-4$ to 24
since the other component has at most four retractions. Match
complementary net sizes and phases and require the two summed costs.
Local rows carry the product key, total population and signatures of
the symmetric cases defined below. Add exponents to get the global
product key. The code checks that local exponents lie in $[-16,15]$,
so six-bit signed digits with offset 32 are sufficient after joining.
Count by exact key. There are 47,147,009 nonempty left-right label
pairs giving 31,831,544 fourth-root classes and 69,731,202 giving
34,812,476 eighth-root classes.

For each type keep the $K$ largest classes, breaking ties by the
lexicographically smaller product key. Merge the six ranked streams
in descending order of population, breaking ties by fibre order in
the following table, stopping after $5K$ classes. The remaining
$2K$ classes are at $1,-1$. The counter replays the selected
populations from the component rows. Hashes accelerate lookup, with
full keys checked on collisions.

| Field | $g$ | $K$ | Fourth $u=1,3$ | Eighth $u=1,3,5,7$ |
|---|---:|---:|---|---|
| $p_1$ | 45 | 93,206 | 87,048 and 87,048 | 73,616, 73,022, 72,648 and 72,648 |
| $p_2$ | 14 | 299,593 | 266,888 and 266,888 | 244,606, 240,259, 239,662 and 239,662 |

A depth-five split set $A$ is uniquely recovered from the final
support by taking the parents of its depth-six sites. If that support
appears in two different orientations, $A$ is stable under two
reflections whose parameters differ by a nonzero multiple of 32
modulo 256. Their composition generates a group containing translation
by 128. Therefore every asymmetric case is exclusive. In a single
orientation each tree is counted only once, since the cut on each
path determines all splits.

For the sets $A=A+128$, store the full signature of the tree. It
consists of the depth-two retractions and the three split sets at
depths three through five. The levels are disjoint, and the signature
fits in 128 bits with exponent $j$ at bit $j/2$. Apply the odd
multiplier to the actual signature, then sort and count distinct
signatures, masking out the spare bits used to mark the gain index.
The allocated prefixes are checked to be nested. No fingerprint stands
in for a tree.

| $g$ | Six counts summed | Asymmetric | Distinct symmetric | Six-way union |
|---|---:|---:|---:|---:|
| 45 | 126,660,458 | 95,465,920 | 28,413,724 | 123,879,644 |
| 14 | 274,744,457 | 206,318,500 | 57,521,509 | 263,840,009 |

| $g$ | Opposite lower bound | Pole | Six-way union | Total | Total minus budget |
|---|---:|---:|---:|---:|---:|
| 45 | 748,139,140 | 206,572,786 | 123,879,644 | 1,078,591,570 | +4,849,746 |
| 46 | 738,511,530 | 204,092,962 | 122,058,811 | 1,064,663,303 | −9,078,521 |
| 14 | 1,520,933,592 | 385,998,762 | 263,840,009 | 2,170,772,363 | +23,288,715 |
| 15 | 1,458,206,684 | 371,048,320 | 252,790,011 | 2,082,045,015 | −65,438,633 |

A negative margin here means this lower-bound calculation did not
suffice. It gives no converse, even for the same eight fibres.

## Reproduction and proof boundary

~~~sh
python3 -B scripts/probes/probe_eighth_root_palettes.py --controls
python3 -B scripts/probes/probe_eighth_root_palettes.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/EighthRootPalettes.lean
~~~

The [Python replay](../../../scripts/probes/probe_eighth_root_palettes.py)
requires assertions. The short controls materialize 28 codewords and
one 8,192-site received word per prime, verify the ratios and product
labels in both fields and compare 324 joint and 138 further small
censuses. The full run needs a C++17 compiler supporting unsigned
128-bit integers and several GiB of memory. It recomputes all three
counts and checks the entire opposite histogram against a digest
from filtering only at the final join.

Lean checks pairing, fixed points, the binomial identities and the
rotation argument. [The scalar lift](../../../ArkLib/Research/ProximityGap/Frontier/TwoAnchorListWitness.lean)
applies given the finite quotient family and its capacity conditions.
The tree classification, production enumerations and their connection
to that family are written and executable evidence. No population count
is admitted as a Lean theorem.
