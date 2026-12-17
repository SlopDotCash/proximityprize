# Two additional serving values for the first-prime eighth-rate list

For $n=2^{30}$, $k=2^{27}$ and the first named prime
$365375409332725729550921208179070755120141565953$, every smooth
coset has one word with at least **1,074,901,042** distinct messages
within **918,552,539** errors, at any positive interleaving width.
This exceeds the $2^{-128}$ budget by **1,159,218** and lowers the
[previous upper bound](pole-overlap-refinement.md) by one error.
The exact first failure remains open. This construction gives a list
bound only.

The extra agreements come from two fibres that previously held the
common zeros. A pair of complementary splits in the support tree
preserves a fourth-root value up to a sign. The sign is determined
by the number of unpaired splits. The two orientations can be used
together by excluding supports with a specific symmetry.

The [eight-fibre extension](eighth-root-palettes.md) now improves
both primes by combining products before assigning agreement sites.

## Capacity and a single received word

Keep the [negative-doubling supports](named-cubic-opposite.md#two-trees-on-the-same-support)
of size 36 in $\mu_{256}$ at path target 1, with expansion sum
$S=0\bmod 256$. Write $h=2^{22}$ and $\zeta$ for a generator of
$\mu_{256}$, and put $i=\zeta^{64}$. All four populations below avoid
the exponents $0,128,64,192$. For each support $T$ use
$L_T(Y)=\prod_{j\in T}(Y-\zeta^j)$ and the same quotient as in the
[third-fibre proof](quarter-fibre-reserve.md#one-common-remainder-and-one-received-word),

$$
 D=Y(Y^3-1),\qquad R=Y^{36}-2Y^3+Y^2+Y+1,\qquad Q_T=(R-L_T)/D .
$$

The common expansion phase gives $L_T\equiv Y^2+Y\bmod(Y^3-1)$
and $L_T(0)=1$, hence $Q_T$ is a polynomial of degree at most 31.
The four rows specify values of $Q_T$ shared by the messages in a
symbolic class. Distinct symbols may coincide in the field.

| Serving value of $X^h$ | Classes allocated | Distinct supports, at least |
|---|---:|---:|
| $-1$ | 110,376 | 832,660,206 |
| $1$ | 110,376 | 228,981,476 |
| $-i$ | 71,812 | 8,792,352 |
| $i$ | 38,564 | 4,467,008 |

Put $g=38$ and $K=\lfloor h/g\rfloor=110376$. In each row allocate
$g$ disjoint positions per class. The last two rows together use
$Kg\le h$ positions, leaving room for $h-1$ distinct common zeros
on those two fibres. Let $H$ be their monic vanisher. Send
$H(X)Q_T(X^h)$, of degree at most $32h-1$. Receive
$H(x)R(x^h)/D(x^h)$ on the ordinary fibres, zero at the common
zeros, and $H(x)$ times the class value at each allocated site.
Fill unused reserved sites arbitrarily. Each message agrees on at
least $36h+(h-1)+38$ sites. Its exact ordinary hit fibres recover
$T$, since $H$ does not vanish there and $D$ is nonzero there.
Rescaling the grid and repeating the scalar coordinate suffice for
all cosets and widths.

## Counting the two older populations

Use the [overlap census](pole-overlap-refinement.md#counting-the-intersection)
with both root bits fixed to zero. Write $C$ for the sum of the
absolute sibling occupancy differences and $c$ for the number of
selected sites whose inverse is absent. The pole row takes the
$K$ largest phase-zero pole patterns with $c\le16$. Their smallest
population is 1,074. They automatically avoid both roots.
The opposite row takes $C\le6$ and deletes **all** $c\le16$ supports
before ranking bins. The two rows are disjoint.

In a bin of $a$ opposite classes of common coarse size $w$, let $b$
be the total phase-zero count after deletion. Rank bins by $b/a$.
If only $s$ slots remain in the last bin, some $s$ classes give at
least $\lceil sb/a\rceil$ survivors, by removing the smallest class
repeatedly. No uniformity within a bin is assumed. There are 52,390,658
coarse classes before selection, 12,496,175,354 phase-zero supports,
and 35,098,438 deletions. The boundary uses 50 of 576 classes at
$w=18000$. The last two rows below require $C\ge7$ and $c\ge17$.

## Why a fourth-root class is constant

Depth zero consists of exponents 64 and 192. A split at even $j$
replaces $z=\zeta^j$ by the two roots of $Y^2-z^{-1}$. At $-i$
the locator value changes by the factor

$$
 R_-(z)=\frac{-1-z^{-1}}{-i-z}=\frac{1+z}{z(z+i)},\qquad
 R_-(z)R_-(i/z)=-1 .
$$

Start at all 16 depth-three nodes. This support has expansion sum
zero by negation symmetry. Undo some depth-two splits, only in pairs
for $\tau(j)=64-j\bmod256$. At available depth-three and depth-four
nodes choose arbitrary splits. At depth five split only complete
$\tau$ pairs and then stop. The net number of splits must be 20.
Every affected node is distinct from the four reserved sites.
The action of $\tau$ on these levels has no fixed point.

Record in a label $A$ just the unpaired depth-three and depth-four
splits. Each pair contributes a factor $-1$, also for the reciprocal
operation of undoing it. The net pair count is $(20-|A|)/2$. Thus
$A$ fixes $L_T(-i)$, hence $Q_T(-i)$. Each new split removes $j$
from the remaining expansion sum. Each pair has exponent sum 64.
The exact phase-zero test is therefore

$$
 \sum_{j\in A} j + 32(20-|A|) = 0 \pmod{256}.
$$

For the other orientation negate all exponents. The phase remains
zero, the reflection becomes $j\mapsto192-j$, and the value at
$i$ is fixed by the reflected label. Use only those original
supports whose depth-five split set is **not** invariant under
$j\mapsto j+128$. A support in both populations would be invariant
at that level under both reflections, hence under their composition
$j\mapsto j+128$. The split set is recovered uniquely from a
support by its expanded ancestors. This proves disjointness.

## Exact enumeration

The depth-three exponents separate into the two sets
$\{\pm a+64j\bmod256:0\le j<4\}$ for $a=8,24$. The respective
depth-two parents are exchanged by $\tau$. Their descendants
through depth five are closed within each component under negation,
addition of 128 and $\tau$. For each component enumerate the
retracted parents, the two unrestricted split levels and the
available final pairs. For each local label store a table indexed by

* the mask of retracted parents, using their mates on the second side,
* net split count,
* the two additive costs capped at 7 and 17,
* a bit for failure of antipodal symmetry of the depth-five splits.

For the opposite cost use the 63 quartets
$\{j,-j,128+j,128-j\}$, $1\le j<64$. Each contributes the absolute
difference between the occupancies of its two inverse pairs.
The final leaves come in sibling pairs so their opposite cost is zero.
Their pole cost is twice the number of depth-five splits without
the inverse split. A component cannot retract more than four parents,
so pruning a local size above 24 is safe.

Each side gives 75,527 labels and 28,064 distinct tables with phase.
Join only equal masks, complementary net sizes and compatible
phases, and retain both cost inequalities. An upper bound ignoring
the costs may prune pairs with fewer than 80 supports. Sum all
survivors for one orientation and only asymmetric survivors for
the other. A total of 113,160 classes reach 80. The largest $K$
have cutoff 80 and supply the last two rows of the table.
All products use exact integers.

## Verification boundary

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/FourthRootPalettes.lean)
checks the paired identity, the reflection obstruction, selection
within a tie, endpoint arithmetic and the actual list lift **given**
the quotient family, agreement and capacity hypotheses.
The support census and polynomial construction are external.
The [verifier](../../../scripts/probes/fourth_root_palettes.py)
rebuilds all histograms. Its short controls compare 324 small
joint censuses against independent support enumeration and check
24 words on two actual 8,192-point grids. The second grid is a
control for the identities and supplies no second-prime ceiling.

```sh
python3 -B scripts/probes/fourth_root_palettes.py --controls
python3 -B scripts/probes/fourth_root_palettes.py --fourth-only
python3 -B scripts/probes/fourth_root_palettes.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FourthRootPalettes.lean
```
