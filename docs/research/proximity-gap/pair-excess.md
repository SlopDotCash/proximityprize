# Counting pairs of bad labels with unusually large intersections

The [Lean conversion](../../../ArkLib/Research/ProximityGap/Frontier/PairExcess.lean)
uses a bound on **joint** lists, available for interleaved Reed–Solomon codes
at twice the input width. A single joint pair of codewords can explain many
different scalar witnesses. We charge that pair for its contribution to a
second moment. This gives square-root dependence on the list cap when all
other parameters are fixed.

The starting points are [Manzur, §8](https://opencryptology.org/2026/2617.pdf#page=44),
[Huang and Zhang, Lemma 20](https://opencryptology.org/2026/3123.pdf) on
repeated hits, and the line argument of
[Bloemen and Garreta, Lemma 3.7](https://opencryptology.org/2026/2930.pdf#page=15).
The count here uses exact support intersections and the extra information in
a joint list. It does not require an RS polynomial representation.

## Statement

Fix a linear code $C$ of length $n$ with alphabet a finite vector space over
the challenge field. Fix received words $u,v$. Suppose at most $L$ ordered
pairs $(f,g)\in C^2$ agree with $(u,v)$ on at least $A$ common sites.
Let $M$ count distinct scalars $z$ such that some $h_z\in C$ agrees with
$u+zv$ on a support $S_z$ of at least $t$ sites with no joint explanation
on that support. Put $a=A-1$, $c=t-a$, $e=n-t$ and $D=t^2-na$.
For $1\le A\le t\le n$ and $D>0$,
$$
 D M^2\ \le\ ncM + ncL(e+1)^2.
$$
The theorem <code>from_joint</code> proves a cap $M\le r$ when the
inequality fails strictly at $r+1$.

Choose one witness per bad label. Keep $S_z$ and also trim it to any
$t$-set $H_z$. Trimming is only used to count intersections. Write $b_i$
for the number of trimmed sets containing site $i$. Cauchy–Schwarz gives
$$
 (Mt)^2\le n\sum_i b_i^2=n\sum_{x,y}|H_x\cap H_y|.
$$
Start with $a$ per ordered pair and $c$ extra per diagonal. If $x\ne y$
and the intersection has at least $A$ sites, the line through the two
chosen codewords has slope $g=(h_x-h_y)/(x-y)$ and intercept $f=h_x-xg$.
On the intersection $(f,g)=(u,v)$, so this is a member of the joint list.

On each line $h_z=f+zg$, each original $S_z$ contains a site where
$(f,g)$ disagrees with $(u,v)$. That site cannot be a hit of any other
label on the line. Fix one label. All others therefore use distinct sites
outside its $S_z$, giving at most $e+1$ labels in total. Charging $c$ for
all ordered pairs on each of the $L$ lines, even including diagonals, proves
the inequality. Nothing requires a common support for different labels.

## Application at the BLS scalar prime

Take $n=2^{30}$ and $L=\lfloor P_{\rm BLS}/2^{128}\rfloor$.
The [pinned bounds](pinned-list-floors.md) imply this joint list hypothesis
at every positive width $w$. Stack the two received arrays and each pair of
codewords in $2w$ rows. The map is injective and the common columns are
exactly the agreements. Use
[OutputSound.all_width](../../../ArkLib/Research/ProximityGap/Frontier/PinnedCappedList.lean)
and the profile-specific cap at most $L$. The stacking step is written.
Lean checks the conversion, including all four specializations under the
explicit joint list hypothesis.

Choose $t=1+\lfloor\sqrt{n(A-1)}\rfloor$. The first cap below is the least
integer upper bound given by the quadratic, expressed as a bit length. Lean
uses the common, weaker upper bound $2^{108}$. The last cap also uses RS
distance, as described below.

| Rate | Joint hits $A$ | MCA errors $e$ | Cap bits | $m$ | $j$ | Rich lines at most | Refined bits |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1/2 | 726,479,041 | 190,536,904 | 105 | 2 | 787,936,468 | 6 | 78 |
| 1/4 | 479,665,968 | 356,080,754 | 106 | 2 | 539,620,693 | 98 | 79 |
| 1/8 | 317,295,506 | 490,052,305 | 108 | 3 | 420,338,751 | 9 | 80 |
| 1/16 | 210,996,451 | 597,763,134 | 108 | 3 | 276,724,312 | 49 | 81 |

These count bits describe numbers of bad labels. The
[direct substitution into Manzur's estimate](short-residual-products.md#lists-and-the-cost-of-going-through-a-list-theorem)
with these large list caps already spends the BLS budget on the first term
at one error. Counting pairs avoids that loss, at the cost of requiring
the joint list and the positive square-root margin. All four radii remain
below Johnson and the first two are in unique decoding. The existing
[direct MCA proofs](full-prize-review.md) are stronger for RS.

### A distance refinement

Set $j=t-\lfloor e/m\rfloor>A$ with $j^2>n(k-1)$. Remove all labels whose
chosen line with another label has at least $j$ joint hits. Two distinct
joint codeword pairs agree in at most $k-1$ positions, so the same second
moment with no excess gives at most
$\lfloor n(j-k+1)/(j^2-n(k-1))\rfloor$ such lines. Charge $e+1$ removed
labels for each. On any remaining line with $J<j$ joint hits, every label
needs $t-J$ private sites. Hence there are at most
$1+\lfloor e/(t-J)\rfloor\le m$ labels. Use $m$ in place of $e+1$ in the
quadratic for the remaining population. This refinement is written.

Run [the integer probe](../../../scripts/probes/probe_pair_excess.py)
with <code>python3 -B scripts/probes/probe_pair_excess.py</code>. It checks
both sides of each root cutoff and also exhausts 625 normalized received
pairs over the five-element field at length five and dimension three.
That test sees 6,400 ordered off-diagonal pairs requiring the extra charge.
