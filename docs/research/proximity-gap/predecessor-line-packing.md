# Four collinear predecessor witnesses force a cubic partition

Let $n=2^{30}$, $k=2^{29}$, $e=2^{28}-1=3\ell$, $\ell=89{,}478{,}485$.
On the order-$n$ subgroup of a prime field with $p>48n^2$, suppose
a received pair has $M\ge e+2$ bad affine parameters at $e$ errors.
Consider the points consisting of the parameter and its degree-$<k$
decoder.

* If $M=e+2$, every affine line contains **at most three** of the points.
  A cover therefore requires at least **89,478,486** lines.
* If $M=e+3$, every line contains **at most two**. A cover requires at
  least **134,217,729** lines.

The [previous line estimate](rate-half-predecessor-rich-lines.md)
required at least 6,391,321 lines. The new argument uses the site
frequencies forced by the apolar locator. It does not exclude the two
remaining populations themselves.

## Input from the locator

Use the [predecessor hypotheses](mca-apolar-reconstruction.md#setting-and-inputs)
and the [site counts](mca-apolar-reconstruction.md#two-facts-about-the-locator)
as in [the small-sample reconstruction](mca-small-sample.md#1-projections-and-differences).
There are only the two populations above. Every decoder has an error
support $D_i$ of size exactly $e$. Every active site occurs at least
$h=\ell-1$ times, and for $M=e+3$ it occurs exactly $h=\ell$ times.

For a pair $i\ne j$ let $U=D_i\cup D_j$, $|U|=e+r$. The block
$B=\{k:D_k\subseteq U\}$ consists precisely of the labels on the line
through this pair. Indeed their lifted errors are affine-linear along
the line. Conversely any third lift on $U$ equals the affine combination
with its syndrome, by independence of every $2e+2$ syndrome columns.
This also identifies affine collinearity of decoders with that of the
lifts. A coordinate in $U$ vanishes at most once on this line. Thus,
writing $d=|B|$,

$$
                       (d-1)r\le e.                         \tag{1}
$$

There is an outsider by the elementary $e+1$ line cap in the previous
estimate. Any outsider $k$ has $|D_k\cup U|\ge 2e+3$, since otherwise
the same syndrome independence would put its lift on the line.
In particular $r\ge3$ and $|D_k\cap U|\le r-3$. Counting incidences on
$U$ gives

$$
             (e+r)h\le de+(M-d)(r-3).                     \tag{2}
$$

## The packing step

Call a block tight if $r=3$. If $d\ge4$, (1) gives $r\le e/3$.
For $4\le r\le12$ use $d\le1+e/4$. For $13\le r\le e/3$ use
$d\le(e+e/3)/13$. In each interval substitute that constant upper
bound into $de$ and replace $M-d$ by $e+3$ in (2). The right side
minus $(e+r)(\ell-1)$ is affine with positive slope. Even at the
right endpoint it is strictly negative. Therefore $r=3$.

Now $\ell\le d\le\ell+1$ by (1) and (2), since
$(e+3)(\ell-1)=e\ell-3$. Every outside support is **disjoint** from
$U$. In the remainder the site frequencies are unchanged, so (1) and
(2) apply internally with the remaining population $m$ in place of $M$.
Here $2\ell+1\le m\le2\ell+3$.

Fix a remaining support $D_a$. Its intersection sizes with the remaining
supports sum to at least $e(\ell-1)$. If all other intersections had
size below $\ell$, this sum would be at most
$e+(2\ell+3)\ell<e(\ell-1)$. Choose another support meeting it in at
least $\ell$, giving $r'\le2\ell$. If its block had size at most three,
then

$$
   (e+r')(\ell-1)\le 3e+(2\ell+3)(r'-3).
$$

This fails even at $r'=2\ell$, where the right side minus the left side
is largest. Hence there is a second tight block, disjoint from the first.

One can continue on any grid satisfying these inputs. After removing
the second block between $\ell$ and $\ell+3$ labels remain. Repeating
the small-remainder argument gives a third tight block. At most three
labels could then be left, impossible for a nonempty remainder since
each used site needs at least $\ell-1$ occurrences. The three sizes
are $\ell+1,\ell+1,\ell$ or $\ell+1,\ell+1,\ell+1$. In each block
the three sites omitted by a label are disjoint from the triples omitted
by all other labels of the block.

## Why the subgroup rules it out

The joint core of the affine decoder line through $i,j$ is exactly
the complement of $U$, so the slack there is $r$. Apply the
[two-line estimate](rate-half-predecessor-rich-lines.md#two-lines-of-slack-three)
to the first two tight blocks. Dividing the two coefficient differences
by the common-core vanisher gives a rational map of degree three.
The three omitted sites per label give disjoint full fibers. The
off-diagonal collision bound in that estimate limits each block to
$2n^{2/3}=2{,}097{,}152$ labels. This contradicts $d\ge\ell$.
This is the only use of the smooth subgroup in the packing argument.

## The small blocks that remain

With $d\le3$, (1) and (2) give the following refinements.

| Population | Block size | Possible slack |
|---|---:|---:|
| $e+2$ | 2 | $r\ge134{,}217{,}727$ |
| $e+2$ | 3 | $r=134{,}217{,}726$ or $134{,}217{,}727$ |
| $e+3$ | 2 | $r\ge134{,}217{,}729$ |
| $e+3$ | 3 | impossible |

For instance the last row would give $(e+r)\ell\le er$, so $2r\ge e$,
whereas (1) says $2r\le e$ and $e$ is odd. At $M=e+2$ a three-label
block has exactly $e-2r$ common sites, either three or one. In the
three-common-site case, the gap in (2) is exactly **three**. This gap
equals the sum of the site loads above $\ell-1$ on $U$ plus the
outsiders' intersection shortfalls below $r-3$. Thus all but at most
three outsiders make a union of size exactly $2e+3$ with $U$.

## Verification boundary

[PredecessorLinePacking.lean](../../../ArkLib/Research/ProximityGap/Frontier/PredecessorLinePacking.lean)
proves the two-block implication from the finite support hypotheses,
including the double count, restriction to the remainder and dense
pair selection. It also checks the small-block cutoffs and deficit.
The apolar input, third-block iteration and subgroup collision
application above are written arguments.

Run `python3 -B scripts/probes/probe_predecessor_line_packing.py` for
the numerical checks and both cubic controls. The known
[order-73 field example](../../../scripts/probes/probe_cubic_apolar_witness.py)
and an order-397 field locator family each give exactly three disjoint
tight blocks, both before and after dropping a label. These controls
use nonsmooth grids and test why the last geometric step matters.
