# Shared value and derivative constraints for a fixed product

At half rate and **549,453,857 agreements**, every nonidentity
conjugate-anchor product has at most **14 unordered representations
by distinct members**, and at most **15** including repetitions.
The other three rates admit stronger degree tests for an individual
product and smaller exceptional sets of translations for large lists.

Use the [pair-product setting](list-pair-products.md) at $n=2^{30}$,
$k=n/q$, $D=k-1$, with an injective grid over a sponsor prime field
and any positive width. Let $L$ distinct messages have at least $A$
agreements each with a common received word. Work over $K=\mathbf F_p$
or the packed field $\mathbf F_p(T)$. Fix conjugate anchors
$\alpha,\bar\alpha\in\mathbf F_{p^2}\setminus\mathbf F_p$ and a common
translation $b\in K[X]$ of degree at most $D$. Remove the at most
$\lfloor n/A\rfloor$ messages with constant $f-b$, leaving $N>0$.
The uniform expansion results in [the companion argument](anchor-triples.md)
use the same repeated-hit observation. Here the main question is how
many pairs can share a **specified** label.

Sections 6 and 8 of [The abc conjecture](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf)
in the [December 12 release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md#december-12-2026)
motivate keeping several local coefficients together and separating
common constraints from those depending on a label. The arguments
here use polynomial identities in the given characteristic and do
not assume any arithmetic theorem from that manuscript.

## A two-coordinate packet

Put
$$
 U_f=\frac{2(f-b)-\alpha-\bar\alpha}{\alpha-\bar\alpha},\qquad
 v_f=\frac{U_f-1}{U_f+1}.
$$
Write $y_x$ for the same affine normalization as $U_f(x)$ applied
to the received symbol at $x$. Thus $y_x\ne\pm1$. For a product
$Z=v_fv_g$ write
$$
 \frac{1-Z}{1+Z}=\frac{U_f+U_g}{U_fU_g+1}=\frac PQ
$$
in lowest terms with $Q$ monic. All factors have value one at
infinity. As in the [fixed product argument](list-pair-products.md#one-nonidentity-product),
each unordered representation determines a nonzero polynomial $H$
with $U_f+U_g=HP$ and $U_fU_g+1=HQ$. The sum and product recover
the pair from $H$. For $Z\ne1$ we have
$$
 \deg H\le J=\min(D-\deg P,2D-\deg Q)\le D.
$$
For $Z=1$ use $P=0,Q=1$, with $\deg H$ potentially as large as $2D$.

Holding $y_x$ constant as $X$ varies gives
$$
 (U_f-y_x)(U_g-y_x)=H(Q-y_xP)+y_x^2-1.
$$
If $m_x$ members hit, counting a repeated member twice, the left side
vanishes to order at least $m_x$ at $x$. When $m_x>0$, the factor
$Q-y_xP$ is a unit there and
$$
 H\equiv(1-y_x^2)/(Q-y_xP)\pmod{(X-x)^{m_x}}.
$$
This prescribes one coefficient of $H$ for a single hit and two
for a double hit. For distinct unordered representations of $Z$,
$$
 \sum_x\min(m_x,m'_x)\le\deg(H-H')\le\max(\deg H,\deg H').       \tag{1}
$$
At sites with $Z(x)=((y_x-1)/(y_x+1))^2$, cancellation forces
every actual hit to be double. Elsewhere every hit is single.
Hence whenever both representations hit, their actual counts agree.
Even for independently selected subsets of hits with counts $j_x,j'_x$,
the left side of (1) dominates $\sum_x\sqrt{j_xj'_x}$.

## Pointwise bounds

For a nonidentity label take $m$ distinct unordered representations
each having two different members. The real vectors with entries
$\sqrt{m_x}$ have squared norm at most $2A$ after scaling each down
to squared norm exactly $2A$. Their inner products are at most $J$.
Indeed the unscaled vectors satisfy this by (1). At most $D$ sites
per representation have double hits by the degree of $f-g$.
If the scaling factor is $s\le1$, the coordinate sum after scaling
is at least the original sum times $s^2$, hence at least
$K_*=2A-(2-\sqrt2)D$. Cauchy–Schwarz on the sum of the vectors gives
$$
 m^2K_*^2\le n(2Am+m(m-1)J),\qquad
 m\le\left\lfloor\frac{n(2A-J)}{K_*^2-nJ}\right\rfloor
 \quad(K_*^2>nJ).
$$

| Rate | Agreements $A$ | Previous degree limit | Largest integer $J$ with $nJ<K_*^2$ |
|---:|---:|---:|---:|
| 1/2 | 549453857 | 294191174 | 573050682 |
| 1/4 | 278921215 | 78004223 | 149456430 |
| 1/8 | 142606335 | 21233663 | 39748217 |
| 1/16 | 71303167 | 5308415 | 9937054 |

At half rate the last limit exceeds $D$. Integrality strengthens the
bound there. Suppose $m=15$, keeping all actual hits. Let $S,T$ count
single and double sites summed over representations. Thus
$S+2T\ge2Am$ and $T\le mD$. At a site used by $a$ representations,
the sum of their ordered off-diagonal overlaps is $a(a-1)$ on a
single site and $2a(a-1)$ on a double site. With $s_0=222/11$,
for all integers $0\le a\le15$ we have
$$
 a(a-1)\ge s_0a-112,\qquad 2a(a-1)\ge28a-112.
$$
Each site uses only one inequality. Summing and using $2s_0>28$
gives
$$
 m(m-1)D\ge s_0 S+28T-112n
 \ge m(2s_0(A-D)+28D)-112n .
$$
The right side exceeds the left by $1124297602/11$. Any larger
collection contains fifteen, so there are at most fourteen.
At most one repeated-member representation can be added since
$v_f^2=v_g^2$ forces $v_f=v_g$ by normalization at infinity.

## Exceptional translations for over-budget lists

Fix the anchors and $b_0$ of degree at most $D$. Assume
$L>\lfloor p/2^{128}\rfloor$, so $L\ge B+1$ with
$B=\lfloor P_{\rm BLS}/2^{128}\rfloor$. Call $b$ exceptional if the
number of distinct products is at most $cN^2$ after its removals.
These caps improve [the earlier translation bounds](list-pair-tails.md)
at the same thresholds. The half-rate uniform bound in
[the companion argument](anchor-triples.md) already exceeds $0.21$
for every translation of an over-budget list.

| Rate | $c$ | Lower bound $h_0$ below | At most in $b_0+K$ | $d$ | At most in $b_0+K[X]_{\le d}$ |
|---:|---:|---:|---:|---:|---:|
| 1/4 | 0.15 | 43553780 | 4 | 786480 | 4 |
| 1/8 | 0.08 | 12781679 | 9 | 387496 | 11 |
| 1/16 | 0.04 | 3491740 | 17 | 73800 | 24 |

### Mean degree needed for cancellation

Choose exactly $A$ hits per message. Draw two independent uniform
remaining messages $F,G$ and independently resample the ordered pair
conditional on its product $Z$. Put $W=\sum_x\sqrt{j_xj'_x}$.
At a site with selection frequency $y$, the first count is binomial
with two trials. By conditional independence and Jensen,
$$
 \mathbb EW\ge\sum_x(\mathbb E\sqrt{j_x})^2
 \ge n(2z-\delta z^2)^2,\qquad z=A/n,\quad\delta=0.58578644 .
$$
Indeed $2-\delta<\sqrt2$. For the last step the tangent remainder
for $(2y-\delta y^2)^2$ at $z$ equals
$(y-z)^2((2-\delta(y+z))^2-2\delta z(2-\delta z))$.
The bracket decreases on $[0,1]$ and is nonnegative at one.

Put $X=\deg H$ on nonidentity products and zero otherwise, and
$h_b=\mathbb EX$. Always $0\le X\le D$. Let $X'$ be its resampling.
For each integer level $i=1,\ldots,D$ the probability that both
reach $i$ is at least $\Pr(X\ge i)^2$, by conditional independence.
Thus $\mathbb E\min(X,X')\ge h_b^2/D$. By (1), $W$ is at most
$\max(X,X')$ except for identity products or identical unordered
pairs, when it is at most $2A$. The identity has probability at
most $1/N$ since the first member fixes the other. Identical ordered
pairs have probability equal to the number of products divided by
$N^2$ by [conditional resampling](list-pair-products.md#resampling-at-fixed-product).
Hence identical unordered pairs have probability at most $2c$.
Writing $N_*=B+1-\lfloor n/A\rfloor$ gives
$$
 2h_b-h_b^2/D\ge n(2z-\delta z^2)^2-4Ac-2A/N_* .
$$
The left side increases through $D$. Substitution of the table's
$h_0$ gives a strict reverse inequality, proving $h_b>h_0$.

### Moving the charge to roots of message differences

At each finite geometric point $a$ and level $i\ge1$ let $u,v$ be
the fractions of the **original** list with $f-b$ congruent to
$\alpha,\bar\alpha$ respectively modulo $(X-a)^i$. These two groups
are disjoint. The multiplier degree counts opposite-anchor matches
through each level by the [gcd identity](list-pair-tails.md#small-product-counts-require-opposite-anchor-roots).
Thus the sum of $2uv$ over levels and points is at least
$h_b(N/L)^2$. The groups contribute only off the grid.

Transfer the mass $2uv$ to ordered pairs in the two **equal** anchor
groups. When $u\ge v$ put $v^2$ in the smaller square and $2uv-v^2$
in the larger, swapping if necessary. The larger allocation fits
since $(u-v)^2\ge0$. Thus a group of frequency $t$ with opposite
group of frequency $w$ receives mass
$$
 f_t(w)=t^2-(t-w)_+^2,\qquad x_+=\max(0,x).
$$
Give each ordered pair at this point and level an auxiliary unit
interval, the same for all translations. In the $\alpha$ square
use a prefix of length $f_t(w)/t^2$ of every interval, in the
$\bar\alpha$ square a suffix of that length. Skip empty groups.
Delete diagonal pairs, losing at most
$2D/L$ in total since each message has at most $D$ roots with
multiplicity per anchor and neither difference is identically zero.
Hence each exceptional translation selects mass at least
$$
 h=h_0(N_* /(B+1))^2-2D/(B+1).
$$

The common universe consists of the off-grid roots of $f-g$ with
their levels for all distinct ordered pairs, each atom of mass
$1/L^2$. Its total mass is at most
$$
 R=D-A^2/n+(A-D)/(B+1).
$$
Indeed the total degree contributes at most $D(1-1/L)$, and selected
grid overlap contributes at least $A^2/n-A/L$ after removing the
diagonal by Cauchy–Schwarz. This retains the positive diagonal
correction. Each atom carries uniform measure on its interval.

For two distinct translations in the indicated space of perturbations,
a shared atom requires their difference to equal one of
$0,\alpha-\bar\alpha,\bar\alpha-\alpha$ through that level. Each
condition costs at most $d$ point-level choices because the nonzero
anchor differences lie outside $K$. For zero difference the shared
mass at a level is at most $2uv\le1/2$.

For either nonzero difference exactly one anchor residue class is
shared, with opposite orientations in the two translations. The
other two classes differ by twice the anchor difference, nonzero
in odd characteristic. Thus if the shared frequency is $t$ and the
two remaining frequencies are $u,v$, then $t+u+v\le1$. Before
deleting diagonals the prefix and suffix intersect in mass
$$
 (f_t(u)+f_t(v)-t^2)_+
 \le \left(t^2-\frac{(3t-1)_+^2}{2}\right)_+\le\frac17 .
$$
The first bound uses concavity and monotonicity of $f_t$, replacing
both arguments by $(1-t)/2$. For $t\le1/3$ the middle expression is
at most $1/9$. Above $1/3$ the quantity before taking the positive
part is $1/7-(7/2)(t-3/7)^2$. The local maximum occurs at
$(t,u,v)=(3,2,2)/7$, with two allocations of $8/49$ inside a square
of mass $9/49$. Deleting diagonals only decreases the intersection.

Thus the total intersection has mass at most
$e=(1/2+2/7)d=11d/14$, zero for constant shifts.
Trim each selection to mass $h$. Cauchy–Schwarz
on the sum of the indicators of any $m$ such selections gives
$$
 m^2h^2\le R(mh+m(m-1)e),\qquad
 m\le\left\lfloor\frac{R(h-e)}{h^2-Re}\right\rfloor
 \quad(h^2>Re).
$$
This proves the caps even over infinite $K$.

## Scope and verification

Few representations per label do not bound the number of labels.
In fact over infinite $K$ vary $b$ by a constant. As rational
functions of that constant, the numerator roots of each product
record the two messages shifted by one anchor and the denominator
roots record the other shift. There is no cancellation since the
anchor difference lies outside $K$. Thus distinct unordered pairs
give different rational functions. Outside finitely many constants
all pair labels are distinct. The [unrestricted first failure](grand-list-experiments.md)
remains open.

The [checker](../../../scripts/probes/shared_product_packets.py)
verifies the production inequalities with integers and fractions.
It checks the interval allocations for all triples of disjoint
group sizes in populations of one through 20, including the
seven-member equality case before diagonal removal.
It also exhausts nonconstant polynomials of degree at most two over
$\mathbf F_5$ at anchors $\pm\sqrt2$. In unscaled coordinates the
reduced fraction uses $(f+g)/(fg+2)$, and the constant in the packet
identity becomes $y^2-2$. This finite control checks 64560 value
identities, 7440 derivative identities and 540 pair overlaps for
nonidentity products. Run with assertions enabled.

    python3 -B scripts/probes/shared_product_packets.py
