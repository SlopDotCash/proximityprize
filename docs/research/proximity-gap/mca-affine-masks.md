# A private coordinate in the cube of agreement sets

A family of binary masks can be enormous even if it has very few
degrees of freedom. For example, one could exchange disjoint pairs
of equal-sized blocks independently. But on a single received pair
each mask also carries a message. Three nearby masks can determine
a joint explanation. Each then needs a site where the explanation
fails, and such a site has to be private to that mask among the three.

There is more information in this observation than the exclusion of
individual triangles. Consider a binary word with many selected
neighbors. Even if the word itself is absent, its neighbors can
determine an explanation. At one of those neighbors the explanation
can fail on just the block pointing back to the word. Two such
explanations would have to coincide by interpolation. So each selected
mask **remembers at most one such center**. Counting from both ends
of that correspondence also works when a block exchange changes the
weight and the center could never itself be a witness.

## Result

Take the BLS scalar prime $p$, $n=2^{30}$, $k=2^{29}$,
$A=132\cdot2^{22}+g$ for $g=2451$ or $2452$, $J=A-k$ and
$B=\lfloor p/2^{128}\rfloor$. On any injective grid of size $n$,
fix received rows $u,v$ and $M$ distinct challenges $t_i$. On $S_i$
of size $A$ suppose that $u+t_iv$ agrees with $f_i$ of degree below
$k$, but that $u,v$ admit no joint explanation by two such polynomials.
One can always trim a larger bad witness to this size, retaining the
$k$ sites determining an attempted explanation and one site refuting it.

**Theorem.** If the affine dimension of the incidence vectors is at most
130 over $\mathbb F_p$, then
$$
M\le(9/80)2^{130}< B =154095187621958656428822154526901524485 .
$$
Thus for $M>B$ the matrix of differences from one incidence vector
has rank at least **131** over both $\mathbb F_p$ and $\mathbb Q$.
There are at least **132** nonconstant site patterns even after
identifying complements. This uses no assumption on poles, domain
symmetries, or optimality. It concerns the actual binary masks. The
[locator product space](mca-reciprocal.md) is a different space.

The proof below uses a small
[exact calculation](../../../scripts/probes/probe_mca_affine_masks.py).
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaAffineMasks.lean)
checks the abstract private-coordinate and counting lemmas and the
final budget comparison. The interpolation argument, concentration
bounds and rank induction are written mathematics.

## 1. Local geometry

Two identical masks would give a joint explanation by solving two
linear equations at each site. More generally, any two labels define
a line $F+TV$ through their messages. On the intersection of their
masks, $u=F$ and $v=V$. If a third mask shares at least $k$ sites
with both simultaneously, its message is on the same line. For any
collection on one line, each mask must have some discrepancy from
$(F,V)$, and it cannot share this discrepancy with another member.

Delete constant coordinates. Group sites whose incidence sequences
across the labels agree up to complementation. Orient the $N$ resulting
bits so that bit $j$ contributes $a_j+\nu_j$ hits at value one and
$a_j$ hits at zero, with $\nu_j\ge0$. These are counts of disjoint
physical sites. We have
$$
\sum_j\nu_j x_j=c,\qquad
\sum_j a_j\le n-A<31J,\qquad
\sum_j(2a_j+\nu_j)\le n<64J .
$$
The first equality is an **integer** equality. Grouping preserves
affine rank. Call a bit balanced if $\nu_j=0$.

Choose $t$ bits of equal imbalance $\nu$ with
$2\nu+3a_j\le J$ on each. Call a binary word marked if it is selected
or has at least three selected one-flip neighbors in these bits.
There is no condition on the other bits, which stay fixed under a flip.

**Claim.** A selected word $w$ has at most one marked neighbor.

If the neighbor is selected, their two labels determine a line
explaining $w$ off the flipped block. If it has at least three
selected neighbors, all those labels determine the same line. In
fact every triple among them shares at least $k$ sites. For $\nu=0$
at most three blocks are lost. For $\nu>0$, all selected neighbors
flip in the same direction by the integer equality. Starting from
any one of them, at most two of the three blocks lost can be on
their larger side. Thus the total loss is at most
$2\nu+3\max a_j\le J$. Two labels determine the line, so the triple
condition suffices for the whole collection.

For this second kind of neighbor, every site of $w$ outside the
flipped block is in at least one of the other selected masks on the
line. Again the line explains $w$ off one block. Lines obtained from
two different marked neighbors would therefore agree on at least
$A-2\nu-2\max a_j\ge k$ sites and be identical. Their two exceptional
blocks are disjoint, contradicting the discrepancy in $w$.

Write $P(b)=2^{-b}\binom b{\lfloor b/2\rfloor}$.
If $R$ unmarked centers are reached, counting incidences gives
$$
                         tM\le M+2R. \tag{1}
$$
For balanced flips $R\le 2^N-M$, giving density at most
$L(t)=\min(1,2/(t+1))$. For positive imbalance only centers of weight
$c+\nu$ or $c-\nu$ are reached. If there are $b$ positive weights
in total, either level has density at most $P(b)$ by the antichain
bound. Consequently for $t>1$ the full density is at most
$$
                          \frac{4P(b)}{t-1}. \tag{2}
$$
Here and below the full density is $M/2^N$.

A related bound uses the graph of selected double flips at $w$.
If two edges share a bit, the three selected masks determine one
line by the same loss estimate. Its discrepancy in $w$ lies in both
edges. An edge cannot have companions at both endpoints, because
these force distinct discrepancy blocks for the same line. This
makes the graph a star forest with at most $t-1$ edges when $t>0$.
The sum of squares of the one-flip counts is thus at most $(3t-2)M$
since two vertices at distance two have two common neighbors. This
gives an independent second-moment bound. The calculation uses (1).

## 2. The price of balanced coordinates

Fixing all other bits leaves a section of a cube of $z$ balanced
bits. Its density is at most
$$
 C(z)=\min\left\{L(\max(0,z-92)),
          \begin{cases}1/2& z\ge63,\\1&z<63.\end{cases}\right\}.
$$
At most 92 costs $a_j$ exceed $J/3$. If $z\ge63$ at least two
costs are at most $J/2$. On those two bits three selected corners
of a square are impossible. They would share $k$ hits, and the
corner adjacent to the other two would have no private site.

Conversely, if some such section has density at least $y>0$, the
sum of the balanced costs in units of $J$ is at least
$$
 U(z,y)=
 \begin{cases}
 \max(0,z-1)/2 & y>1/2,\\
 (z-\max\{0\le j\le z:L(j)\ge y\})/3& y\le1/2 .
 \end{cases}
$$
Indeed the first case allows at most one cost at most $J/2$ and the
second limits the number of costs at most $J/3$. All these arguments
can be applied in sections because the labels and genuine discrepancies
are retained.


## 3. One weighted equation

Assume $N=r+1$ where $r$ is the affine rank, and $b>0$ of the
weights are positive. Put $z=N-b$. The initial density bound is
$C(z)P(b)$, by first counting the possible positive-bit assignments
and then applying the balanced section bound. We improve this for
large $N$ by testing the hypothesis of full density at least $\rho$.

Let $m_*$ be the largest multiplicity of a positive weight. For each
possible multiplicity $m$, divide the $b$ positive bits into triples
of distinct weights, pairs of distinct weights and singletons. The
counts of triples and pairs are
$$
 (d,e)=
 \begin{cases}
 (\lfloor b/3\rfloor,0)&3m\le b,\\
 (b-2m,3m-b)&2m\le b<3m,\\
 (0,b-m)&b<2m .
 \end{cases}
$$
Sort the weights and deal them cyclically to $m$ groups in the last
two cases. No weight repeats within a group. In the first case set
aside the remainder modulo three and deal to $\lfloor b/3\rfloor$
groups. Write $f=b-3d-2e$ for the singletons.

Increasing weighted sum orders an unequal pair in a four-element
chain. For a triple $\alpha<\beta<\gamma$, take the chain
$$
0,\ \alpha,\ \beta,\ \alpha+\beta,\ \alpha+\gamma,\
\beta+\gamma,\ \alpha+\beta+\gamma
$$
and the separate singleton $\gamma$ at rank three. Every level of
weighted sum is an antichain in the product. A product of two chains
decomposes into chains symmetric about the middle rank by successively
removing the bottom row and right column of a rectangle. Iteration
proves the same for these products of disjoint symmetric chains. So
the positive-bit level has density at most $T_b(m_*)$, where $T_b(m)$
is the largest coefficient of
$$
             2^{-b}(1+Z)^{d+e+f}(1+Z^2)^{d+e}(1+Z^3)^d .
$$
Let $m$ now be the **first** multiplicity with $C(z)T_b(m)\ge\rho$.
If there is none we are done. Otherwise $m_*\ge m$. No monotonicity
assumption about the grouping is required.

Choose a weight $\nu$ with multiplicity $m_*$. If another positive
weight is not an integer multiple of $\nu$, fix all positive bits
except its bit and those of weight $\nu$. At most one value of the
exceptional bit permits an integral number of ones on the equal bits.
Hence the full density is at most $C(z)P(m)/2$, since $P$ is
nonincreasing. Set $h=b$ if this last bound is below $\rho$ and
$h=m$ otherwise. Then $\sum\nu_j\ge h\nu$.

Some balanced section must have density at least $\rho/P(b)$. The
remaining site budget for all positive bits in units of $J$ is
strictly less than
$$
                       x=64-2U(z,\rho/P(b)).
$$
Assume $0<2x<h$ and write $w=\nu/J$, so $2w<1$. Each equal bit
failing the local test costs more than $(2/3)(1-2w)$ in addition
to its imbalance. The number failing is less than
$$
                \frac{3(x-hw)}{2(1-2w)}\le 3x/2 .
$$
We may use $t=\max(0,m-\lfloor 3x/2\rfloor)$ equal light bits in
(2). When $t>1$ and $4P(b)<(t-1)\rho$, this refutes the proposed
density.

## 4. Affine rank induction

Let $D_r2^r$ upper bound the population at affine rank at most $r$
over $\mathbb F_p$. Use $D_0=1$. The elementary bound $D_r\le1$
comes from projecting onto a coordinate basis. When conditioning on
coordinates, regroup the remaining columns on each nonempty section.
All physical hypotheses survive this operation.

Here are two concentration facts used in the induction.

* A sum of $s$ independent fair bits with nonzero coefficients in
  $\mathbb F_p$ has point masses at most $P(s)$ for $s\le132$.
  More generally the mass of $j$ residues is bounded by the sum
  $H_s(j)$ of the $j$ largest binomial probabilities, padded by
  zeros. To see this, condition on the last bit. A set of $j$
  residues and its nontrivial translate have intersection size
  $i\le j-1$ for $0<j<p$. Summing first on the intersection and
  union gives at most $(H_{s-1}(i)+H_{s-1}(2j-i))/2$. By concavity
  this is at most $(H_{s-1}(j-1)+H_{s-1}(j+1))/2=H_s(j)$, the
  central interval form of Pascal's rule. The empty set is immediate,
  as are $j\ge s+1$ and the initial distribution.
* For two independent equations on $u$ active bits suppose every
  nonzero linear combination uses at least 18 bits. The column vectors
  in $\mathbb F_p^2$ are nonzero. A line containing $l\ge u/2$
  of them has $l\le u-18$. Project to the quotient by this line,
  then condition on the off-line bits to get a probability at most
  $P(l)P(u-l)$. Otherwise group $q=2\lfloor u/4\rfloor$ disjoint
  independent pairs. Indeed, list parallel classes consecutively
  and pair the first $\lfloor u/2\rfloor$ positions with positions
  $\lceil u/2\rceil$ further on, discarding surplus pairs.
  Fourier inversion on $\mathbb F_p^2$ bounds any atom by the
  mean absolute characteristic function. Drop unpaired factors
  of modulus at most one. Apply Hölder with exponent $q$ to the
  $q$ pairs. For one pair the two linear forms in a uniform frequency
  are independent uniform residues. The $q$th absolute moment of
  $(1+\exp(2\pi i x/p))/2$ is $P(q)$ by expansion, since $q$ is
  even and $p>q$. Thus this probability is at most $P(q)^2$.

Take the maximum of the following applicable bounds, capped at one.

1. For strictly smaller rank use $D_{r-1}/2$. Otherwise the rank
   is $r$. If $N=r$ the integer weight equality reduced modulo $p$
   forces all weights zero since $p>n$. Use $C(r)$.
2. If a shortest affine relation has support $s\le17$, the projection
   to that support has rank $s-1$ by minimality. There are no relations
   of lengths one or two after grouping, since a nonconstant affine
   function taking both bits to bits either keeps or interchanges them.
   Use $2P(s)D_{r+1-s}$ by fixing the $s$ bits and applying induction.
3. Otherwise if $N\ge r+2$, take any two nonbasis coordinates expressed
   in one coordinate basis. The union of these two equation supports
   has $19\le u\le r+2$ bits and projected rank $u-2$ exactly. The
   lower bound follows since a combination can kill a column. Use
   $4D_{r+2-u}$ times the largest applicable probability in the
   two-equation estimate.
4. The remaining case has $N=r+1$. If all bits are balanced use
   $2\min(P(18),C(N))$. Otherwise the weight equation has support
   $b\ge18$. Start at $2C(z)P(b)$. For $N\ge124$, test the smaller
   candidate bounds $9/80$ and $3/20$ in increasing order with
   $\rho$ equal to **half** the candidate, using Section 3. Retain
   the first justified improvement if one exists. The factor two in
   this case converts full cube density to $M/2^r$.

Run `python3 scripts/probes/probe_mca_affine_masks.py`. All comparisons
are rational. The largest contribution at rank 130 is the last case,
giving $D_{130}=9/80$. Rank over $\mathbb Q$ is at least rank modulo
$p$ by lifting a nonzero minor. Finally $N=131$ and rank 131 would
require all bits balanced, yielding $C(131)=1/20<B/2^{131}$.
This proves the site-pattern assertion as well.

The argument still permits large-rank families. In particular the
rank lower bound alone gives no contradiction for arbitrary received
pairs. The next question is how much of this binary information is
visible to the polynomial syndromes.
