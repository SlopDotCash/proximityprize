# Summing the positive Taylor bands by Brion's formula

The [counter](../../../scripts/probes/fourth_order_lists/brion_bands.py)
computes the evaluation contribution from [Taylor compression](../../../scripts/probes/fourth_order_lists/taylor_compression.py)
for integers $W\ge1$ and $m,V,c\ge0$. Its function `H(m,W,V,c)` returns
$$
 \sum_{\substack{1\le M,y\le W\\0\le m+y-M\le V}}
 H(m+y-M,W,M,c,y).
$$
Add the sum of `base_layers` from
[the Monge verifier](../../../scripts/probes/fourth_order_lists/monge_planes.py)
separately for the local rank calculation. The algorithm below uses a bounded
number of integer and rational operations independent of the input magnitudes.
The bit lengths still depend on those magnitudes. This is a written counting
argument with executable checks. It supplies no Lean theorem.

## Two polytopes

Keep the uncompressed coordinate $x=L+i$ and put
$$
 t=m+y-M,\quad d=j+a+r,\quad z=j+2a+3r,\quad
 \ell=L-d=\max(0,\lceil(M-z)/4\rceil,\lceil(M-c-z+r)/3\rceil).
$$
Use six integer coordinates $(M,y,r,a,j,x)$ in the box
$[1,W]^2\times[0,c]\times[0,W]^3$. Impose
$$
 x\le t\le V,\qquad M+r\le W,\qquad M+a+2r\le W+c,
$$
$$
 x\ge d,\qquad 4x\ge M+3j+2a+r,\qquad 3x\ge M-c+2j+a+r.
$$
For **both** $U=W-2r-a$ and $U=2W-3r-2a-M$ impose
$$
 x\le U-d,\quad x\le2U-M-r+c-a-2j,\quad
 2x\le3U-M-r-2a-3j.
$$
These inequalities give exactly the compressed fibers $L\le x\le R$
before the weight cutoff. Indeed each upper bound increases with $U$,
so imposing both choices implements the smaller one. The box caps
$a,j,x\le W$ follow already from $d\le x\le W-2r-a-d$.

The weight is $i+2j+3a+4r=x+z-\ell$. Thus the discarded part is a
second polytope obtained by imposing just three additional inequalities
on $h=x+z-y$,
$$
 h\ge0,\qquad 4h\ge M-z,\qquad 3h\ge M-c-z+r.
$$
Indeed these are equivalent on the lattice to $h\ge\ell$. Subtracting
this second count handles the strict weight cutoff including ties.

## Enumerating the cones

Write each row as $A_s u\le b_s$ in code order, starting with $s=0$.
Increase every bound to $b_s+\epsilon^{s+1}$ for a sufficiently small
positive rational $\epsilon$. All lattice memberships are unchanged,
including for systems containing only some rows. For any six independent
rows and any seventh row, the slack of the seventh at the intersection
is a nonzero polynomial in $\epsilon$ because its own power occurs once.
There are finitely many such tests, so one choice realizes all the signs
given by the lowest nonzero coefficients.

Start with the perturbed box and clip by each remaining row. Each cut
avoids vertices. The survivors and the intersections of crossing edges
with the cutting plane give exactly the new vertices. In fact a new
vertex inside the relative interior of a face of dimension at least two
would still admit motion along that face in the cutting plane. Each
nonempty stage remains full dimensional and simple, since a crossing
edge gives five old independent equalities and the new transverse one.
Two distinct vertices share an edge precisely when their active index
sets share five rows. This proves the update in `vertices`. When the
ordinary slack vanishes, the earliest nonzero coefficient from the old
active bounds decides the sign, followed by the new positive perturbation
if necessary. The common vertices of the two perturbed polytopes have
identical active sets and cones and cancel in the difference.

For clarity, Brion's formula here expresses a polytope's lattice generating
polynomial as the sum of the rational generating functions of its vertex
cones. One proof starts with the alternating sum over all nonempty faces
$F$, including the polytope, of $(-1)^{\dim F}$ times the indicator of
the inequalities tight along $F$. This gives the polytope indicator.
At an interior or boundary point every term participates and the sum
is the Euler characteristic one. At an exterior point the omitted faces
form the union of the strictly violated facets with their subfaces.
That union is the first-hit surface viewed from the point. Every first
hit lies on a violated facet since at least one initially violated
inequality becomes tight last. Central projection onto a strictly
separating plane identifies that compact surface homeomorphically
with a convex set, so its Euler characteristic is also one.

Restrict this identity to lattice points. Each positive-dimensional face
term is invariant under some nonzero integer translation parallel to the
face, hence killed by the corresponding translation difference. Each
vertex cone becomes finitely supported after applying its six ray
differences, as seen explicitly below. Apply all these differences to
the identity at once, take Laurent polynomials and divide out the common
nonzero factors in the rational function field. This proves the formula
without a common convergence region for the cones.

## Exact evaluation of a vertex term

For the active matrix $R$ and original bounds $b$, put
$D=|\det R|$ and $B=DR^{-1}$. The tangent cone's lattice points are
precisely
$$
 u=B(b-s)/D,\qquad s\in\mathbb N^6,\qquad Bs\equiv Bb\pmod D.
$$
This uses integrality of the unperturbed left sides and bounds.
Write $B_i$ for column $i$ and $d_i=D/\gcd(D,B_i)$ for its order
modulo $D$. Each slack splits uniquely into a residue $0\le s_i<d_i$
and a nonnegative multiple of $d_i$. Increasing it by $d_i$ translates
$u$ by the integer ray $-d_i B_i/D$. The residue group generated by
the columns has size $D$ because the kernel of $s\mapsto Bs\bmod D$
is $R\mathbb Z^6$.

Specialize the monomial of $u$ to $\exp(\tau\lambda u)$ with the same
row $\lambda=(1,k,\ldots,k^5)$ for every vertex. Put $p=\lambda B$
and $q_i=d_i p_i$. The default $k=10^8$ ensures $p_i\ne0$ since
every cofactor is bounded in absolute value by $5!\,15^5<k$.
A nonzero column therefore has a lowest nonzero digit modulo $k$
after removing any leading powers of $k$. The program checks the
nonvanishing explicitly.

The desired count is the constant term of the sum, since the polytope
side is finite. For each vertex separately we can rescale $\tau=Dt$
without changing its constant term. Its rational generating function
then contributes the constant term of
$$
 \frac{\exp(t p b)
 \displaystyle\sum_{0\le s_i<d_i,\ Bs\equiv Bb\bmod D}
 \exp(-t p s)}{\prod_i(1-\exp(-q_i t))}.
$$
The numerator sum is computed by multiplication in the residue group,
adding $B_i$ to the group index for each successive power of
$\exp(-t p_i)$. The function `geometric` doubles a half-length sum
by adding its translate and includes the final term for odd length.

Store derivatives at zero through order six. Multiplication uses the
binomial rule and `shift` multiplies by an exponential. For each
denominator absorb the regular factor $210q_i t/(1-\exp(-q_i t))$,
whose derivatives are
$$
 (210,105q_i,35q_i^2,0,-7q_i^4,0,5q_i^6).
$$
The sixth derivative of the regularized product divided by
$6!\prod_i(210q_i)$ gives the required constant. All matrices come
from a fixed row list. The possible determinants, residue tables and
numbers of vertices are therefore bounded independently of $m,W,V,c$.

## Reproduction

Run with assertions enabled from the repository root.

```sh
python3 -B scripts/probes/fourth_order_lists/brion_bands.py
python3 -B scripts/probes/fourth_order_lists/brion_bands.py 8000 10600 24758 1248
```

The first command compares 46 small cases with the sum of
[`layer`](../../../scripts/probes/fourth_order_lists/taylor_compression.py)
over $M$. It also checks the larger example with two choices of $k$.
The second command returns $414990790548503978898$ for the positive
evaluation contribution alone.
