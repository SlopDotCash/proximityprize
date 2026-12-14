# A Gram moment for geometric progressions

Let $p$ be an odd prime and let $\chi$ be the quadratic
character extended by zero. Put
$$
 K_u(x,y)=\frac1H\sum_{j=0}^{H-1}\chi((x-u^j)(y-u^j)).
$$
For any fixed integer $r\ge2$ and $1\le H\le\sqrt p$ we have
$$
 \boxed{\quad
 \sum_{\substack{u\in\mathbb F_p^\times\\\operatorname{ord}(u)\ge H}}
         \ \sum_{x,y\in\mathbb F_p,\ x\ne y}|K_u(x,y)|^{2r}
       \ll_r p^{3/2}H+p^3 H^{-r}.
 \quad}                                                             \tag{1}
$$
The off-diagonal condition matters. The second moment of
a family of curve traces has a leading term of order $p^2$
before the tuple average. It cancels the row diagonal for
nearly every exponent tuple. The exception we must allow
is a reflection symmetry of the exponents.

This supplies the main estimate for the
[arbitrary row theorem](paley-geometric-adaptive.md).
The proof here is written. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyGeometricInertia.lean)
checks the coordinate argument for a family invariant
under the distance operators. We use the geometric
interpretation and trace bounds on paper.

The [finite check](../../../scripts/probes/probe_paley_geometric_gram.py)
verifies the parity calculation and the span generated
by the endpoint vector for all 3,906 asymmetric even
supports of size at least four with minimum zero and
maximum at most 13. It also checks the off-diagonal
expansion and the nonsplit projective changes of lifts
at seven small primes.

## The family attached to a tuple

Fix a tuple of $2r$ exponents in $[0,H)$. Let $A$ be its set
of exponents of odd multiplicity and suppose for now that
$A$ is nonempty and not invariant under reflection about the
midpoint of its extremes. Then $|A|=2g+2\ge4$. Consider the
smooth proper models
$$
           C_u:\quad y^2=\prod_{a\in A}(x-u^a)
$$
over the open subset of the multiplicative line where all
these branch points are distinct. There are $O_r(H)$ missing
geometric parameters on the projective line including zero
and infinity. We show that the geometric representation on
$H^1(C_{\bar u},\mathbb Q_2)$ at the geometric generic point
is absolutely irreducible.

### Divided inertia with simultaneous collisions

Over the geometric function field write $r_i=u^i$ for
$i\in A$. The Jacobian's two-torsion is
$$
 V=\{z\in\mathbb F_2^A:\textstyle\sum z_i=0\}/\langle\mathbf1\rangle,
$$
with nondegenerate alternating form induced by the dot
product. Choose a distinguished branch $*$. The classes
$W_i$ of branch $i$ minus branch $*$ correspond to $e_i+e_*$
for $i\ne *$, with the single relation $\sum W_i=0$.
To see the odd-degree model explicitly set
$$
 c=\prod_{i\ne *}(r_*-r_i),\quad
 Z=c/(x-r_*),\quad Y=c^g y/(x-r_*)^{g+1}.
$$
Then $Y^2=\prod_{i\ne *}(Z-b_i)$, $b_i=c/(r_i-r_*)$.

Since all the two-torsion is rational, $(\sigma-1)/2$ is an
integral operator on the Tate lattice for any geometric
inertia element $\sigma$. At a place of the geometric
parameter line, choose one reversing the square root of
a uniformizer. Write $v_{ij}=v(r_i-r_j)$,
$\lambda_i=v_{i*}$ and $s=\sum_{i\ne *}\lambda_i$.
We claim the reduction modulo two is
$$
 N_\sigma=\sum_{\{i,j\}\subset A}v_{ij}
                         (e_i+e_j)(e_i+e_j)^T                       \tag{2}
$$
on $V$, with unordered distinct pairs. Only the parities
of the valuations matter.

Indeed the action on $W_i$ can be computed by taking a
half of this point and subtracting it from its conjugate.
In the explicit description of halves in
[Zarhin, §§2–4 and Theorem 4.5](https://arxiv.org/pdf/1807.07008#page=11)
the nonzero coordinates are choices of $\sqrt{b_i-b_j}$.
A sign change at $j$ may be paired with one at the zero
coordinate $i$, so it adds $W_i+W_j$. These formulas are
Galois equivariant. Units have square roots in the strict
henselization since $p$ is odd. Thus the coefficient at
$j$ is the parity of
$$
                   v(b_i-b_j)=s+v_{ij}-\lambda_i-\lambda_j .
$$
For fixed $i$ there are $2g$ indices $j\ne i,*$.
The terms from $s+\lambda_i$ contribute
$(s+\lambda_i)W_i$ by the single relation. The terms
from $\lambda_j$ contribute the same multiple of $W_i$
and the sum of $\lambda_j W_j$ over $j\ne i,*$. The two
multiples cancel, giving
$$
 N_\sigma W_i=\sum_{j\ne i,*}v_{ij}(W_i+W_j)
                        +\sum_{j\ne i,*}\lambda_j W_j .
$$
In (2) the pair $\{i,*\}$ acts by zero on $W_i$,
whereas the pairs $\{j,*\}$ with $j\ne i,*$ contribute
exactly the second sum. This proves (2) on the generators. In particular the calculation
also accounts for the case when $*$ itself collides. It
does not require the colliding pairs to be disjoint.

### Why only reflection symmetry needs to be set aside

Relabel by subtracting the minimum exponent, and let $D$
be the largest new exponent. For $1\le d\le D$ write
$$
          L_d=\sum_{i,j\in A:\ j-i=d}(e_i+e_j)(e_i+e_j)^T,
$$
using the new labels. At a primitive $d$th root of unity
the original differences have valuation one precisely
for exponents whose distance is a multiple of $d$. Indeed
the distance is positive and smaller than $p$. Formula
(2) therefore gives $\sum_{d\mid k,\ 1\le k\le D}L_k$.
By descending induction, a space stable under these
operators is stable under every $L_d$.

Work over any extension of $\mathbb F_2$. Suppose there were
a proper nonzero common invariant subspace. Each $L_d$ is
self-adjoint for the induced form. Since $L_D=ww^T$ for
$w=e_0+e_D$, either the subspace lies in $w^\perp$ or it
contains $w$. In the latter case take its orthogonal
complement. We obtain a nonzero invariant space inside
$w^\perp$.

Represent each vector $z$ in it by $z_0=z_D=0$ and extend
with zeros outside the exponent set. The two endpoint
coordinates of $L_d z$ agree, hence
$$
                   z_d=z_{D-d}\qquad(0<d<D).
$$
Choose $k\in A$ with $D-k\notin A$, possible by asymmetry.
Every normalized vector then vanishes at $k$. Subtracting
the zeroth coordinate normalizes $L_d z$, so its coordinates
at $k$ and zero also agree before normalization. Thus
$$
                   z_d=z_{k-d}+z_{k+d}\qquad(0<d<D).
$$
If $z\ne0$ let $d$ be the largest index in its support.
The support lies in $[D-d,d]$ by reflection. But $k-d<D-d$
and $k+d>d$, a contradiction.

Finally any proper nonzero geometric invariant subspace on
the rational Tate module over $\overline{\mathbb Q}_2$
is defined over a finite extension by choosing a basis.
Its intersection with the extended lattice is saturated
and stable under each divided operator. Reduction modulo
the maximal ideal would give a proper nonzero common
invariant subspace as just ruled out. This proves absolute
irreducibility, also on the dual first cohomology.

## Summing the trace and removing the diagonal

On the smooth open set the first cohomology sheaf has
rank $2g$ and weight one. It is tame since the action on
its Tate lattice is trivial modulo two, so the image is
pro-$2$ and wild inertia is pro-$p$. The endomorphism sheaf
has weight zero. Its geometric invariants consist precisely
of the scalars by the irreducibility just proved. Moreover
the trace pairing identifies it with its dual, so the only
geometric coinvariants are also a single scalar copy with
trivial arithmetic action.

Write $S(u)=1+\sum_x\chi(\prod_{a\in A}(x-u^a))$.
There are two rational points at infinity, so $-S(u)$
is the trace on first cohomology. The endomorphism trace is
$S(u)^2/p$ by duality. Apply the
[trace and Euler characteristic formulas](https://www.math.columbia.edu/~calebji/Deligne-equidistribution.pdf#page=4)
to the endomorphism sheaf on this open curve. The trace
on compactly supported degree two is $p$. Degree zero
vanishes and degree one has dimension $O_r(H)$ by
tameness and the bound on omitted points.
[Deligne's weight estimate](https://people.math.ethz.ch/~kowalski/trace-functions-pisa.pdf#page=13)
bounds each eigenvalue there by $\sqrt p$ in absolute value.
This gives
$$
                \sum_{u\ {\rm smooth}}S(u)^2
                          =p^2+O_r(Hp^{3/2}).                       \tag{3}
$$
We use the linear dependence on the number of omitted
points here. The argument parallels the
[pencil proof](paley-prescribed-pencils.md#returning-from-the-trace-to-the-matrix)
but the number of possible singularities now grows.

For a tuple let $f_u(x)$ be the character of its full
polynomial with multiplicities. The corresponding summand
after expanding (1) and summing in the two row variables is
$$
                      \left(\sum_x f_u(x)\right)^2-\sum_x f_u(x)^2 .
$$
Restricting (3) to order at least $H$ removes $O(H^2)$
parameters and costs $O_r(pH^2)$ by the individual
square-root bound. The full sum in $x$ differs from $S(u)$
by $O_r(1)$ including the zeros of omitted even factors,
so the total change in the squares costs $O_r(p^{3/2})$.
The subtracted diagonal is $p-O_r(1)$ per parameter.
Consequently the leading $p^2$ cancels and the total cost
is $O_r(Hp^{3/2})$, using $H\le\sqrt p$.

Tuples with empty odd support number $O_r(H^r)$ by pairing,
and each costs at most $p^3$. A nonempty reflection-symmetric
odd support has even cardinality, so it consists of pairs
about one common midpoint. Choose twice the midpoint, one
exponent per pair, and pair the remaining positions. This
gives $O_r(H^{r+1})$ tuples. Each costs $O_r(p^2)$ by the
individual character bound. After division by $H^{2r}$ both
exceptional contributions are $O_r(p^3 H^{-r})$.
This proves (1).

## Two additional moments

For the local separation step of the arbitrary row argument
we also use
$$
              \sum_{u,x\ne0}|K_u(x,ux)|^{2r}
                    \ll_r pH+p^2H^{-r}.                           \tag{4}
$$
Indeed the factor $ux-u^j$ equals $u(x-u^{j-1})$ and
the total power of $u$ is even. With $A$ the odd support
as before, the new odd support is the symmetric difference
of $A$ and $A-1$. It is nonempty unless $A$ is empty.
For each nonempty support the
[surface estimate for signed gaps](paley-torus-uniform-arcs.md#a-surface-estimate-for-the-nonpaired-walks)
gives $O_r(pH)$ for this double character sum. In detail,
the square class on the split parameter plane is the product
of $x-u^d$ over distinct gaps $-1\le d<H$. Its cardinality
is even. The proof there uses only the number and diameter
of the gaps for the blowups and the rational fiber. Dropping
the even factors affects at most $O_r(p)$ points. The empty
support costs $O_r(p^2H^{-r})$ after averaging over tuples,
proving (4).

There is also a direct three-parameter consequence of (1).
For $v\ne0$ put
$$
 R(u,v,t)=H^{-1}\|(\chi(t+u^i-vu^j))_{0\le i,j<H}\|_{\rm op}.
$$
Then
$$
          \sum_{\operatorname{ord}(u)\ge H,\ v\ne0,\ t\in\mathbb F_p}
                     R(u,v,t)^{4r}\ll_r p^{3/2}H+p^3H^{-r}.         \tag{5}
$$
The normalized fourth trace bounds $R^4$. The diagonal
costs at most $1/H$. Apply Jensen to the remaining
squared Gram entries and use that for $i\ne k$ the map
$$
            (t,v)\longmapsto ((t+u^i)/v,(t+u^k)/v)
$$
is a bijection onto pairs of distinct labels. Now (1)
proves (5). Removing the order restriction from (5) would
fail in general. At $u=1$ alone the constant matrices give
$(p-1)^2$ to the moment. For example $H=\lfloor p^{1/4}\rfloor$
and $r>4$ make the right side $o(p^2)$.
