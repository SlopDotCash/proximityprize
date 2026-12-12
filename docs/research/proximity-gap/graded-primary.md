# A smaller primary charge at sixteenth rate

Let $n=2^{30}$ and $k=2^{26}$. On every injective grid over a prime
field at least as large as the BLS scalar field, every positive-width
list at **207,652,670** or more agreements has at most
$\lfloor p/2^{128}\rfloor$ members. Thus the first failing error count
is **at least 866,089,155**. This raises the [previous bound](coupled-incidence.md)
by 30,635. The following is a written proof using the same interpolation
and rank estimates, with an [integer and rational verifier](../../../scripts/probes/fourth_order_lists/graded_primary.py).

## Why return to the primary equation?

There are two ways to spend the budget. We can spend less for each
factor left after the second interpolation, or free more of the
budget for these factors by improving the first count. At the
previous optimum an extra quadratic factor of pair $(15,9)$ cost
too much. The savings below pay for that case. The primary
multiplicity can then decrease from 67 to 66. This changes the
degree allowance after compression, while leaving the original
linear system unchanged.

We retain total degree and derivative weight for every primary
exception. At a proper intersection, set the filtration caps
equal to the actual degree pair of the first equation. Homogeneity
then turns the mixed second derivative of the volume into a positive
linear expression in the second pair. This permits exactly the
enlargement of the second pair needed in the cofactor estimate.
The argument is specific to the proper cuts described below.

## The cost of solving a regular equation

Use the [degree and incidence conventions](coupled-incidence.md#4-filtered-incidence-and-actual-equation-degrees)
with $B=kn/A$, and $F_r$ the span of monomials in $c_0,\ldots,c_j$ of
degree at most $rD$ and weight at most $rW$, giving $c_i$ weight $i$.
Write $e(X)$ for the corresponding degree of a reduced irreducible
variety $X$, and $V_j(D,W)$ for the ambient degree in these $j+1$
coordinates. We use $D,W\ge1$.

Suppose a nonzero polynomial equation of order $h\le j$ and degrees
bounded by $(D,W)$ holds identically on a listed trajectory. At a
transcendental Taylor centre, work on the open set where its last
partial $S$ is nonzero. Compute Taylor coefficients recursively,
retaining $c_0,\ldots,c_j$ as the first $j+1$ outputs. When $j>h$
the recurrence can be run internally on just $c_0,\ldots,c_h$,
then the retained coordinates replace the corresponding outputs.
This recovers the given polynomial on each actual trajectory, and
the map to the first $k$ coefficients has finite fibres since it
retains every input.

For clarity, at offset $t\ge1$, $c_{h+t}$ can be written with
denominator $S^{2t-1}$, numerator degree at most
$1+(2t-1)(D-1)$ and numerator weight at most
$h+t+(2t-1)(W-h)$. Indeed an occurrence in slot $i$ at Taylor
offset $a$ has positive excess $b=i+a-h$ only if a later coefficient
is needed. Outside the isolated unknown linear term, each positive
excess is below $t$ and their sum is at most $t$. Thus the total
denominator exponent is at most $2t-2$, whether there is one
such term or more. Substitution adds at most $(2b-1)(D-1)$
to total degree and $a+(2b-1)(W-h)$ to weight for that occurrence.
Clearing to $2t-2$ and dividing by the leading partial proves the
bounds. The rescaling constants of ordinary derivatives are units
since all offsets are below the characteristic.

For a prefix of length $r$ the largest denominator exponent $N$ is at
most $2r-3$ if any denominator occurs. An affine condition on that
prefix clears to degree at most $1+N(D-1)\le2rD$ and, for $h\ge1$,
weight at most $r-1+N(W-h)\le2rW$. For $h=0$ the internal
recurrence uses only $c_0$, while the retained coordinates have
weight at most $r-1$. Prefixes that use no denominator satisfy
the same bounds. The [pinned incidence argument](pinned-incidence.md)
therefore charges a dimension-$s$ chart at most $e(X)(2B)^s$.

For a component in the zero locus of the equation choose a generically
nonzero last partial of least positive order and use its predecessor
as the regular equation. If all such partials vanish identically
on the component, descend to a nonzero coefficient polynomial in
fewer variables, which vanishes there too. This follows by Taylor
expansion in that last variable, since the degree is below the
characteristic. A constant cannot vanish, so the descent terminates.
Each chosen predecessor vanishes at the jet of each actual word on
the component. The transcendental centre ensures the corresponding
trajectory identity, since these derivatives and coefficients come
from equations over the original rational function field.
The remaining zero set of the generically nonzero separant is a
proper cut in $F_1$, of total degree at most $e(X)$. Iterate on the
lower-dimensional components. The charge including all strata is
bounded by $e(X)K_s$, where
$$
                         K_s=\sum_{i=0}^s(2B)^i.
$$

## The three exceptional sets

Use the [primary construction and its Frobenius compression](codimension-two-jets.md#compression-on-components-of-high-dimension)
with primary degree caps $(v,W)$ and multiplicity $l$. Put
$V=\lfloor 2v/l\rfloor$ and $T=\lfloor 2W/l\rfloor$.
Let $Z$ be the common zero locus of the primary kernel and all
its partials of order below $l$. All listed jets belong to $Z$.

1. Begin with one nonzero primary equation. On a component outside
   $Z$ in the sense of noncontainment, cut by a defining equation
   of $Z$ that does not vanish identically there. Keep components
   contained in $Z$ of dimension at least three for the next steps.
   After three proper cuts from the ambient space, the other jets
   are covered by surfaces of total degree at most $V_4(v,W)$, since
   each cut has level one. The original equation remains available
   on every such branch. The charge is at most $V_4(v,W)K_2$.
2. All relevant rational jets on the high-dimensional components
   satisfy the projected compressed equations, of caps $(V,T)$.
   Fix one such nonzero equation $H$. Its leading coefficient in
   $Y_4$ is a polynomial in the first four slots. Count its zeros
   **in those four slots** with their own order-at-most-three
   equation and recurrence. This step avoids the free fifth coordinate
   of the cylinder. A constant leading coefficient gives no zeros.
   The charge is at most $V_3(V,T)K_3$. Every factor omitting $Y_4$
   divides the leading coefficient.
3. For each irreducible factor $G$ of $H$ involving $Y_4$, take its
   **actual** total degree and weight $(d,w)$. On a proper
   intersection with a coprime second equation of actual pair $(a,b)$,
   use filtration caps $(d,w)$. The [filtered intersection bound](filtered-incidence.md)
   and homogeneity of degree five give
   $$
   e_3(V(G,Q))\le
    \frac{\partial_{d,w}\partial_{a,b}V_4(d,w)}{20}
    =\frac{a\,\partial_1 V_4(d,w)+b\,\partial_2 V_4(d,w)}5 . \tag{1}
   $$
   The left derivatives are directional and the right ones are
   coordinate derivatives. To see why the leading term still suffices
   in dimension three, use the Gaussian-binomial expansion of the
   two-cap count. The common denominator
   $(1-x)\prod_{i=1}^4(1-x^i)$ gives nonidentity roots pole order
   at most two. A nonempty subset adds at most one pole through
   a geometric sum, and the empty subset adds a factor linear in the
   degree cap. These terms are therefore $O(r^2)$ in either case. The degree-four and lower polynomial
   terms give at most order two after two finite differences, including
   at chamber boundaries where the truncated argument is bounded.
   The degree-five term gives the factor $3!/5!$. Inclusion of
   polytopes makes both first derivatives nonnegative. Thus we may
   now increase the second degree pair componentwise.

For each $G$ use the [second equation construction](codimension-two-jets.md#the-second-equation-on-each-factor).
If a compressed equation is coprime to $G$, use $(V,T)$ in (1).
For singular solutions of a factor common to every primary polynomial
with multiplicity at least $l$, use the separant with caps $(d-1,w-4)$.
Its regular solutions are exactly the type of residual solutions
handled by the auxiliary argument.

In the remaining case all compressed equations are divisible by $G$.
Take a primary polynomial of least $G$-multiplicity $r<l$. The
compression divisibility gives
$$
 \lceil l/2\rceil\le r\le\min(l-1,\lfloor v/d\rfloor,\lfloor W/w\rfloor).
$$
After division by $G^r$, the remaining polynomial has order at least
$l-r$ along every relevant high-dimensional component meeting the
regular locus of $G$. Use it or a projected compression coprime to
$G$, and multiply the chosen equation by $G_{Y_4}$ to include singular
solutions. The resulting simultaneous caps are
$$
 (d-1+\alpha(v-rd),\,w-4+\alpha(W-rw)),\qquad
                  \alpha=\min(1,2/(l-r)).
$$
For fixed $d,w$ the dependence of (1) on $r$ is a constant plus
$\alpha(C-rM)$ with $M\ge0$. This is monotone on either side of
$l-2$ separately. The two endpoints and the breakpoint if present
suffice.

Let $E(d,w)$ be the maximum of these bounds in (1) and put
$$
 \Lambda=\min\left(T\max_{d,w} E(d,w)/w,\quad
                    V\max_{d,w} E(d,w)/d\right),
 \qquad 1\le d\le V,\quad 4\le w\le\min(T,4d).
$$
Summing across the factors gives at most $\Lambda K_3$, by the
two additive degree budgets of $H$. Each component retains the
equation $G$ for the recurrence. In total replace the off-factor
summand of the coupled calculation by
$$
              V_4(v,W)K_2+(V_3(V,T)+\Lambda)K_3 . \tag{2}
$$

## Numerical certificate

Keep the [two rank supports](coupled-incidence.md#7-exact-production-inputs-and-numerical-conclusions)
unchanged at rate $1/16$. At $A=207652670$ use
$(m_4,W_4,v_4,l,b)=(2850,3734,8642,66,67)$ and
$(m,W,v,c)=(8000,10600,24754,1248)$ for the auxiliary source.
The source degree is at most the rank support degree, so the
larger rank bound is conservative. The linear limits starting at
weight four are $42,39,36,33,29,24,18,10$. The quadratic limits
starting at weight eight are $22,15,8$. The next-weight tests and
all split-factor tests use [the previous rules](coupled-incidence.md#6-couple-deletion-to-the-product-that-remains).

| Quantity | Exact value |
|---|---:|
| $V,T$ | $261,113$ |
| $\Lambda$ | $2092712878435/288$ |
| Primary contact margin | $58799759$ |
| Smallest quotient margin, at $(16,9,2)$ | $217376769846637506286$ |
| Maximizing residual pair | $(15,9)$ |
| Ceiling of the complete charge | $152366121390993977203088955364354510590$ |
| BLS list budget | $154095187621958656428822154526901524485$ |

The complete charge lies below budget. At one fewer agreement
the critical quotient test fails with these same parameters.
That test gives no lower construction. The opposite first-failure
bound at $p<2^{256}$ is still 1,002,438,657 errors on smooth grids.

The [Lean arithmetic check](../../../ArkLib/Research/ProximityGap/Frontier/GradedPrimary.lean)
recomputes the ambient volumes and the displayed ceiling on supplied
rank, moment, proper-intersection and maximizing-cell data.
The [arithmetic controls](../../../scripts/probes/fourth_order_lists/test_graded_primary.py)
check derivatives, cofactor maximization, source loss and the
failure of inflating both actual degree directions. Run from the repository root.

```sh
python3 -B scripts/probes/fourth_order_lists/test_graded_primary.py
python3 -B scripts/probes/fourth_order_lists/graded_primary.py
```
