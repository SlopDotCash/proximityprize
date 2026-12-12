# Counting the curves forced by the entire auxiliary space

With $P=\binom n{k+1}/n$, $n\mid p-1$ for a prime $p$, and
$k/n\in\{1/2,1/4,1/8,1/16\}$, the maximum joint list satisfies
$$
               p\ge n^{5/3}\quad\Longrightarrow\quad
               L(k+2)=O(P n^{-3/2}).                         \tag{1}
$$
This holds on every multiplicative coset of size $n$ uniformly
over the centre and every positive interleaving width. It is a
written asymptotic bound. It does not give a numerical sponsor
endpoint at $2^{30}$.

Use the [four-error surface](four-error-surface-punctures.md)
and the [four-coordinate curve estimate](four-error-curve-wronskian.md).
We make two changes. First, a curve occurring to high multiplicity
in a generic auxiliary polynomial is forced to that multiplicity
in the entire solution space. Differentiating transversely to all
such curves lets us estimate their total degree by the number of
Taylor constraints. Second, integrating the character estimate
removes the logarithmic loss in the exceptional messages.

## 1. The auxiliary space

Use $x,y,z,w$ for the four ordered roots in a column, writing $y$
here for the second root. We assume the column has a retained tuple.
The two locator equations determine $x+y,xy$ rationally from $z,w$,
and $z+w,zw$ rationally from $x,y$, on an open set containing all
retained tuples. All these rational functions have absolutely bounded
degree. Both root pairs are distinct and all four sites are nonzero.

Let $C$ be the constant for the inverse Jacobian in the surface
argument. Choose
$$
 B=\lfloor n^{5/16}\rfloor,\qquad A=\lfloor n/(8CB)\rfloor,
 \qquad D=\lfloor n^{9/16}\rfloor,\qquad N=C_1 n B
$$
with $C_1$ a sufficiently large absolute constant. Let $V$ be the
space of rational functions of $z,w$ spanned by
$$
 z^{ni}w^{nj}\left(x^{a+nk} y^{b+nl}
                  +x^{b+nl} y^{a+nk}\right)
           \quad (0\le a,b<A,\quad 0\le i,j,k,l<B).          \tag{2}
$$
Here $k,l$ in (2) are local indices. By the independence proof in
the surface argument, $\dim V\gg A^2 B^4\gg N^2$. There is one
common denominator, a power of the chart denominator, nonzero at
all counted points, giving polynomial numerators of degree at most
$N$. The subspace $V_0$ obtained by imposing all the Taylor
constraints has
$$
               \operatorname{codim}_V V_0\ll D^2 A^2=o(N^2).
                                                                    \tag{3}
$$
Indeed $D=o(A)$, $4CAB<n$, and $A+nB<p$ for large $n$.
Every numerator from $V_0$ has multiplicity at least $D$ at
every projected counted point.

Put $d=\lceil D/2\rceil$. We can choose a nonzero numerator $Q$
from $V_0$ so that every irreducible factor of multiplicity at least
$d$ divides **all** the numerators to at least that multiplicity.
To verify this, divide the linear system by its common gcd. If the
remaining space has dimension one its generator is constant.
Otherwise choose two coprime members $P_0,P_1$ by first fixing a
nonzero one and avoiding divisibility by each of its finitely many
factors. The rational function $P_0/P_1$ is nonconstant and has a
nonzero first partial, since the degrees are below $p$. For example
in a variable on which it depends, the reduced one-variable rational
function cannot be a function of the $p$th power by degree.
Every repeated factor of $P_0+tP_1$ divides the fixed nonzero
polynomial $P_1\partial P_0-P_0\partial P_1$, and a given factor
can occur at only one $t$ by coprimality. Avoid those finitely many
parameters and any that add a factor of the common gcd. The field
is algebraically closed and infinite. This proves the assertion
for $d\ge2$.

Let $F$ be the squarefree product of the factors of $Q$ of multiplicity
at least $d$ whose plane curves contain a projected counted point.
Write $e=\deg F$. We may assume $e>0$. Then $ed\le N$, and the
image of $V$ modulo $F^d$ has dimension
$$
                           r_0\ll D^2 A^2                       \tag{4}
$$
by (3), since $V_0$ maps to zero. In this restriction we work at
the generic point of each component, allowing division by any
polynomial prime to $F$. In particular the common chart denominator
is invertible.

## 2. A lower bound on the restriction rank

We prove
$$
                    N^2\ll (R/d)(1+R/A)^2 r_0,\qquad
              R=d\left(1+\left\lfloor\frac N{ed}\right\rfloor\right).
                                                                    \tag{5}
$$
Thus $R>N/e$, $R\le2N/e$, and $R<p$ for large $n$.

Choose one constant directional derivative $\partial$ in $z,w$
transverse at the generic point of every component of $F$. This
is possible by avoidance of finitely many linear conditions since
each irreducible component has degree below $p$. The map
$$
      V\longrightarrow\bigoplus_{j=0}^{R/d-1}
                  \{\text{rational functions modulo }F^d\},
       \qquad v\longmapsto
              (\partial^{jd}v\bmod F^d)_j                         \tag{6}
$$
is injective. Indeed if a nonzero $v$ has order $m<R$ along one
component then $\partial^{d\lfloor m/d\rfloor}v$ has order
$m-d\lfloor m/d\rfloor<d$ there. The leading coefficient is
nonzero by transversality and $m<p$, by successive applications
of the product rule. Vanishing of the whole map would therefore
force the numerator to be divisible by $F^R$, impossible by degree.
Only one direction, at multiples of $d$, occurs in (6).

We explain why each summand of (6) has image dimension
$O((1+R/A)^2 r_0)$. It is convenient to evaluate restrictions on
the ordered-root chart upstairs. For each irreducible factor of
$F$ take the local ring of the plane at its generic point modulo
the $d$th power of its defining polynomial. Adjoin $x$ by its
monic quadratic and put $y=(x+y)-x$ using the known sum.
The extension is free of rank two, so it preserves injections from
the base. It is étale since the discriminant is a unit. All four
coordinates, $x-y,z-w$, and both complementary determinants are
units. Indeed their values are nonzero over a counted point of the
component, for either ordering of $x,y$, so their norms are nonzero
at the generic point. Take the product of these rings over the
components, denoted by $\mathcal R$. Images of $V$ in $\mathcal R$
still have dimension $r_0$. All differentiations are done **before**
reduction modulo $F^d$.

On the ordered chart the derivative extends through the quadratic,
and $\partial x,\partial y$ are rational expressions of bounded
degree in the four variables with denominators that are units in
$\mathcal R$. This follows by differentiating their sum and
product and dividing by $x-y$. Thus for any single monomial
$$
                  M=x^{a+nk} y^{b+nl} z^{ni}w^{nj}
$$
from (2) and $0\le q<R$, the ratio $\partial^q M/M$ is a
polynomial of degree $O(q+1)$ in the four coordinates divided
by a common power $O(q+1)$ of a fixed bounded-degree denominator
which is a unit. For a direct induction take a common denominator
$J$ for the coordinate derivatives and their logarithmic derivatives.
Use
$$
       \frac{\partial^{q+1}M}{M}
         =\partial\left(\frac{\partial^q M}{M}\right)
                    +\frac{\partial M}{M}\frac{\partial^q M}{M}.
$$
If the current denominator is $J^m$, the next can be taken to be
$J^{m+2}$, and the numerator degree increases by a bounded constant.

Clear this common unit denominator for the entire $q$th image.
Using the complementary formulas $z+w,zw$ in $x,y$, every
polynomial multiplier of degree $O(R)$ reduces to
$P(x,y)+z P'(x,y)$ with degrees $O(R)$ after one further common
unit denominator is cleared. Indeed replace $w$ by the sum minus
$z$, then use $z^2=(z+w)z-zw$ recursively. Both rational coefficients
have bounded degree and denominators that are units, so the powers
of a common denominator and all numerator degrees grow only
linearly. Consequently the image is contained, up to a common
invertible scalar of $\mathcal R$, in the span of
$$
            z^\epsilon x^{a'+nk} y^{b'+nl} z^{ni}w^{nj},
  \qquad \epsilon\in\{0,1\},\quad 0\le a',b'<A+O(R),
             \quad 0\le i,j,k,l<B .                             \tag{7}
$$

Partition the low exponents $a',b'$ into intervals of length
$A-1$. For each rectangle and fixed $\epsilon$, factor out the
common monomial using the two lower endpoints and $z^\epsilon$.
The remaining terms are unsymmetrized versions of (2), with low
exponents at most $A-2$. For $S_{u,v}=x^u y^v+x^v y^u$ we have
$$
                  x^u y^v=\frac{S_{u+1,v}-y S_{u,v}}{x-y}.
$$
Both symmetric terms are allowed, including the extra one in
the exponent. Multiplication by $z^{ni}w^{nj}$ keeps them in $V$.
Thus each rectangle has rank at most $2r_0$ after restriction.
There are $O((1+R/A)^2)$ rectangles. This proves the claimed
image bound, and injectivity proves (5).

Combining (4) and (5) gives
$$
               N^2\ll R D(A+R)^2 .
$$
If $R\le A$ then $e\ll DA^2/N$. Otherwise $e\ll(DN)^{1/3}$.
Both bounds are $O(n^{5/8})$ for these parameters. This improves
on the degree-only bound $N/d=O(n^{3/4})$ for the high components.

## 3. Counts on the surface

The [low-multiplicity calculation](four-error-surface-punctures.md#4-low-and-high-component-multiplicities)
gives $O((N/D)^2)=O(n^{3/2})$ projected points off $F$, each
with at most two ordered lifts. The lifted curves over $F$ that
meet the retained tuples have total degree $O(n^{5/8})$ by the
bounded-degree chart. For $p\ge n^{7/4}$ the independent-pair
curve bound in that same calculation already suffices, since
$$
             n^{2/3}(n^{5/8})^{4/3}
               +n^2(n^{5/8})^2/p=O(n^{3/2}).
$$

For $p\ge n^{5/3}$ use that pair bound on curves of degree
$f<n^{1/4}$, at total cost
$$
            O\left((n^{2/3+1/12}+n^{2+1/4}/p)n^{5/8}\right)
              =O(n^{3/2}).
$$
On the others use the [four-coordinate Wronskian](four-error-curve-wronskian.md#independence-of-the-powers-on-the-curve)
with $h=\lfloor c_2 n^{1/24}\rfloor$. Indeed $f\gg h$,
$h^7 f=o(n)$, and $4nhf<p$ for sufficiently small fixed $c_2>0$
since $f\ll n^{5/8}$. These are exactly the size requirements in
the independence proof. The Wronskian gives $O(nf/h^3+h^4 f^2)$
per curve, totaling
$$
       O\left(n^{1+5/8-3/24}+n^{4/24+10/8}\right)=O(n^{3/2}).
$$
Thus every column has $O(n^{3/2})$ retained tuples.

## 4. Removing the logarithm in the exceptional count

Use the [fixed-size concentration lemma](four-error-surface-punctures.md#6-concentration-on-graphs-in-finite-groups)
with the same assumptions and notation. Its bound improves to
$O(m^{-j-1/2})$. For $1\le u\le m$ consider
$$
           V_u=\{\chi:1-|b(\chi)|^2\le u/m\}.
$$
For $u\le c_3 m$ with small absolute $c_3>0$, take
$t=\lfloor c_4\sqrt{m/u}\rfloor\ge1$ in the subadditivity and
shortest-path proof there, with a suitable small $c_4>0$.
It gives density $O(\sqrt u\,m^{-j-1/2})$ for $V_u$ in either
case. For $|b|\ge1/2$, the angle integral in that proof is bounded by
$$
       O(m^{-1/2})\exp(-c_5m(1-|b|^2))
$$
for a fixed $c_5>0$, by separating the constant and angular parts
of $1-\Re(e^{i\theta}b)$. For $|b|<1/2$ or $1-|b|^2>c_3$ it is
exponentially small. Sum the remaining integral on the strips
$u-1\le m(1-|b|^2)\le u$ for integers $u\ge1$, bounding the
last incomplete strip by exponential decay. The series
$\sum_{u\ge1}\sqrt u\exp(-c_5(u-1))$ converges. Dividing by the
same size probability $\gg m^{-1/2}$ proves the improvement.

All graph hypotheses continue to hold for $p\ge n^{5/3}$
since $n\min(n^2,p)\gg n^{5/2}$ and $np^2\gg n^{7/2}$.
Thus the [exceptional-message count](four-error-surface-punctures.md#7-counting-the-exceptional-messages)
is $O(\binom n{k+2}n^{-5/2})=O(P n^{-3/2})$. The robust messages
contribute $O(\binom n{k+6} n^{3/2}/n^4)=O(Pn^{-3/2})$ by
Section 3 and the same row lower bound. The initial removals in
the surface argument are smaller. This proves (1).
