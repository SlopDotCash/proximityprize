# Rational factors of four scalar heads at the first prime

Let \(n=2^{30}\) and let \(H\) be the subgroup of that order in
the first named field. Consider the scalar four-head tests in the
[quarter-rate decision theorem](quarter-fourth-word.md) and the
[half-rate allocation theorem](four-head-partition-allocation.md).
Subtract the first polynomial and divide the three differences by
their common gcd. This gives a morphism from the projective line
to the projective plane. A factorization below is over the
algebraic closure and has the form
\[
                 \Phi=\psi\circ R,\qquad
                 \deg R=r,\quad \deg\psi=d,
\]
with \(R\) a rational function and the three coordinates of \(\psi\)
homogeneous degree-\(d\) forms with no common zero.

* At **quarter rate**, every such factorization in an allocation
  improving 480,946,859 errors must have \(R\) a quotient by a
  subgroup of the rotations and scaled reciprocals of \(H\).
  Moreover \(r\le 2^{24}\). Thus after removal of the full
  source symmetry group the plane map is birational.
* At **half rate**, in an allocation improving 313,174,699 errors,
  every factor \(R\) outside that class must satisfy
  \(r\ge 33,554,433\) and \(d\le13\).
* No rational substitution of any degree into the
  [known septic quartet](rate-half-seven-twenty-fourths.md)
  improves the half-rate count. This allows a new common locator,
  arbitrary changes of target coordinate and arbitrary poles.
  More generally degree seven is excluded whenever all proper
  triple targets of the outer tuple lie in a projective copy
  of the 16th roots.

These are written results with an [integer verifier](../../../scripts/probes/probe_first_prime_quotient_factors.py).
They restrict a four-polynomial explanation of a failure.
They leave the two unrestricted first failing counts open.

## Counts of targets and sites

Write \(K=k-2\), where the dimension \(k\) is \(n/4\) or \(n/2\).
The four scalar words have degrees at most \(K\). At each site
choose a block of equal values or leave a hole. A covered site with
unequal values across blocks gives one unit of capacity, a covered
unanimous site gives zero, and a hole gives the number of blocks.
Assume capacity at least \(n+1\). Every head's core must have size
at least \(T\), with
\[
 T= n-480946859=(53n-32)/96 \quad\text{or}\quad
 T= n-313174699=(17n-8)/24
\]
respectively. These are the requirements at the two predecessors.
Monotonicity includes any earlier four-head improvement.

The image cannot be a point. In that case three of the heads have
pair differences proportional to a common polynomial and hence
at most \(n+2K\) total core sites counted with multiplicity,
less than \(3T\).
Put \(z\) for the number of common zeros of all three differences
on the grid. Coprimality after cancelling the gcd gives
\[
                     z+dr\le K .
\]
Indeed the resulting three polynomials homogenized to the maximum
degree have no common projective zero. Composing the homogeneous
coordinates of \(\psi\) with a coprime pair for \(R\) also has this
property. The two presentations of the map therefore differ by a
nonzero scalar.

Consider the four projective target values of the outer tuple,
meaning the scalar zero and the three coordinates of \(\psi\)
at a parameter, up to a common scalar on all four. Let \(a\) count
the parameter values giving a proper triple, and \(c\) those giving
a pair without a triple. A double pair counts once in \(c\).
The six pair differences are nonzero forms of degree \(d\), so
\(3a+c\le6d\). Group the triples by the omitted head. Any two
groups give roots of the difference of the two other heads.
Thus \(a\le2d\), with equality requiring equal group sizes, so
\(a\le2d-1\) when \(d\) is odd.

Count physical grid preimages of the two sets of parameters as
\(x,y\) respectively, including any at common zeros. Then
\(x\le ar,\ y\le cr\).
For \(h\) holes the capacity is at most \(n-z+3h\), so
\(3h\ge z+1\). The total core size has two upper bounds,
\[
 4T\le 2n+x+2z-2h,\qquad
 4T\le n+2x+y+3z-h .
\]
The first starts with two owners per site and charges extra for a
triple or unanimity. The second starts with one owner.
Consequently for \(v=2x+y\),
\[
 3x\ge12T-6n-4z+2,\qquad
 3v\ge12T-3n-8z+1.                                      \tag{1}
\]
Both rates require \(x>0\). At half rate this follows immediately.
At quarter rate \(6dr\ge x+v\ge8T-3n-4z+1\), hence
\(2dr\ge8T-3n-4K+1\), which inserted into (1) suffices.

This also excludes \(d=1\). A line containing a proper triple
point gives proportional differences of those three heads, because
the two linear forms vanish at the same parameter. That would again
give \(3T\le n+2K\). Thus \(d\ge2\).

## Count every target on each component

For each of the \(a+c\) targets let \(m_i\) count its distinct
preimages in \(H\) and set
\[
      L=\sum_i(2m_i-r)_+ .
\]
Take an irreducible component of \(R(X)=R(Y)\) on which the two
coordinate functions are not related by a scaling or a scaled
reciprocal. On its normalization the coordinate functions have
the same degree \(b\), by composing with \(R\).
The common target has degree \(rb\).
Since the diagonal is a different component, \(b\le r-1\).

There are at least \(bL\) distinct points on this component with
both coordinates in \(H\). For a target, choose one sheet
in each inertia cycle corresponding to one of the \(m_i\)
grid preimages. In the component's orbit of ordered pairs each
sheet occurs \(b\) times in each position. Deleting all pairs
using any unchosen sheet loses at most \(2b(r-m_i)\) pairs.
No two retained pairs are in the same local inertia orbit,
since a power of inertia preserves each cycle and there is
only one selected sheet per cycle. Thus the count is valid
even for ramified preimages. The characteristic is larger
than \(n\), hence all covers are tame.

Apply the [three-function Wronskian](quarter-split-wronskian-suborbits.md)
to \(u=X^n,w=Y^n\) on this normalization. The four monomials
\(1,u,w,uw\) are independent. Otherwise \(w\) is a projectivity
of \(u\). Any finite nonzero zero or pole of the projectivity
would force local degree of \(X\) at least \(n\), impossible
since \(b<n\). The other projectivities give precisely a scaling
or scaled reciprocal relation between \(X,Y\). The common pole
allowance \(2nb\) is below the characteristic. The genus is at
most \((b-1)^2\) by bidegree, and the zeros and poles of the
coordinate functions occupy at most \(4b\) points. The Wronskian
bound thus gives
\[
 bL\le \tfrac23 nb + 2b^2,\qquad L\le \tfrac23 n+2(r-1).       \tag{2}
\]

If there is no such component, all components are graphs.
Every graph meets \(H^2\) when \(L>0\) by the same counting
argument. Hence each scaling factor lies in \(H\).
There are exactly \(r\) graphs since the map is separable.
Their transformations are the full group of deck transformations,
so \(R\) is a quotient by that group. Its order \(r\) divides \(2n\).
The quotient has a coordinate \(X^r\) in the cyclic rotation case
and \(X^{r/2}+c^{r/2}/X^{r/2}\) in the presence of a reflection
\(X\mapsto c/X\). Indeed these functions are invariant and have
the required degree.

## Quarter rate

Using both kinds of targets is essential here. We have
\[
\begin{aligned}
 L&\ge 2(x+y)-(a+c)r\\
  &\ge 2v-6dr\\
  &\ge 8T-2n-6K+2/3=11n/12+10 .
\end{aligned}
\]
The second line follows from \(a+c\le6d-2a\) and \(ar\ge x\).
The last uses (1) and \(z+dr\le K\). Any component from (2)
therefore needs \(b\ge n/8+5\), while \(b\le r-1\) and
\(2r\le K\). This proves the quotient assertion.

The earlier inequality \(2dr\ge8T-3n-4K+1\) gives \(dr>5n/24\).
Since \(r\) is dyadic and \(dr<n/4\), the only possibility with
\(r\ge n/32\) is \(r=n/32,d=7\). Then \(z\le r-2\), so (1)
forces \(x>5r\) and \(v>36r\). The first requires \(a\ge6\).
The second contradicts \(v\le(6d-a)r\).
For the birational conclusion, take the factorization through
the normalization of the image, which is rational by Lüroth's
theorem. The inner map is the quotient just proved.

## Half rate

Now (1) gives
\[
         6x\ge n+8dr+12,\qquad 6v\ge3n+16dr+26 .             \tag{3}
\]
As before \(L\ge 2v-6dr\). Pricing the pair targets at one third
of the triple price also gives
\[
 L\ge 2x+\tfrac23 y-2dr=\tfrac23(x+v)-2dr .
\]
Together these give
\[
 L\ge\max\{(3n-2dr+26)/3,\ (4n+6dr+38)/9\}
   \ge (13n+116)/18.
\]
Thus a component in (2) requires \(36(r-1)\ge n+116\), forcing
\(d\le17\). The remaining check uses \(x\le ar,\ v\le(6d-a)r\)
and
\[
       L\ge 2x-ar,\qquad L\ge v-3dr+ar/2 .
\]
The latter is the average of the first inequality and
\(L\ge 2(x+y)-(6d-2a)r\).
For each \(2\le d\le17,\ 1\le a\le2d\) with the odd restriction,
substitute (3) and intersect with (2) as inequalities in \(r\).
The integer verifier gives \(d\le13\) and \(r\ge n/32+1\).

## Arbitrary substitutions into the septic construction

We first record a separate elementary estimate. Suppose a
nonconstant rational function \(R\) of degree \(r\) sends \(k_0\)
of the \(n\) grid sites into \(\mu_q\), where \(q\ge2\),
\(k_0>0\) and \(n+qr<p\). Then either \(R=cX^{\pm n/q}\)
with \(q\mid n,\ c^q=1\), or
\[
                         3k_0\le n+(q+4)r-2.                 \tag{4}
\]

Write \(R=A/B\) with coprime homogeneous forms in \(X,Y\).
The two forms \(A^q-B^q\) and \(X^n-Y^n\) have a common factor
of degree \(k_0\). Removing it gives forms \(E,M\), respectively.
The following four forms of degree \(D=n+qr-k_0\) have a linear
relation,
\[
             M A^q,\quad M B^q,\quad X^n E,\quad Y^n E .
\]
If their rank is two, the first pair and the last pair span the
same pencil. Thus \(R^q\) is a projectivity of \((X/Y)^n\).
Its zeros and poles must have orders divisible by \(q\). This
forces the projectivity to preserve or exchange zero and
infinity. The monomial conclusion follows from one hit.

At rank three every triple is independent. Move the finitely
many roots of \(A,B,X,Y\) away from infinity by a source
coordinate change. The Wronskian of any three forms,
dehomogenized, is nonzero of degree at most \(3D-6\).
Indeed row reduction gives distinct polynomial degrees at most
\(D<p\). At any site use a basis containing the forms corresponding
to the vanishing members of \(A,B,X,Y\), at most two members by
coprimality. The Wronskian changes by a nonzero constant. Losing
at most two orders to differentiation per column yields
\(3D-6\ge 2(q-2)r+2(n-2)\), which is (4).

Suppose the proper triple targets of the outer tuple lie in a
projective copy of \(\mu_q\). Change parameter coordinate so they
lie in \(\mu_q\). By (3), \(x\le ar\) and \(v\le(6d-a)r\) give
\[
       (6a-8d)r\ge n+12,\qquad (20d-6a)r\ge3n+26 .
\]
Outside the monomial case, (4) applied with \(k_0\ge x\) gives
\((8d-2q-8)r\le n-16\). These inequalities are incompatible
whenever \(10d\ge4q+16\), by adding the two lower bounds.
This includes \(q=16,\ d\ge8\).

For \(q=16,d=7\), at most 12 proper triple targets are possible.
The 13-target case would give four degree-at-most-seven polynomials
with 13 proper triple sites on the 16th roots after clearing the
coordinate change. The [septic interpolation check](first-half-quotient16.md)
excludes this using all 72 orbits. Hence \(16r\ge n+12\) while
(4) gives \(16r\le n-16\). The only remaining case is the
monomial. Clearing its denominator gives ordinary quotient words
in \(X^{n/16}\) with a common locator. The existing sixteen-fiber
optimum excludes that case as well. The known septic quartet has
twelve proper triple targets on \(\mu_{16}\) and no others, since
its pair differences have degree seven and the remaining two
possible roots lie on different pairs without a common head.
One can also check this from its equality table. Each pair
already has six roots at triple sites, and the nontriple pair
slots use the four edges of a cycle, leaving two opposite edges.

## Reproduction

~~~sh
python3 -B scripts/probes/probe_first_prime_quotient_factors.py
~~~

The verifier checks the finite degree intervals and threshold
arithmetic. The intersection and Wronskian arguments are written.
