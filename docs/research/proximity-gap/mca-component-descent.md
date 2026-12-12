# Count the exceptional solutions one component at a time

For every prime $p\ge P_{\rm BLS}$, every injective grid of length
$n=2^{30}$ over $\mathbb F_p$ and every positive interleaving width, the
following are lower bounds on the first MCA failure at tolerance $2^{-128}$.

| Rate | Agreement $A$ | First failure at least | Gain over the [previous graph bound](mca-toric-graph.md) |
|---|---:|---:|---:|
| 1/2 | 732,831,885 | **340,909,940** | 5,881 |
| 1/4 | 489,139,875 | **584,601,950** | 5,200 |
| 1/8 | 327,012,200 | **746,729,625** | 6,832 |
| 1/16 | 219,642,612 | **854,099,213** | 12,809 |

The proof uses algebraic geometry and an [integer and rational verifier](../../../scripts/probes/probe_mca_component_descent.py).
The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/McaComponentDescent.lean)
addresses the dimension induction and the final budget comparisons with
the geometric degrees supplied as inputs. Construction of the geometric
cover, interpolation ranks, and mixed volumes remain written arguments.
The numerical gap to the known failure constructions remains open.

## Why the derivative chain can be long without being expensive

When the highest active partial derivative of an equation vanishes at
a solution, differentiate the equation and try again. The first
regular equation can occur late in this chain. The earlier calculation
paid for a full surface of solutions at each possible position.

There is a useful distinction between the behavior at a point and the
behavior on a component. While the derivative vanishes on the whole
component, no point of that component is counted at this stage. As
soon as it is nonzero somewhere, the exceptional points lie on a
proper hyperplane section. This lets us pay once per dimension on
each branch. The degree is shared among the children of that branch.
Retaining the original coordinates is important here. A different
embedding for every stage would require tracking the changes in degree.

A second saving comes from the [simultaneous support method](filtered-incidence.md).
Only one equation is needed to express the higher derivatives on a
regular branch. That equation can have much smaller support than the
other equation cutting out the surface. A final improvement at half
rate comes from restricting the derivative index separately in the last
few interpolation layers. This trims a corner of the prolonged graph.
These changes use standard hyperplane sections and mixed intersections.
No general priority claim is needed.

## 1. Interpolation with a variable index limit

Use $k=n/\mathrm{den}$, $D=k-1$, and $K=\mathbb F_p(X)$. The verifier
specifies profiles $(m,w,a,v,h,\text{tail})$ at each rate. For total jet
degree $t=b_0+b_1+b_2\le v$ put $I=b_1+2b_2$. The index limit $w_t$
equals $w$ until the final layers, where the given tail lists successive
values through $t=v$. The sequence is nonincreasing. Use monomials
$$
 X^j Z^c U_0^{b_0}U_1^{b_1}U_2^{b_2},
 \qquad j+Dt<mA,\quad c+t\le h,\quad I\le w_t,\quad b_2\le a.
$$
Translating $U_0$ by the affine received value at a site cannot increase
$t$ or $c+t$, and preserves $I,b_2$. Thus the translated local source
still meets the restrictions in its new layer. The translation of $X$
at a site also respects the degree bound. Now use the
[shift blocks and kernel construction](mca-prolonged-jets.md#1-interpolation-with-one-more-exponent-constraint)
separately at each $t$, with $w_t$ and $a_t=\min(a,\lfloor w_t/2\rfloor)$.
The required strict surplus is
$$
 \sum_{t=0}^v(h+1-t)\left[
 C(t,w_t+1,a_t)(mA-Dt)
 -n\sum_{s=-w_t}^{m-t-1}\operatorname{rankBound}(t,s,m,w_t,a_t)
 \right]>0.
$$
All fifteen comparisons are positive. The
[contact argument](sponsor-mca-interpolation-progress.md#1-a-tilted-interpolation-count)
therefore gives a nonzero equation per profile, valid on every
agreement witness. The contact substitution and the uniform jet weight
$D$ are unchanged.

Write $Q(h,v,w,a)$ for the four-dimensional nonnegative body defined by
$c+t\le h,t\le v,I\le w,b_2\le a$. Use subscripts $j$ for individual
profiles, unadorned letters for coordinatewise minima, and
$(H,V,W,L_a)$ for coordinatewise maxima. Nonzero products have additive
degrees for each of these linear weights. Another such degree is $I+3t$.
Hence a common divisor satisfies all four minimum caps and
$$
                  I+3t\le s=\min_j\max_{0\le t\le v_j}(w_{j,t}+3t).
$$
One cannot automatically pass the entire sequence of limits to a divisor.
For example $(x^2-y)(x^6+x^4y+x^2y^2+y^3)=x^8-y^4$ has $y$-exponent
at most four through total degree four and zero thereafter, but the
second factor includes $x^4y$. Only additive degree bounds are used
after factorization.

Choose one witness per bad label and one primary profile before making
the [strict-factor allocation](mca-fixed-scalar-tangents.md#1-selecting-a-factor-with-strict-degree-slack).
Every witness on the primary equation has a factor with strict contact
slack. A factor of $X$ alone cannot supply the slack. Over $K$ group the
distinct common jet-dependent factors by highest active order, forming
$G_0,G_1,G_2$. Collect the noncommon factors of the primary equation
in $E$. Pure scalar common factors cost at most $h$. This leaves the
three common products and the residual locus treated below. Empty
products need no charge.

## 2. A uniform bound on a component with a regular equation

Let $u=2kn/A$. Work first in four coordinates $(Z,U_0,U_1,U_2)$.
For a starting equation supported in $Q(h,v,w,a)$ use the monomial
embedding of
$$
                       P=Q(h,v,w+1,a+1).
$$
Its derivatives in the active jets have the original support caps.
At a stage with equation $F$ of actual order $r$, put
$$
 S=F_{U_r},\quad \Delta=\partial_X+\sum_{j<r}U_{j+1}\partial_{U_j},
 \quad J=\Delta F,\qquad T=S\Delta-J\partial_{U_r}.
$$
The coefficients $S,J,S U_{j+1}$ for $j<r$ lie in $P$. Indeed a jet
shift raises index by at most one and the last exponent by at most
one. Differentiation respects each downward closed dilated body. Thus
on $S\ne0$ the successive derivative formulas
$$
 P_{\rm msg}^{(r+i)}=M_i/S^{2i-1},\qquad M_1=-J,\qquad
 M_{i+1}=S T(M_i)-(2i-1)M_i T(S)
$$
give degree at most $2i-1$ for $M_i$ in this embedding. All higher
jet coordinates already present are retained, including when the
equation's order decreases. The recurrence concerns actual polynomial
witnesses. It imposes no differentiation on arbitrary points of a cover.

For a component of dimension $b$ and degree $d$, its assigned regular
witnesses number at most $d u^b$. For dimension zero this is immediate.
If $Z$ is constant only one label is possible. If at least $k$ sites are
common to these witnesses, the
[affine-family argument](sponsor-mca-interpolation-progress.md#3-a-cut-with-a-shorter-taylor-series)
gives at most $n-A+1$ labels. For nonconstant $Z$ the degree is at
least $h$, by taking a hyperplane representing a product of $h$
distinct scalar factors with nonempty fibers of the expected dimension
over the algebraic closure. The verifier checks $hu\ge n-A+1$, also
for each individual embedding.

Otherwise let $b_0<k$ be the number of common sites. Shortening at these
sites and Taylor reconstruction give an equation for another agreement
of cleared degree at most $2(k-b_0)$. Some such site retains at least
$(A-b_0)/(n-b_0)$ of the assigned witnesses and misses at least one,
so the cut on this component is proper. The dimension falls by at
least one and
$$
                   2(k-b_0)(n-b_0)/(A-b_0)\le u.
$$
Induct, summing the degrees of the components of the cut. At every
step the assignment and choice of common sites are made **on that
component**. This is the earlier shortening proof with the scalar
degree saving. It also works when the starting order is one or zero
and we use the corresponding three- or two-coordinate embedding from
the outset.

## 3. Paying for dimension decreases

Starting with any nonzero equation $F$, take the chain obtained by
partial differentiation in the highest active jet at each step. The
total jet degree is below $p$, so each such derivative is nonzero,
jet degree decreases, and the terminal polynomial is a nonzero
polynomial of $Z$ over $K$. Remove its scalar roots at the outset.
Charge them **once** for this entire chain. Every remaining witness on
$F=0$ is regular at a first stage of the chain.

Suppose the initial locus lies in $F=0$, has dimension at most two and
sum of component degrees at most $d$, and all equations in the chain are
linear sections in the same monomial embedding. Use geometric irreducible
components, assigning a witness on several components to just one.
These operations need no extension of the derivation on $K$. Work on
the affine part and use projective closures to bound degrees.

On one component pass along the equations as long as they vanish
identically. If all vanish identically there are no remaining witnesses.
Otherwise take the last identically vanishing equation immediately before
the first proper cut. Its separant supplies that cut. Assign the regular
points to the last equation and use section 2 on them. The remaining
points are on a proper hyperplane section of the component and start
the next stage with its equation zero. Their dimensions have decreased
and the sum of their degrees is at most the parent's degree. Induction
therefore charges at most
$$
                d(1+u+\cdots+u^b)
$$
on an initial component of dimension $b$. This also covers a zero-dimensional
component, which contributes at most its degree. If the initial equation
was already scalar, the removed terminal roots suffice. This argument
requires one fixed embedding per initial locus. Even when a stage drops
to order one or zero inside a four-coordinate chain, keep the higher
jets and the original degree.

### Initial loci and their degrees

Use the lattice bodies $Q$ of section 1 with $h>v>w>2a>0$.
Their consecutive coordinate ranges are
$$
 0\le b_2\le a,\quad 0\le b_1\le w-2b_2,\quad
 0\le b_0\le v-b_2-b_1,\quad 0\le c\le h-t.
$$
All vertices arise by choosing endpoints and depend linearly on
the bounds with fixed active facets. The bodies have a common normal
fan, and Minkowski sums add the bounds. For each dilate, distribute
$b_2$ greedily among copies, then $b_1,b_0,c$ in order. At each step
the remaining integer capacities add to the total allowed, proving the
integer decomposition property used in section 2. All monomial maps
contain the constant and individual coordinates. The affine chart
therefore includes zero values. Use the same globally generated divisor
and projective-degree argument as for the
[prolonged graph](mca-toric-graph.md#3-a-compactification-that-retains-zero-coordinates).
Write $[P_1,P_2,P_3,P_4]$ for the mixed intersection, normalized so
that the fourth power of $Q$ is
$$
 12a(w-a)\big[h(2v-w)-v^2\big]+w^4-(w-a)^4-a^4,
$$
by integrating the displayed ranges. The verifier computes the mixed
intersection by both polarization and direct multilinear expansion.

The singular locus of the common order-two product is cut by $G_2$
and $\partial_{U_2}G_2$. They are coprime since the product is squarefree
and each factor has positive $U_2$-degree below $p$. Thus on the affine
chart they intersect properly, if at all. With
$P=Q(h,v,w+1,a+1)$ its degree in that embedding is at most
$$
        S=[P,P,Q(h,v,w,a),Q(h-1,v-1,w-2,a-1)].
$$
Indeed the first two cutting divisors contain the affine intersection
with at least unit multiplicities, and the two remaining classes are
globally generated. Dropping boundary components after each cut can
only reduce the resulting degree. The initial equation for the singular
chain can be taken to be the separant.

For $G_1$, start in $(Z,U_0,U_1)$, restricting the monomials by
$c+t\le h,t\le v,b_1\le q=w+1$. For $G_0$ use $(Z,U_0)$ with the first
two bounds. Forgetting inactive jets at the outset preserves distinct
labels because $Z$ remains. The full zero loci of the two equations
in their respective spaces have dimensions at most two and one and
degrees at most
$$
              D_1=3q[h(2v-q)-v^2]+q^3,\qquad D_0=2hv-v^2.
$$
These are the normalized volumes obtained by integrating first in $c$,
then $b_0$, then $b_1$ if present. The same integer decomposition and
recurrence proof works after omitting inactive coordinates. Thus the
total cost outside the regular $G_2$ graph for the common products is
at most
$$
                 4h+(S+D_1)(u^2+u+1)+D_0(u+1).
\tag{1}
$$
This includes one original scalar allowance and three terminal allowances.

For the residual product $E$ of primary profile $j$, take a $K$-linear
combination of the interpolants coprime to $E$. This is possible since
for each irreducible factor of $E$ at least one interpolant omits it,
and finitely many proper subspaces cannot cover a vector space over the
infinite field $K$. Every residual witness is on both equations.
Put $P_j=Q(h_j,v_j,w_j+1,a_j+1)$ and $Q_+=Q(H,V,W,L_a)$. By the
same proper-intersection argument the dimension is at most two and
the degree at most
$$
             R_j=[P_j,P_j,Q_j,Q_+].
$$
This time only the second cutting divisor uses the maximum support.
The recurrence depends on $E$ and its derivatives alone. The charge is
$$
                    h_j+R_j(u^2+u+1).
\tag{2}
$$
Because the primary is chosen before assignment, we may minimize (2)
over the profiles. The selected indices are $2,3,3,2$ in one-based
order. No independence between interpolation matrices is assumed.

## 4. Removing a corner of the regular graph

Use the [five-coordinate graph and recurrence](mca-toric-graph.md).
In $(Z,U_0,U_1,U_2,R)$ extend $t$ to include the exponent $b_3$ of $R$
and extend $I$ by $3b_3$. Denote by $D(h,v,w,a,b)$ the nonnegative
body given by
$$
 c+t\le h,\quad t\le v,\quad I\le w,\quad b_2+2b_3\le a,\quad b_3\le b.
$$
The two equations and the per-step Taylor bound use
$$
 Q_0=D(h,v,w,a,0),\quad Q_1=D(h,v,w+1,a+1,1),\quad
 L=D(h-1,v-1,w-1,a,1)
$$
respectively. Write $C_{\rm old}=L^3 Q_0 Q_1$ for that intersection
with the current profiles. The last three rates use $C=C_{\rm old}$.

For half rate, $(h,v,w,a)=(18742,297,97,43)$ and $s=979$.
In $Q_0,Q_1,L$ impose respectively the additional bounds
$s,s+1,s-4$ on $I+3t$. Indeed the derivation
$\partial_X+U_1\partial_{U_0}+U_2\partial_{U_1}+R\partial_{U_2}$
increases this weight by at most one. The separant loses five units.
The second derivative of the equation followed by multiplication
against $\partial_R$ costs at most $s+2-6=s-4$ units. These are the
two types of increments in the Taylor recurrence. The initial $R$
has weight six and belongs to the trimmed $L$.

Here is a direct degree calculation. For any of the three bodies use
its own $(h,v,w,a,b,s)$ and write $d=s-3v$, $e=w-d$. All satisfy
$$
 h>v>w>d>2a,\qquad a>2b,\qquad s>4w.
$$
At fixed $z=b_3$ and $y=b_2$ use $I,t,c$ for the other coordinates.
One has $0\le z\le b$, $0\le y\le a-2z$,
$2y+3z\le I\le w$, and
$$
        I-y-2z\le t\le\min(v,(s-I)/3),\qquad 0\le c\le h-t.
$$
The change of variables has determinant of absolute value one. The
lower limit for $I$ is at most $2a<d$. The lower limit for $t$ is
below both upper limits since $s>4w$. Thus the cut affects only the
strip $d<I\le w$, whose endpoints are independent of $y,z$. The
vertices in these coordinates are obtained by choosing endpoints,
with the extra possibility $I=d,t=v$ at the kink. Their active
facets are fixed across this chamber. Consequently Minkowski sums
add the bounds, including $s$, with $b=0$ by continuity. Vertices
have denominators dividing three. The removed **ordinary** volume is
$$
   b(a-b)\int_d^w\left[(h-v)(I-d)/3+(I-d)^2/18\right]\,dI
     =b(a-b)\left[(h-v)e^2/6+e^3/54\right].
$$
For each of the five bodies in $L^3Q_0Q_1$, $e=9$ and $h-v=18445$.
The coefficient of the product of the five formal variables in this
removed volume is the decrease in mixed intersection. Substitution gives
$$
 C=C_{\rm old}-(16a-9)\big[(h-v)e^2+e^3/9\big]
   =995796411286.
$$
The verifier checks the decrease $1,014,511,554$ also by alternating
over all 32 subsets.

For clarity about the denominators, triple each trimmed body and take
the common projective toric compactification. The triple bodies are
lattice polytopes and their classes globally generated. Their origin
chart is still affine five-space. Use the **cube** of each equation
to obtain a section of the triple body, taking the appropriate multiple
of the triple $L$ for each Taylor equation. On a proper affine cut this
counts each component with multiplicity at least three. Dividing by
three per cut justifies precisely the rational intersection estimate.
One can work throughout with degrees against the triple $L$, dividing
by $3^b$ in dimension $b$. A varying-scalar curve then has normalized
degree at least $h-1$, by taking $3(h-1)$ scalar factors. This argument
needs no integer decomposition for the trimmed bodies.

Keep the original equations for every derivative and rank test. A cube
has zero differential along its zero locus. Use cubes only to count
the components after properness is known. In detail, write $\mathcal A$
for the class of $3L$. The retained graph has $\mathcal A$-degree at
most $3^5C/3^2=27C$. The two proper Taylor cuts below leave curves of
total $\mathcal A$-degree at most $3C(k-2)(k-1)$. On a curve of degree
$d$ the final proper cut counts at most $kd/3$ points. The same budget
covers the nonproper case below, even for constant scalar, since cubing
a general affine linear form shows $d\ge3$ on each retained curve.

## 5. Final comparison

The [fixed-scalar rank argument](mca-fixed-scalar-tangents.md#3-rank-of-the-first-two-equations)
makes the first two Taylor cuts proper at the selected regular solutions.
The numerators of derivatives of orders $k,k+1,k+2$ are in
$(k-2)L,(k-1)L,kL$ by the recurrence starting with $R$ at order three.
On curves where the third cut is not proper, use the
[surviving-curve proof](mca-fixed-scalar-tangents.md#4-if-the-last-equation-vanishes-along-a-curve).
It gives at most $n-A+1$ labels per varying-scalar affine family.
Here $k(h-1)\ge n-A+1$. The derivation in that proof is taken on the
regular graph over $K$, localized at the separant and the rank minor.
All strict factors have weighted degree below $mA<p$ for their primary
profile. This last inequality is needed to recover polynomial identities
from the derivatives. Geometric scalar extension in degree counting
does not require extending the derivation.

The total is therefore bounded by
$$
 Ck(k-1)(k-2)+4h+(S+D_1)(u^2+u+1)+D_0(u+1)
      +\min_j\{h_j+R_j(u^2+u+1)\}.
$$
In each row its ceiling is at most
$\lfloor P_{\rm BLS}/2^{128}\rfloor
=154095187621958656428822154526901524485$.
Run `python3 -B scripts/probes/probe_mca_component_descent.py` for all
surpluses and exact margins. Safety at $n-A$ errors and monotonicity
give the stated first-failure floors, with positive widths covered by
[interleaving stability](../../../ArkLib/Data/CodingTheory/ProximityGap/InterleavingStabilityMCA.lean).
