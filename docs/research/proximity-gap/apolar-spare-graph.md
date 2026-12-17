# The spare graph at the half-rate predecessor

Work at `n=2^30`, `k=n/2`, `e=n/4-1=3l=268435455`, with
`l=89478485`, over a field containing the supplied injective grid. The
field characteristic may be arbitrary for Sections 1–4; the discriminant
statement in Section 6 assumes characteristic different from two. In the
operational budget-`n/4` prime fields all these conditions hold. The grid
may in particular be `H=mu_n`, with vanisher `K=X^n-1`.

Suppose a received pair has `M=e+2` distinct projective MCA hits. Then the
following statements hold, using the established apolar locator inputs.

* Dividing out the **inactive coordinates** leaves a primitive polynomial
  `E(T,X)` of bidegree `(1,t)`, where `t=N-(3e+9)` and `0<=t<=6`.
  For `t>0` it is the graph of a degree-`t` rational function of `X`.
* Its intersection with the locator is reduced, consists of exactly
  `l(t+3)` distinct grid points, and records precisely the coordinates
  occurring at `l-1` marked parameters. This includes repeated marked
  parameter roots, without assuming separability of arbitrary fibers.
* `t=0` holds **if and only if** the marked family extends to `e+3`
  projective MCA hits. The extra parameter cannot equal a marked one.
  Thus a family maximal at exactly `e+2` has `1<=t<=6`.
* For `t=1,2`, the defect vanisher is an apolar locator for a specific
  polynomial contraction of the original syndrome pair. Its lift is
  nonzero at every defect coordinate. This supplies an additional
  moment test, not merely the support incidence test.
* The inverse unit gives a symmetric Hankel matrix pencil with cubic
  coordinate entries and determinant equal to the locator. The spare
  graph specializes it to a squarefree determinant supported on the grid.

The [component exclusion](apolar-spare-normalization.md) limits both cases to
at most eleven components on the named production subgroups.

These are written structural theorems with an exact, self-contained
[verifier](../../../scripts/probes/probe_apolar_spare_graph.py). They do
**not** exclude the six nonconstant degrees or the `e+3` case on a smooth
grid, and do not resolve the operational radius. No conclusion about
four collinear lifted errors is used.

## 1. Inputs and the inactive factors

We recall the precise input to make the argument independently readable.
The syndrome acts on binary coordinate forms of degree `d=2e+1`. The
primitive locator `f(T,X)` has bidegree `(l,e)` on the product of the
parameter and coordinate projective lines. Its zero divisor `D` is finite
flat over both lines, of respective degrees `e,l`. Its coefficient forms
`v_0,...,v_l` in the parameter expansion are linearly independent.
Every marked parameter fiber is reduced, has `e` grid points, and carries
nonzero syndrome weight at each point. There is a unit section

```
W in H^0(D,O_D(l+1,-e-3)),
```

and, if `S` is the squarefree vanisher of the marked parameters, a global
polynomial `R` of bidegree `(1,e-5)` satisfying

```
                         W^3 K = S R  on D.                 (1)
```

These facts are proved in the [predecessor argument](rate-half-apolar-predecessor.md),
[coefficient-span argument](apolar-divisible-endpoint.md), and
[reconstruction note](mca-apolar-reconstruction.md). The extension of the
section to an ambient polynomial uses the ideal sequence and
`H^1(O(1-l,-5))=0`. There are no parameter-constant components by
primitivity, and no coordinate-constant components because the restriction
of the trivialized bundle would have positive degree on such a component.
In particular both coordinate and parameter local equations are
non-zero-divisors on `D`.

Let `A` be the monic vanisher of the union of the marked supports, and
let `I=K/A`. If `x` is inactive, reduce (1) on the entire length-`l`
coordinate fiber. The polynomial `f(T,x)` is coprime to `S` and divides
`R(T,x)`. As `l>1` and the latter has degree at most one, `R(T,x)=0`
identically. Thus `I` divides both parameter coefficients of `R`.
Put `E=R/I`, and cancel the non-zero-divisor `I` on `D`:

```
                         W^3 A = S E.                       (2)
```

There is no coordinate factor of `E`, anywhere on the projective line.
At a root outside `A`, such a factor would contradict (2) at any point
over that coordinate: its left side is a unit. At an active coordinate,
write `A=(X-x)A_1` and `E=(X-x)E_1`. Cancellation would give
`W^3 A_1=S E_1`, which is impossible at a marked incidence over `x`.
The same argument proves that every inactive factor was removed with
multiplicity exactly one and that no off-grid factor was present.

Consequently the two degree-`t` coefficients of `E` have no common
projective zero, where

```
          t=e-5-(n-N)=N-3e-9.
```

Write `E=a(X)T_1-b(X)T_0` in homogeneous coordinates. For `t>0`,
`rho=[a:b]` is a morphism of degree exactly `t`; for `t=0` it is one
constant parameter. There is no common component of `D` and `E`, since
(2) would force such a component into a coordinate fiber of `A`.
Everything is defined over the original field.

## 2. All spare intersections are simple

Fix an active coordinate `x`. Equation (2) implies

```
                     f(T,x) divides S(T)E(T,x).              (3)
```

The right side has only simple marked roots, except possibly a double
root at `rho(x)` when that parameter is marked. Thus `f(T,x)` has `l`
or `l-1` distinct marked roots. In the second case its remaining root
is exactly `rho(x)`, either unmarked or a repeat of a marked root.

There are no concealed intersection multiplicities in this description.
At a point of `D` on `E`, (2) first gives `A(x)=0`. Use local coordinates
`u=X-x`, `v=T-rho(x)`, and write the graph equation as `v-h(u)` with
`h(0)=0`. Units can absorb all choices of local trivialization.

* If the parameter is unmarked, (2) says `u=unit*(v-h(u))` on `D`.
  Hence the intersection ideal `(f,E)` contains `(u,v)`. The
  intersection has length one and `D` is smooth there. The coordinate
  fiber has length one there.
* If the parameter is marked, (2) says
  `u=unit*v*(v-h(u))` on `D`. Its linear term makes `D` smooth with
  local parameter `v`. It follows first that `ord(u)>=2`, then that
  `ord(v-h(u))=1`, and finally that `ord(u)=2`. The intersection with
  `E` again has length one, and the coordinate fiber has length two.

At any other marked incidence the identity is `u=unit*v`, so both
projections are unramified there. These local arguments work in the
completed local ring and do not assume that an unmarked parameter
fiber is reduced in general.

Define the homogeneous resultant

```
                   C(X)=f(a(X),b(X),X).                     (4)
```

It is nonzero, has degree `e+lt=l(t+3)`, is squarefree, and divides `A`
up to a nonzero scalar. Its roots are exactly the **defect coordinates**,
those having `l-1` distinct marked occurrences. In the original affine
grid, no root is at infinity, so the affine degree is also exactly
`l(t+3)`. The other active coordinates have `l` distinct occurrences.

Counting marked incidences gives the same degree independently:

```
                 #defects = l*N-M*e = l(t+3).
```

The number of full coordinates is therefore `l(6-t)+9+t`. It is
nonnegative. Since `l>16`, this forces `t<=6`; the existence of `E`
forces `t>=0`. Equivalently the direct incidence estimate gives
`N<=floor(e(e+2)/(l-1))=3e+15`. The production numbers are:

| t | active N | defect coordinates | full coordinates |
|---:|---:|---:|---:|
| 0 | 805306374 | 268435455 | 536870919 |
| 1 | 805306375 | 357913940 | 447392435 |
| 2 | 805306376 | 447392425 | 357913951 |
| 3 | 805306377 | 536870910 | 268435467 |
| 4 | 805306378 | 626349395 | 178956983 |
| 5 | 805306379 | 715827880 | 89478499 |
| 6 | 805306380 | 805306365 | 15 |

## 3. The constant graph is exactly extension by one parameter

Suppose `t=0`, so `E` is a nonzero scalar times the equation of one
parameter `rho`. If `rho` were marked, the local calculation above
would make every point of its reduced `e`-point fiber a double root
in the coordinate projection. In an affine parameter chart this says
that `f_T(rho,X)` vanishes at all `e` roots of `f(rho,X)`. Their binary
coordinate degrees are both `e`, so they would be proportional.

This is impossible. The map `T -> [f(T,X)]` is the degree-`l` rational
normal curve followed by the injective linear map with basis
`v_0,...,v_l`. It is an immersion in every characteristic. More
elementarily, move `rho` to zero by a parameter projectivity. The
constant and linear coefficients are two independent members of the
transformed coefficient basis, so they cannot be proportional.
This also handles a marked parameter at infinity without differentiating
an inappropriate affine representative.

Therefore `rho` is unmarked. From (2) its whole fiber lies on `A`.
At each of these points `S` is a unit; thus `A=unit*(T-rho)` on `D`.
Together these two local equations generate the ambient maximal ideal,
so the fiber is reduced. It consists of `e` distinct grid points, with
nonzero syndrome weights because `W` is a unit.

This is a genuine new projective MCA hit, including the nonjoint
condition. If the whole syndrome line lay in the span of this support,
its marked lifts would also be supported there. Independence of every
`2e+2` moment columns and uniqueness of lifts on at most `e` sites would
force all the original full supports to equal it. That contradicts the
coordinate occurrence cap `l<M`. Thus the line is not contained in its
support span, and the new hit is nonjoint.

Conversely, an `e+3`-hit family has exactly `3(e+3)=3e+9` active
coordinates, each occurring `l` times. Deleting any one hit leaves all
coordinates active, as `l>=2`, and gives `t=0`.

The extension is projective. If the extra hit is infinity for the
original pair, it need not add a finite scalar to that *same* pair.
A change of parameter chart puts all `e+3` hits at finite scalars when
the base field has more than `e+3` elements, as in the production case.
This distinction is necessary for an operational count.

## 4. A moment test for graphs of degree one or two

The following general substitution lemma uses the actual syndrome
moments, not just support counts. Choose affine charts and write

```
 f(T,X)=sum_{j=0}^l v_j(X) T^j,
 lambda_T=lambda_0+T lambda_1,
 rho=b/a,       F(X)=sum_j v_j(X)b(X)^j a(X)^(l-j).
```

Let `a,b` have degree at most `t` and be coprime, with `t=0,1,2`.
Define a functional on polynomials of degree at most `d-t` by

```
                 nu(g)=lambda_0(a*g)+lambda_1(b*g).
```

Then `F` is apolar for `nu`:

```
          nu(F*g)=0  if deg(g)<=e+1-(l+1)t.                  (5)
```

Indeed the coefficient equations of the original pencil are
`lambda_0(v_0 h)=0`,
`lambda_0(v_j h)+lambda_1(v_{j-1} h)=0`, and
`lambda_1(v_l h)=0`, for `deg(h)<=e+1`.
In the expansion of (5), consecutive terms cancel because
`a*b^j*a^(l-j)=b*b^(j-1)*a^(l-j+1)`. All multipliers have degree at
most `(l+1)t+deg(g)<=e+1`. This is the full annihilator range since
`(d-t)-(e+lt)=e+1-(l+1)t`.

For an actual spare graph, `F=C` is squarefree and splits in the grid.
It follows that `nu` has a unique lift on this prescribed support `C`.
Uniqueness here is on the **specified** support, not a global unique
decoding assertion. The number of available moments is at least `deg C`.
Every coefficient of this lift is nonzero. For a root `x` with `a(x)!=0`,

```
 nu(F/(X-x))
    = a(x)^(l+1) lambda_{rho(x)}(f(rho(x),X)/(X-x)) != 0.      (6)
```

To verify the identity, set `H_j=a^(l-j)b^j` and expand
`aF/(X-x)` using the polynomial differences
`(aH_j-a(x)H_j(x))/(X-x)`, and likewise for `bF/(X-x)`.
Their degrees are at most `(l+1)t-1<=e+1`. The same consecutive
coefficient equations cancel all these terms. The terms left over
are precisely the right side of (6). Its nonvanishing is the socle
nonvanishing of the unit syndrome section, also at a repeated root
of an unmarked locator fiber. Divide (6) by `F'(x)` to obtain the
lift coefficient. If `a(x)=0`, change the parameter chart; the
homogeneous statement is the same.

Thus degrees one and two force new syndromes with exactly `4l` and
`5l` nonzero prescribed support coordinates, respectively, and
`2e+1` and `2e` available moments. They are beyond unique decoding;
there is no contradiction from their support sizes alone. At `t=3`
the cancellation multiplier can have degree `e+2`, outside the known
range `e+1`, and `deg F=2e>d-t+1`. Extending this argument to degree
three without extra information would be invalid.

## 5. The dual cubic Hankel model

There is a useful exact matrix version of the graph test. There are
`2l` binary cubic forms `m_0(X),...,m_(2l-1)(X)` over the original field
such that, for the symmetric Hankel matrices

```
 H_0=(m_(i+j))_(0<=i,j<l),   H_1=(m_(i+j+1))_(0<=i,j<l),

             det(T_1 H_0-T_0 H_1)=c*f(T_0,T_1,X),             (7)
```

where `c` is a nonzero field constant. In particular the spare graph
has the exact split-determinant certificate

```
                det(b H_0-a H_1)=c*C(X).                     (8)
```

Its degree is `l(t+3)`, all its roots are distinct grid coordinates,
and its matrix has corank exactly one at each root. Its nonsingular
values at the other active coordinates account for the full sites.
Thus a prospective counterexample must satisfy both the `M` completely
split degree-`3l` determinants (7) and the squarefree degree-`l(t+3)`
determinant (8), all on the same grid.

Here is the construction, including why the coefficients are cubic.
For the coordinate projection `q`, relative duality gives
`omega_q=O_D(l-2,e)`. The inverse unit `W^(-1)` is a section of
`O_D(-l-1,e+3)`, so it defines a functional

```
 q_* O_D(2l-1,0) -> O_X(3).
```

Precompose with the ambient parameter polynomials of degree `2l-1`.
The resulting moments `m_j` have coordinate degree three. On the
generic length-`l` fiber the functional gives a perfect pairing; the
unit is essential. Its minimal apolar locator is `f(T,X)` in the
parameter variable. In an affine parameter chart, let `B` be the
matrix of multiplication by the parameter in the basis `1,T,...,T^(l-1)`
of that fiber algebra. Then `H_1=H_0 B` and
`det(T H_0-H_1)=det(H_0) det(T-B)`. This gives proportionality to `f`
over the coordinate function field. The determinant is a polynomial,
whereas `f` is primitive as a
parameter polynomial over the coordinate polynomial ring: a common
coordinate factor would be a coordinate-constant component. Gauss's
lemma makes the proportionality factor polynomial. Both forms have
homogeneous coordinate degree `3l=e`, so this factor is a nonzero
base-field constant. This proves (7), including all coordinate
specializations. Formula (8) follows by homogeneous substitution.
At a defect coordinate, multiplication by the graph equation has a
one-dimensional kernel in the fiber algebra, even when its root is a
repeated marked parameter. This proves the corank assertion.

The word *cubic* here describes matrix entries, not cubic fibers of a
rational function. The distinction cannot be removed using only the
unit and coefficient-span inputs. An explicit control at `l=2` over
`F_1009` is

```
 c(X)=X^3+X+1,       v(X)=X^3+2X^2+3,
 f(T,X)=T^2-2c(X)v(X)T-2c(X),
 (m_0,m_1,m_2,m_3)=(-v/2,1/2,0,c).
```

The two-by-two determinant in (7) is `-f/4`. Its discriminant is
`4c(cv^2+2)`; the degree-12 factor is squarefree, so the locator is
geometrically integral. It has a unit section `w=1+vT` of `O_D(3,-9)`.
On the affine curve its inverse is `1+2cv^2-vT`. At the two points over
coordinate infinity, `T` has respectively pole order six and zero
order three, while `w` has respectively pole and zero order nine.
These orders give the asserted unit trivialization. The verifier
supplies the original affine syndrome pencil and checks its apolar
relations and divided-polynomial unit directly.

This locator does not have its degree-six fibers partitioned into
full fibers of one degree-three rational function. Otherwise its
three-dimensional coefficient space `span(1,c,cv)` would be the
pullback of binary quadratics and would satisfy a quadratic relation.
But the six polynomials `1,c,cv,c^2,c^2v,c^2v^2` are independent: their
top degrees remove the last two, and then `c(v-c)` has degree five,
which removes the two degree-six terms before the degree-three and
constant terms. The control has **no claimed large marked family**.
It is a counterexample only to forcing cubic fibers from the unit
section and coefficient span alone; the spare-graph and grid conditions
could still supply the missing rigidity.

## 6. Repeated parameters and the discriminant

For `t>0` and a marked parameter `tau`, the repeated marked sites are
exactly

```
      roots gcd_X(f(tau,X), E(tau,X))
    = roots gcd_X(f(tau,X), f_T(tau,X)).                      (9)
```

The graph's degree gives at most `t` of them on each marked fiber.
No specialization `E(tau,X)` is identically zero when `t>0`, because
`a,b` are coprime and define a nonconstant morphism. Every repeated
point has ramification index exactly two for the coordinate projection.
Assume characteristic different from two, and use the homogeneous
binary discriminant `Delta(X)=Disc_T f(T,X)`. At an active coordinate
it vanishes precisely when the spare root repeats a marked root. Such
a zero of `Delta` is simple: the unique ramified branch is smooth and
has tame index two, with all other branches unramified. Consequently,
up to nonzero constants,

```
 gcd(A,Delta) = gcd(C, product_{tau marked} E(tau,X)).        (10)
```

This is an exact discriminant filter, not an upper bound on the whole
branch divisor. It gives at most `t*M` repeated sites. In degree one,
at least `4l-M=l-2=89478483` defects therefore have **unmarked** spare
parameters. Any `2t+1` distinct defect coordinates with their spare
labels determine the graph: cross-multiplication of two candidate maps
has degree at most `2t`. At production at most 13 labeled defects suffice
for this interpolation, but obtaining these labels from unlabeled
supports is a separate reconstruction problem.

## 7. Reproduction and the remaining obstruction

Run:

```
python3 -B scripts/probes/probe_apolar_spare_graph.py
```

The program checks the production incidence arithmetic and, independently
from repository probe imports, the 64-site `F_73` cubic example and each
of its 18 single deletions. It verifies the ambient polynomial remainder
identity, the exact inactive factors, simple spare intersections, all
finite syndrome ranks, actual codeword errors and the nonjoint degree
condition. It also checks the substitution and residue identities in
Section 4 on deterministic examples over several fields, the Hankel
determinant identity (8), and the noncubic unit control of Section 5.
There are also 21 exact local repeated-parameter controls, including
the corank-one determinant and the characteristic-two discriminant exception.
All failures raise explicit exceptions; optimized Python does not disable the checks.

The remaining problem is to exclude a primitive degree-1 through degree-6
spare graph compatible with the full apolar data on `mu_(2^30)`, and to
exclude the fully saturated `e+3` family. The known cubic-fiber exclusion
applies if the entire locator is proved to come from a degree-three
rational function. None of (2)–(10) proves that assertion. In particular,
the low degree of the spare graph is not the degree of the original
locator projection. The discriminant has degree up to `2e(l-1)`, far
larger than the bound on its marked zeros, so (10) by itself does not close
the radius.
