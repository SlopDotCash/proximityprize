# A sharp square-class bound on the BLS coset

At the BLS12-381 scalar prime $p$, take any multiplicative coset
of size $n=2^{30}$, degree bound $D=2^{26}-1$ and $A=71303168$
agreements. In the [square-class setting](list-square-classes.md#scope)
the largest possible class has **15 messages**. The upper bound
holds at every positive width, for every centre, common translation
and conjugate anchor pair. Some centre and translation attain it.
This resolves the last BLS class size on these cosets. The rank and
expansion bounds remain 123 and 61 bits respectively, and the
unrestricted list threshold remains open.

Scale the variable to normalize the grid to $\mu_n$. Constant
translates have disjoint hit sets and contribute at most
$\lfloor n/A\rfloor=15$ in their own class. For a nonconstant
class use the [Pell reduction](list-square-classes.md#one-common-polynomial)
and [period argument](list-square-classes.md#periods-of-common-hits).
There is a polynomial $w$ of degree $d>0$ and distinct integer
indices of span at most $\lfloor D/d\rfloor$. At a shared hit $x$,
write $w(x)=i(y-y^{-1})/2$ with $i^2=-1$ and $y$ of odd order
$t\mid p+1$. All occupants have congruent indices modulo $t$.
The [BLS factorization](list-square-classes.md#bls-periods-and-examples)
leaves only $1,a=2437,b'=242243$ as shared periods.

## A bound using the grid

For odd $t>1$ write $Z_t$ for the number of sites admitting
$y^t=1$ in that parametrization. For every integer $e>0$ with
$2n+2etd<p$,
$$
 Z_t\le\left\lfloor\frac{n+etd}{2e+1}\right\rfloor+ed.
$$

Over an algebraic closure of the coefficient field take the smooth
projective normalization of $y^2+2iw(X)y-1=0$. Its discriminant
$4(1-w^2)$ is nonsquare since a rational square root would be
polynomial and factor $1$ into two polynomials with nonconstant
sum $2w$ after multiplying the root by a suitable scalar.
The double cover by $X$ has at most $2d$ finite branch points.
At infinity $y$ has orders $d,-d$ on two distinct branches,
as the roots have product $-1$ and sum of pole order $d$.
Thus the genus is at most $d-1$ by Riemann–Hurwitz. The function
$y$ has no finite zeros or poles.

Put $U=X^n$ and $V=y^{2t}$, of degrees $2n$ and $2td$.
Their zeros and poles lie in a set $S$ of at most four points.
The monomials $U^jV^r$ for $0\le j\le1$, $0\le r\le e$
are independent since their pole orders $jn+2tdr$ at the pole of
$y$ are distinct. A collision between rows would imply $t\mid n$.

Apply the [rectangle Wronskian proof](quarter-split-wronskian-suborbits.md#self-contained-wronskian-gcd-bound-in-large-characteristic)
starting at its second step. Independence already supplies the
only use of field generation. Subtracting one from the nonconstant
monomials gives dimension $m=2e+1$. The pole allowance has degree
$2n+2etd<p$, so the adapted orders at a regular point are distinct
modulo $p$ and the ordinary Wronskian is nonzero. Each common
point $U=V=1$ costs at least $m$. The rectangle estimate gives
$$
 m\,\#\{U=V=1\}\le 2n+2etd+\binom m2\,2d
$$
since $2g-2+|S|\le2d$. Every counted grid site yields **two**
such points, with roots $y,-y^{-1}$. They are distinct since
$y^2=-1$ contradicts odd order. Division by $2m$ proves the claim.

## Excluding sixteen and attaining fifteen

Choose $A$ hits for each of 16 messages. The sum of occupancies
beyond the first at each occupied site must be at least
$16A-n=67108864=D+1$. Period one alone can supply at most $15d\le D$
since the indices span at least 15 and period one requires $w(x)=0$.

Otherwise take the largest shared period $t$ and let $\ell+1$
be its maximum occupancy. We have $\ell td\le D$ by the congruence
and span. For $e=500$ the pole check follows from $2n+1000D<p$.
The excess from this period is at most
$$
 \ell Z_t\le\left\lfloor\frac{15n+500D}{1001}\right\rfloor
                  +500\lfloor D/t\rfloor .
$$
Smaller periods occupy at most $d$ sites if $t=a$, or $ad$ sites
if $t=b'$ since the remaining values satisfy $y^a=1$. Adding at
most 15 per such site gives respective ceilings **63,792,502**
and **59,875,182**, both insufficient.

Finally set $d=\lfloor D/15\rfloor=4473924$. Use the
[Chebyshev construction](list-square-classes.md#bls-periods-and-examples)
with zero translation and $w$ a nonzero anti-invariant scalar
times a polynomial with $d$ distinct grid roots. Choose 15 of
$\pm T_j(w)$ for positive odd $j\le15$ and undo the anchor
normalization. They give distinct base-field messages in one
class, of degrees at most $15d$. All hit at the roots, and
$15(A-d)\le n-d$ allows disjoint further hits. In higher width
use the scalar construction in the constant row and zeros elsewhere.

This is a written proof. Run the [arithmetic checks](../../../scripts/probes/list_square_fifteen.py)
with assertions enabled.

    python3 -B scripts/probes/list_square_fifteen.py
