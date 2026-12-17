# A second-order discriminant test at quarter rate

At $n=2^{30}$ and $k=2^{28}$, **474,273,625 agreements** suffice
to keep the list size at most $\lfloor p/2^{128}\rfloor$, on every
injective grid over every prime field $p\ge P_{\rm BLS}$, at every
positive interleaving width. Equivalently, **599,468,199 errors**
are safe. The first failing integer is at least **599,468,200**,
an improvement of 59,497 over [the first trace bound](quadratic-trace.md).
This is a written proof with exact arithmetic checks. The crossing
itself remains open.

## Why look at the next coefficient?

A quadratic equation defines two branches. When they meet above
an ordinate divisor, the first nonintegral Taylor term usually
detects that meeting in an invariant of the linearized equation.
If all three [Hankel cuts](amplified-hankel.md) fail, their failure
forces the first coefficient to have a prescribed form. The next
coefficient is constrained as well. One more power in the resulting
congruence gives two gains. It restricts the total degree of the
exceptional divisors, and it exposes a parity constraint where
a quadratic discriminant is a square for a different reason.

This saves enough degree to retain nine quadratic triples. We can
also retain six cubic triples by counting their high-contact words
or by stopping the quotient calculation early. That leaves just two
ordinary deletion stages. The size of an auxiliary used on a single
irreducible terminal factor then affects only that case.

## The second coefficient

Use the notation of [the first trace proof](quadratic-trace.md).
In particular $K=F(X)$, $y=(Y_0,Y_1,Y_2,Y_3)$, $z=Y_4$,
$H=az^2+bz+c$ is primitive and irreducible, $T=b^2-4ac$,
and $Q$ is the squarefree product of ordinate divisors $P$ of
odd multiplicity in $T$ with $P\nmid a$. Write $q_0=\deg Q$.
Suppose $12\le d\le25$, $11\le w\le13$, and all three Hankel
determinants vanish in the function field. If $a$ involves
$s=Y_3$, we claim
$$
                  5q_0\le4d-6 .                           \tag{1}
$$
The leading coefficient is linear in $s$ since $w-8\le5$.

Fix $P\mid Q$ of multiplicity $m$ in $T$. Its degree is less than
the characteristic, so it is separable. Extend scalars to a root
$\phi$ of $P$, extending $\partial_X$ uniquely. Use $t=Y_0-\phi$
as local parameter and set $v=Y_1-\phi'$. Then
$\mathcal D t=v$ is a unit. In the local field after adjoining
a square root of a unit write
$$
 z=g+t^\alpha u,\quad g=-b/(2a),\quad \alpha=m/2,\qquad
 g=g_0+t g_1+\cdots,\quad u=u_0+t u_1+\cdots .
$$
Here $u_0\ne0$ and the unit relating $P$ to $t$ has been absorbed.
The first trace proof gives $\partial_s u_0=0$. We now have
$$
         (\alpha+1)v\,\partial_s u_1=-4u_0\partial_s^2 g_0. \tag{2}
$$

Indeed $b_1=-\partial_s z$ has half-integral part of order at least
$\alpha+1$. The coefficient of $t^\alpha$ in $\mathcal D b_1$
is the negative of the difference between the two sides of (2).
If nonzero, the term $-\mathcal D^3 b_1/24$ of $I_4$ has half order
$\alpha-2$. No other term has that order. The half parts of $b_2,b_3$
start at $\alpha$, those of $b_4,\mathcal D^2 b_1$ at least at
$\alpha-1$, and integral parts stay regular through these derivatives.
In particular an exchange from the half part in the last differentiation
has order at least $2\alpha-1$, since $t$ omits $s$. Thus the
[shifted moment test](amplified-hankel.md#a-sufficient-ramification-test)
would make the fourth determinant nonzero. The shift 32 suffices
since $\deg T\le48$, hence $m\le47$. This proves (2).

Work over the field of the other slots when considering degree in
$s$. Reduction modulo $t$ gives $\bar b^2=4\bar a\bar c$ and
$\bar a\ne0$. When $\bar a$ is linear it divides $\bar b$.
In either case $g_0$ is polynomial in $s$ and $\bar c=\bar a g_0^2$.
Since $\deg_s c\le4$, the degree of $g_0$ is at most one for
linear $\bar a$ and at most two for constant $\bar a$.
Equation (2) implies that $u_1/u_0$ is independent of $s$ in the
first case and affine in $s$ in the second. Indeed this ratio is
rational by $u^2=T/(4a^2t^m)$, and differentiating a rational
function of these bounded degrees cannot hide a nonconstant
$p$-th power. More explicitly, its numerator and denominator come
from the first two coefficients of $T/t^m$ and $a$, of degrees
at most six in $s$. Even after subtracting an affine polynomial
and clearing these denominators the degrees are below $p$.

### Three degree bounds

If $\deg_s T\ge3$, use
$$
 T=4a^2t^m(u_0^2+2t u_0u_1+O(t^2)).
$$
The first two coefficients after removing $t^m$ have degree at most
two in $s$. The possibly affine correction only occurs for constant
$\bar a$. Consequently any nonzero coefficient of $s^i$, $i\ge3$,
is divisible by $P^{m+2}$ for each $P\mid Q$. Orders at $t$ of
base polynomials detect orders at $P$ by separability. Hence
$3q_0\le2d-5$, which implies (1).

Now let $T=T_2s^2+T_1s+T_0$. We have $\deg_s b\le2$, since
$\deg_s(ac)\le5$. Then $4ac=b^2-T$ and $\deg_s a=1$ give
$\deg_s c\le3$. So $\deg_s g_0\le1$ even for constant $\bar a$.
By (2) there is a scalar unit $\lambda$ independent of $s$ with
$$
        T/t^m\equiv\lambda a^2\pmod{t^2}.                  \tag{3}
$$

Write $a=a_1s+a_0$ and homogenize the quadratic $T$ with respect
to $s$. The vector $(a_1,-a_0)$ is primitive at $t$ and lies in
the kernel of $a_0 x+a_1 y$. Use it as the second vector of a
unimodular basis. By (3) the three new coefficients have orders at
least $m,m+2,m+2$. The last coefficient is
$$
       a_1^2 T(-a_0/a_1)=(a_1 b(-a_0/a_1))^2 .
$$
The identity holds in the fraction field even if $a_1$ is a
nonunit. The order is even or infinite, hence at least $m+3$.
The discriminant changes by a unit square. It follows that
$\operatorname{ord}_P(T_1^2-4T_2T_0)\ge2m+3$.
If this discriminant is nonzero, it is divisible by $Q^5$ and
has degree at most $4d-6$, proving (1).

If the discriminant is zero, write $T=U_0 B^2$ with $U_0$
independent of $s$ and $B=B_1s+B_0$ primitive, possibly constant.
At each $P$ choose a unit coordinate of $a$. The same coordinate
of $B$ is a unit by (3) since $U_0/t^m$ is a unit. Comparing the
square of that coordinate and the mixed term modulo $t^2$ gives
$Q^2\mid a_1 B_0-a_0 B_1$. This polynomial is nonzero by the
[primitivity argument](quadratic-trace.md#what-follows-when-all-three-determinants-vanish).
As $Q\mid U_0$, degree comparison gives
$2q_0\le(d-2)+(d-1-q_0/2)-1$, proving (1) in the last case.

## Schedule and arithmetic

Use [scalar packing and the original projection](quarter-cuts.md#interpolation-and-deletion-tests).
Put $A=474273625$, $D=k-1$, $\gamma=A-D+4$. Use the order,
weight, total, last and $t+4x$ caps in that order, where $t$ is
total jet degree and $x$ counts the positive-order factors.

| Step | $m$ | $W$ | $v$ | $c$ | $C$ |
|---|---:|---:|---:|---:|---:|
| Primary | 2360 | 2310 | 4143 | 425 | 11422 |
| Early | 500 | 487 | 883 | 81 | 2410 |
| Middle for last degree one or two tests | 400000 | 389920 | 706840 | 66668 | 1928800 |
| Middle for last degree three tests | 400000 | 389920 | 706840 | 55600 | 1928800 |

For Primary the jet count $Z$, total moment $P$, weight moment
$U_w$ and local rank $R$ are
$$
 (157758196461799,\ 400177322557627280,\ 287378825599854717,\
 63498076869815408).
$$
The strict cutoff $mA-30\gamma=1113110609780$ exceeds $Dv$.
The projection margin $(mA-30\gamma)(Z-1)-DP+U_w-nR$ is
$8637586498602565$. As in [the tilted proof](tilted-quarter.md),
use multiplicity 31. The initial common product has entry caps
$(133,74,13)$. At $A-1$ the margin becomes $-358939011257386775$,
a limitation of this choice of support.

Apply the [ordinary Early comparison](tilted-quarter.md#interpolation-and-the-four-deletion-stages)
with tests $(63,4,1),(6,21,1)$ and the positive-width correction.
Its smallest margin is $257027583006705414$. At Middle the entry
caps are $(62,20,5)$. Test the following triples with the
[shifted quotient loss](shifted-quarter.md#deletion-before-the-quadratic).

| Last degree | Tested $(d,w)$ |
|---:|---|
| 1 | $(43,4),(4,15),(27,11),(22,12),(17,13),(14,14)$ |
| 2 | $(29,10),(25,11),(21,12),(15,13),(10,14)$ |
| 3 | $(17,12),(12,13),(8,14)$ |

Use slope $3/4$, allowance $\gamma$ and graded reduction
$\max(d,5\lceil w/4\rceil)$. This applies to every dominating
product, since any monomial of weight at least $w$ has at least
$\lceil w/4\rceil$ positive slots. The signed margin is smallest
at $(17,12,3)$ and equals $52766733428012125462764900988819766$.
Whenever a test applies, delete a missed factor and repeat.
The resulting terminal set has 543 triples including the empty one.
Its coordinatewise maxima are $(42,14,3)$, while the fifteen
special cases alone have maxima $(24,13,3)$.

### Fifteen special triples

Count split products by maximizing over their additive splits
as in [the partition estimate](tilted-quarter.md#accounting-for-all-trajectories).
Every split of last degree two or three has a last-linear factor.
For the irreducible alternatives use the following bounds.

* At last degree two take degrees $23,24$ for weight eleven,
  $17$ through $20$ for weight twelve and $12$ through $14$ for
  weight thirteen. Set $U=9000000$. Use the
  [first trace alternative](quadratic-trace.md#counting-the-graph),
  with $q_0\le\lfloor(4d-6)/5\rfloor$ from (1) when $a$ involves
  slot three. When it does not, retain $q_0\le2d-2$. Use the actual
  degree for the discriminant and pad to $\max(d,w)$ only for the
  ladder. All required derivative indices are at most $144000030<k$.
  The doubled moment factors are below $288000200<p$.
  For lower contact use the [same supports](quadratic-trace.md#population-arithmetic)
  $B_1$ for weight eleven and $B_2$ otherwise, with allowance
  $\gamma-U$, slope $5/7$ and the same graded reduction as Middle.
  The smallest surplus minus loss is
  $38759532902821930601207923109765656234$ at $(17,12,2)$.
  Add this proper auxiliary's cylinder cost to the larger of the
  Hankel and trace bounds.
* At last degree three and weight twelve use
  [the missed-site estimate](leading-cubic-hit.md) at degrees
  14, 15 and 16. Its factors are charged separately from the
  split alternative. The coefficient-root reserve is included.
* At last degree three and weight thirteen use the
  [content estimate](top-cubic-hit.md) for degrees nine and ten,
  and [the stopped comparison](stopped-cubic.md) at degree eleven.
  These estimates may select fewer than $A$ of a word's agreements.

For the other 528 triples use the ordinary partition bound.
In every case include the initial small and singular charges and
the outside caps $(267-2d,149-2w)$. Price aggregate deletions
at the Early and Middle supports with $(d,w)$ subtracted from
the respective entry caps. All 81,848 cofactor checks pass.

| Group | Maximizer | Total ceiling |
|---|---|---:|
| Empty | $(0,0,0)$ | 4824321188245821318431047429785262903 |
| Ordinary linear | $(21,12,1)$ | 146823921769995519292260603356655782933 |
| Ordinary quadratic | $(16,12,2)$ | 153206181255934936144360296627150554199 |
| Ordinary cubic | $(13,12,3)$ | 132677859880796577413087633813596109617 |
| Special | $(14,13,2)$ | 149323646284463436594451784427428516100 |

The worst total leaves $889006366023720284461857899750970286$
of the minimum budget. The [combined verifier](../../../scripts/probes/fourth_order_lists/second_trace.py)
also runs the three cubic certificates, compares the two Primary
count implementations and checks 322 small shifted determinant
identities. The argument for arbitrary determinant size is algebraic.

~~~sh
python3 -B scripts/probes/fourth_order_lists/second_trace.py
~~~
