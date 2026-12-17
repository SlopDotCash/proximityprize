# A fourth-order test for complete multiplicative fibres

Let $k$ be algebraically closed of characteristic zero or $p>100n^2$.
Let $t\in k(x)$ have degree $h$ with $q$ distinct complete simple
fibres in $\mu_n$, meaning each consists of $h$ distinct grid points.
Set $u_0=\lceil n/h\rceil$.

**Theorem.** Suppose
$$
                     q>144,\qquad 7q>4u_0+32.                 \tag{1}
$$
Let $H$ be the group of substitutions $x\mapsto\lambda x$ or
$x\mapsto\lambda/x$, $\lambda\in\mu_n$, which preserve $t$.
Then $h/|H|\le3$.

At the [smooth half-rate BLS predecessor](dense-grid-fibres.md)
**surplus three is impossible at combined dimension 134**. In that
case the locator parameter height satisfies $h\le 2^{22}$, the
surplus is at least four and at equality $h=2^{22}$ the remaining
degree $h/|H|$ is one or two. The conclusion holds at every marking,
every positive finite width, and over every field of the indicated
characteristic containing the grid. The first-failure question remains
open.

The argument starts with the [logarithmic tangent](half-successor-log-tangent.md)
used for triple contacts on the first-prime pencils. Instead of treating
the cubic coefficient as an error, we keep it as a second coordinate.
If there are four distinct conjugates of that coordinate, an interpolated
identity produces a cubic differential equation. At least one of its
coefficients must have too many zeros for its height.

## 1. Two functions and their degrees

Choose target infinity outside the images of the grid, $0,\infty$
and all ramification points. Use an affine target coordinate $T=t(x)$.
Let $U=x^n$, $v=1/(U-1)$, and denote differentiation with respect to
$T$ by a dot. Write
$$
 \{v,T\}=\frac{\dddot v}{\dot v}
          -\frac32\left(\frac{\ddot v}{\dot v}\right)^2,\qquad
 C=-\tfrac16\{v,T\},\qquad B=T+2\dot v/\ddot v .
$$
At a selected point with $T=a$ the function $v$ has a simple pole in
$z=T-a$, so neither derivative in the denominators is identically
zero. Direct differentiation gives
$$
           \dot B=3C(B-T)^2,\qquad
           B=a+C z^3+O(z^4) .                               \tag{2}
$$
Indeed a simple pole gives $B=a+O(z^3)$, and the derivative determines
the cubic term. The score $C$ is regular there. We use the elementary
chain rule
$\{f,g\}=\{f,w\}(dw/dg)^2+\{w,g\}$, obtained by differentiating
twice the logarithmic derivative formula for the composite. It implies
$\{v,T\}=\{U,T\}$, since every fractional linear map has zero Schwarzian.

The relevant degree bounds are
$$
  \deg B\le n+3h-2,\qquad \deg C\le8h,\qquad
  \operatorname{ord}_x C\ge4\quad(t(x)=\infty).               \tag{3}
$$
For the first, write $T=a_0/b$ in lowest terms with $\deg b=h$,
$W=a_0'b-a_0b'$ and $Z=x^n-1$, with primes denoting $x$-derivatives.
Put
$$
 E=2xWbZ'+xZbW'-2xZWb'-(n-1)ZWb .
$$
Then $B=(a_0 E-2xZW^2)/(bE)$ by logarithmic differentiation.
The numerator is divisible by $b$ using $W\equiv-a_0 b'\pmod b$.
Now $\deg W\le2h-2$ gives the first bound.

At a point of index $e$ for $t$ with finite image take a local
coordinate $s$. By the chain rule,
$\{U,T\}=(\{U,s\}-\{T,s\})/(dT/ds)^2$.
Each numerator term has pole order at most two by logarithmic
differentiation, and both are regular unless $t$ is ramified or
the point is $0,\infty$. The pole order is thus at most $2e$ on the
exceptional set. There $\sum e\le (2h-2)+(2h-2+2)\le4h$ by the
ramification formula and the count of its support. Above target
infinity, replacing $T$ by $1/T$ gives the factor $T^{-4}$ and a
regular Schwarzian in the reciprocal coordinate. This proves (3).
The same local calculation shows that the pole order of $\dot C$
is at most $3e$ on the same set, with no new poles.

## 2. How many distinct scores are there?

We claim
$$
                    [k(T,C):k(T)]=h/|H| .                    \tag{4}
$$
Every substitution in $H$ preserves $C$, since it sends $U$ to $U$
or $1/U$. Conversely take a conjugate $y$ of $x$ over $k(T,C)$.
In $K=k(x,y)$ we have $t(y)=t(x)$ and $\{y^n,T\}=\{x^n,T\}$.
The chain rule gives $\{y^n,x^n\}=0$. These derivatives are
well-defined in the function field since the extensions are separable.

Here is a height check to exclude unintended constants in positive
characteristic. Heights in $K$ mean total pole degrees on its smooth
projective curve. Both $x,y$ have height at most $h$ by the equation
$t(x)=t(y)$. Put $V=y^n$, $\partial=d/dU$, $w=\partial V$ and
$L=(\partial w)/w$. The Schwarzian equation gives $2\partial L=L^2$.
We have
$$
 y_x=\frac{t'(x)}{t'(y)},\quad w=(y/x)^{n-1}y_x,\quad
 L=\frac1{n x^{n-1}}\left((n-1)(y_x/y-1/x)+
       \frac{t''(x)}{t'(x)}-\frac{t''(y)}{t'(y)}y_x\right).
$$
As one-variable functions $t'$ and $t''/t'$ have degrees at most
$2h$ and $3h$ respectively, using $W/b^2$ and $W'/W-2b'/b$.
Thus $y_x,w,L$ have heights at most $4h^2,6n^2,20n^2$ by addition
of pole bounds. Every function of derivative zero used next has
height less than $100n^2$. It is constant, since a nonconstant function
of degree below $p$ is separable and has nonzero differential.

If $L=0$, first $w$ and then $V-wU$ are constant. Otherwise
$\beta=U+2/L$ is constant, followed by $\gamma=w(U-\beta)^2$
and $V+\gamma/(U-\beta)$, by differentiation. Thus $V$ is fractional
linear in $U$. If the transformation has a zero or pole over a finite
nonzero $U$-value, take a point above it. The absolute order of $V$
there is a positive multiple of $n$, but equals a local degree of $x$
of size at most $h<n$, a contradiction. Hence $y=\lambda x$ or
$\lambda/x$ for constant $\lambda\ne0$. A selected complete fibre gives
$\lambda\in\mu_n$. Counting conjugates proves (4).

## 3. Fourth-order interpolation

Suppose the degree in (4) is at least four. Seek
$$
    G(T,w)=g_0(T)+g_1(T)w,\qquad A(T,w)=a_0(T)+a_1(T)w
$$
with coefficient degrees at most $l$ for index zero and $l+4$ for index
one, where $l=4q-u_0-11$. At each selected value $a$ impose
$$
       G(T,w)-(a+w(T-a)^3)A(T,w)\equiv0\pmod{(T-a)^4}.        \tag{5}
$$
This costs at most nine linear conditions, four each for the constant
and linear terms and one for the quadratic term. There are
$2(l+1+l+5)>9q$ variables by (1), so take a nonzero solution.

Now $G(T,C)-B A(T,C)$ has poles of total degree at most
$$
             lh+8h+n+3h-2\le4qh-2 .
$$
The four extra degrees in the coefficient of $C$ are free because of
its zeros above target infinity. Each of the $qh$ selected sites
gives a zero of order at least four by (2) and (5). Hence
$$
                    B=G(T,C)/A(T,C).                         \tag{6}
$$
Indeed $A(T,C)=0$ would also give $G(T,C)=0$, impossible by (4) and
the nonzero choice. Also $B\notin k(T)$, since (2) would then put
$C$ there, with $B-T$ nonzero. The determinant
$\Delta=g_1a_0-g_0a_1$ is therefore nonzero.

Divide the four coefficients by their polynomial gcd **before** the
next step. We will recover (5) where it is needed, without assuming
the solution primitive at the marked values.

## 4. Four sheets bound the height of a cubic differential equation

Differentiating (6) and using (2) gives
$$
 \dot C=P(T,C),\quad
 P(T,w)=\frac{3w(G-TA)^2-(G_T A-G A_T)}{\Delta}
                    \in k(T)[w],\quad\deg_w P\le3 .           \tag{7}
$$
Every coefficient has degree as a rational function of $T$ at most
**96**. To see this, take a splitting field of the separable extension
and four distinct conjugates $C_1,\ldots,C_4$. Write $D_0$ for the
degree of this common cover over the target. The four rows
$$
                 (1,C_i,C_i^2,C_i^3,\dot C_i)
$$
each have a common pole divisor of degree at most $24D_0$, by (3)
and its local pole estimate $2e$ and $3e$ for $C,\dot C$. In fact
the bound on one source line is $6\sum e\le24h$, and pulling it back
costs $D_0/h$. Conjugation commutes with the unique extended derivation.
The first four columns have nonzero Vandermonde determinant. Cramer's
rule expresses each coefficient as a ratio of minors with the same
pole allowance $96D_0$. A ratio with that common allowance has height
at most $96D_0$, since the poles of the ratio are bounded by the zero
divisor of the denominator viewed as a section with this allowance.
Divide by $D_0$ for the asserted bound.

Call a selected value bad if its $h$ sites give at most two different
values of $C$. The common cover is unramified at every selected value:
all the simple inverse branches lift as power series there, so the
splitting field embeds locally into the unramified Laurent series field.
Equivalently one can count with local multiplicities. Above each bad
value at least two of the six pairs among $C_1,\ldots,C_4$ coincide
at each point of the cover. Each pair difference has height at most
$16D_0$ and is nonzero. Thus at most $6\cdot16/2=48$ values are bad.
There are **more than 96 good values** by (1).

## 5. A forced zero on every good fibre

At a good value put $z=T-a$. The normalized pair still satisfies (6).
By (2) the expression on the left of (5) vanishes to order at least
four after substituting each local branch of $C$. If its first
nonzero coefficient before order four existed, it would be of degree
at most two in $w$ and would vanish at three distinct specialized
values. Thus (5) holds for the normalized pair. It gives
$$
  a_1(a)=0,\quad g_0-a a_0=O(z^4),\qquad
                  g_1-a a_1=z^3 a_0+O(z^4).
$$
Primitivity implies $a_0(a)\ne0$. Consequently
$\operatorname{ord}_a\Delta=3$ and $g_1-T a_1=O(z^2)$.

If $g_1-T a_1$ is not identically zero, the cubic coefficient of (7),
$3(g_1-Ta_1)^2/\Delta$, is nonzero and vanishes at every good value.
This contradicts its height. Otherwise set
$$
         F=1/(T-B)=\alpha C+\beta,\qquad
         \alpha=a_1/(T a_0-g_0),\quad\beta=a_0/(T a_0-g_0).
$$
Here $\alpha\ne0$ since $\Delta\ne0$. Now $a_1=z^2 a_0+O(z^3)$ and
$T a_0-g_0=z a_0+O(z^4)$, so $\alpha$ has a zero on every good fibre.
The identity $\dot F=3C-F^2$ makes the quadratic coefficient of
$\dot C$ equal to $-\alpha$. This is the quadratic coefficient in
(7) since $C$ has degree at least four over $k(T)$. Again the height
bound is violated. This proves the theorem.

## 6. Application to the list predecessor

Use $n=2^{30},D=536870911,A=549453955,g=A-D=12583044$ and
$B_{\rm list}=154095187621958656428822154526901524485$.
Consider $M>B_{\rm list}$ messages at agreement at least $A$ with
one word, with message and monic complementary-locator affine dimensions
$r+s=134$. The [quartic count](quartic-locator-descent.md) gives
$q\ge152$, while [dense-fibre descent](dense-grid-fibres.md)
gives $h\le5064819$ for the height of the common parameter.

If $h\ge4194304$, then $u_0\le256$ so (1) holds.
As $|H|$ divides $2n$ we have $h=d_0 2^i$ with $1\le d_0\le3$.
In $[4194304,5064819]$ the only possibilities are
$(d_0,i)=(1,22),(2,21)$. In particular $h\le4194304$ always.
This proves $\lceil g/h\rceil\ge4$ since $3\cdot4194304=g-132$.
The [quotient counts](dense-grid-fibres.md#4-combined-dimension-134)
then give $d\ge r+6$ for the intrinsic message degree and at least
156 active sites. Neither the remaining symmetry cases nor the lower
heights are excluded by this argument.

## Verification

[SchwarzianFibres.lean](../../../ArkLib/Research/ProximityGap/Frontier/SchwarzianFibres.lean)
checks the differential algebra identities after the derivative rules
are supplied, the three-value test, the dimension comparison, the
collision budget, and the dyadic window. The field and geometric
argument, height estimates and application are written proofs.
[The verifier](../../../scripts/probes/probe_schwarzian_fibres.py)
checks the integer ranges and 725 exact truncated-series evaluations,
including 80 specializations with four distinct scores. These are
controls for the formulas and do not supply the geometric hypotheses.

~~~sh
python3 -B scripts/probes/probe_schwarzian_fibres.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SchwarzianFibres.lean
~~~
