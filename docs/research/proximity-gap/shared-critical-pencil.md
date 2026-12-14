# A quantitative gap between critical divisors of two partitions

Let $m\ge1$ and let $S$ consist of $3m$ distinct sites on the
projective line over an algebraically closed field of characteristic
zero or $p>\max(3,3m)$. Suppose two degree-$m$ rational maps
have $S$ as the union of three distinct complete simple fibres
each. Write $R_1,R_2$ for their ramification divisors. Set
$$
           g=2m-2-\deg\gcd(R_1,R_2).
$$
If their **unordered partitions** differ, then
$$
                        g\ge\min\{m,\lceil 2m/3+2\rceil\}.
$$
Here gcd means pointwise minimum. Thus for $m=268435454$ distinct
partitions have $g\ge178956972$. Specifying a common sub-divisor
of degree at least $357913935$ suffices for uniqueness, since
$2m-2=536870906$. This gives a necessary test on the quarter-rate
successor, not an existence decision.

Move infinity away from $S$. Normalize target values to
$0,\infty,1$ for each map and write them as $P_i/Q_i$ in
coprime forms of degree $m$. Rescale pairs so
$$
          P_1Q_1(P_1-Q_1)=P_2Q_2(P_2-Q_2)=L,
$$
the homogeneous locator of $S$. The four forms define a morphism
$\phi$ to projective three-space without base points. Its image
lies on the smooth cubic surface obtained by equating the two
binary cubics. Smoothness follows since the partials of each binary
cubic have no common projective zero (Euler and squarefreeness).

At a point outside $S$ all four forms are units in a local
trivialization. If both maps have differential vanishing to order
at least $r$, then $P_i'/P_i$ and $Q_i'/Q_i$ agree modulo the
$r$th power of the maximal ideal. The same holds for the
logarithmic derivative of $P_i-Q_i$. Their sum is $L'/L$.
Thus the four logarithmic derivatives equal $L'/(3L)$ to this
order. All projective coordinate ratios consequently have
differential vanishing to order at least $r$. Conversely the
ratios recover both maps. At $S$ both maps are unramified.
This proves that the common divisor is precisely the zero
divisor of the differential of $\phi$.

If the four forms are independent, take their Wronskian of
orders zero through three. It is a nonzero section of degree
$4m-12$: the four forms contribute $4m$ and the differential
weight $0+1+2+3=6$ contributes $-12$. Indeed common rescaling
and a local change of variable give the usual triangular factors,
and in a basis with distinct vanishing orders at a point the
leading coefficient is a nonzero Vandermonde since all orders are
at most $m<p$. At each common critical point of order $r$, the
adapted orders are at least $0,r+1,r+2,r+3$, as is seen after
dividing all forms by a unit among them. This costs at least $3r$
zeros. Hence $3(2m-2-g)\le4m-12$ as asserted.

If the image is a line, the two pairs span the same pencil and
the target maps differ by a projectivity. Their unordered partitions
are identical. In the remaining case the image spans a plane.
Its degree $b$ is two or three since the smooth cubic contains no
plane. Its normalization is a projective line by Lüroth's theorem.
The source maps onto this normalization with degree $\delta=m/b$.
The normalized plane parametrization has three independent degree-$b$
forms and no base point. By the same Wronskian calculation with
orders zero through two, its differential has zero divisor of
degree at most $\lfloor3(b-2)/2\rfloor=b-2$. Pulling back and
including the ramification of the degree-$\delta$ map, by the
chain rule and tame Riemann–Hurwitz the total common degree is
at most $2\delta-2+\delta(b-2)=m-2$. Thus $g\ge m$.

Equivalently, if on an affine chart $W_i=P_i'Q_i-P_iQ_i'=T J_i$
with $\deg J_i\le g_0$, then $g\le g_0$. Indeed in degree
$2m-2$ the common factors include $T$ and an infinity factor
of degree at least $2m-2-\deg T-\max_i\deg J_i$.

The overlap proof can also be checked directly. When the cubic
constants are $c_i$, use the three forms
$c_i J_i(P_i+Q_i,P_i-2Q_i,Q_i-2P_i)$. At each finite site in
$S$ their values form the multiset $(2,-1,-1)L'/T$ with no sign
ambiguity. Two labels of overlap $j$ agree at $m+2j$ sites.
If $g_0<2m/3$, each label of one partition has a label of the
other with overlap at least $m/3$ and the forms coincide identically.
Their exceptional-value sets then agree, giving the same partition.
