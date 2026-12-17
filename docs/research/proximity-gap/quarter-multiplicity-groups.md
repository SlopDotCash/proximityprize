# Two orders at the same site and grouping by exact multiplicity

Let $K$ be an infinite field of characteristic zero or greater than
nine. Let $D>0$, $E\ge0$ be integers with $100E\le3D$. Give $X,Y$
weights $1,D$. At distinct sites $x\in G\subset K$ fix centers
$l_x\in K$. Take $G$ finite, $B\subseteq G$ and
\[
 100|G|\ge396D,\qquad |B|\ge2D .
\]
At a site use $T=X-x$ and $y=Y-l_x$. Write $u(P)$ for the least
$i+j$ among nonzero terms $T^i y^j$ of $P$, and $s(P)$ for the
least $2i+j$. Both are additive on products by multiplication of
the initial forms.

**Claim.** Take $k=8$ or $9$ and a nonzero polynomial $P\in K[X,Y]$
of weighted degree at most $kD+E$. Suppose
\[
\begin{array}{c|cc}
 &u(P)&s(P)\\ \hline
 G\setminus B&\ge4&\ge k-3\\
 B&\ge5&\ge k-2
\end{array}
\]
Then at least one of the following holds.

* A factor of $P$ linear in $Y$, primitive over $K[X]$ and of
  weighted degree $\Delta$, passes through $(x,l_x)$ at more than
  $5\Delta/2$ sites of $G$.
* $k=9$ and $P=HLC^2$ with $H\in K[X]$, $L,C$ primitive in $Y$
  of respective degrees one and four, $C$ squarefree and $L,C$
  relatively prime over $K(X)$.

In the second case **some site of $B$ has $[T y^5]P\ne0$**. This
last assertion needs no graph hypothesis. Thus a vanishing first
horizontal derivative at just this value exponent suffices to
exclude the entire exceptional shape.

[QuarterMultiplicityGroups.lean](../../../ArkLib/Research/ProximityGap/Frontier/QuarterMultiplicityGroups.lean)
checks the enumeration, both price tests, minimization from local
order data and the aggregate reduction. The orders, the geometric
degree bounds and the exceptional case are derived below. This
lemma by itself gives no operational threshold.

## Prices for the groups

Factor
\[
 P=H\prod_{m} C_m^m.
\]
Each $C_m$ is the product of the distinct primitive irreducibles
that occur with multiplicity **exactly** $m$. Omit empty groups.
Write $d_m=\deg_Y C_m$ and $\deg_{(1,D)} C_m=d_m D+e_m$.
With $h=\deg H$, additivity gives
\[
 h+\sum_m m e_m \le (k-\sum_m m d_m)D + E.
\]
In particular $d_m>0$ and the shape of pairs $(m,d_m)$ in decreasing
$m$ occurs in `shapes k k`. There are 67 shapes for $k=8$ and 97 for
$k=9$, including the empty one.

At each site put $u=u(C_m)$ and $v=s(C_m)-u$. Then $0\le v\le u$
by comparing the two weights and $u+v\le d_m$ because primitivity
prevents the reduction from being identically zero. Use
$z=\operatorname{ord}_x H$, which contributes $(z,2z)$ to $(u(P),s(P))$.
For $d=d_m\ge2$, the [local discriminant estimate](quarter-contact-discriminant.md#4-discriminant-estimates-and-rational-factors)
gives
\[
 \sum_{x\in G}\big(u(u-1)+v^2\big)\le (d-1)(dD+2e_m).
\]
Indeed $C_m$ is separable over $K(X)$ by squarefreeness and the
characteristic bound. In the local splitting argument, the
mean numbers of roots of order at least $t$ on $0<t\le1/2$ and
$1/2<t\le1$ are $u+v$ and $u-v$ respectively. Convexity for the
ordered pairs gives the stated lower bound on each discriminant
order. The upper bound is the weighted discriminant degree.
For $d=1$, $u$ is the indicator of passing through the center. In
the absence of the first conclusion its sum is at most
$5(D+e_m)/2$.

Run the following test twice. In the first test take $\lambda_m=1$
throughout. In the second, reduce it to $1/2$ precisely when
$m\ge2$ and $d_m=2$. The site price is $z$ plus the sum over
groups of
\[
 p_m(u,v)=
 \begin{cases}
 2mu/5,& d_m=1,\\
 \lambda_m m\big(u(u-1)+v^2\big)/(2(d_m-1)),& d_m\ge2 .
 \end{cases}
\]
Summing the prices, the horizontal part costs at most $h$. Each
group costs at most $m e_m+\alpha_m D$, where
$\alpha_m=m$ for a line and $\alpha_m=\lambda_m m d_m/2$ otherwise.
Consequently the total costs at most
\[
 kD+E-SD,\qquad S=\sum_m(m d_m-\alpha_m).
\]

## Finite comparison

Use integer units of $1/1680$ for every price. For lower demands
$(a,b)$ on the orders, start with the horizontal cost
$\max(a,\lceil b/2\rceil)$ on the empty shape. On adding a group,
minimize over the integer pairs $0\le v\le u$ and $u+v\le d_m$.
Add $p_m(u,v)$ to the previous cost for the remaining demands
$(a-mu,b-m(u+v))$, each truncated at zero. This gives a lower
bound for every genuine site, proved as `Site.lower`.

Let $c_6,c_7$ be the resulting costs in ordinary units for $(4,k-3)$
and $(5,k-2)$. In every shape except the one specified, at least
one of the two tests gives
\[
 c_7\ge c_6,\qquad 196c_6+200c_7+100S>100k+3 .
\]
These finite comparisons are the kernel computations `eight` and
`nine`. Since the actual total is at least
$|G|c_6+|B|(c_7-c_6)$, the inequalities on the site counts imply
that it exceeds the allowed cost. The theorem `reduce_shape`
formalizes this implication from the price bounds. The theorem
`classify` derives both prices from the individual local pairs,
horizontal cost and linear or discriminant inequalities in `Allocation`.

## The squared quartic

Write the coefficient in the exceptional case as $HLC^2$.
Set $h=\deg H$ and $e=\deg_{(1,D)}C-4D$. Then $h+2e\le E$.
At a site of $G$ away from the zeros of $H$, one has
$u(C)\ge2$ and $s(C)\ge3$ since $u(L),s(L)\le1$.
The coefficient orders of $C$ in ascending powers of $y$ are
therefore at least $(2,1,1,0,0)$. The binary discriminant has order
at least three. If either $[T y]C$ or $[y^3]C$ is zero, this bound
rises to four. In fact the two coefficient vectors become
$(2,2,1,0,0)$ or $(2,1,1,1,0)$. The determinant of the two partial
derivatives of the binary quartic gives orders $3,4,4$ by the
[shifted coefficient calculation](quarter-sylvester.md#3-the-determinants).
[Lean checks all three determinant orders](../../../ArkLib/Research/ProximityGap/Frontier/QuarterSylvesterOrders.lean).

Suppose $[T y^5]P=0$ throughout $B$. If $x\in B$ and $H(x)\ne0$
with $[y^3]C\ne0$, the specialization of $C$ has order exactly
three in $y$. The bound $s(P)\ge7$ then forces $L(x,l_x)=0$,
and $[y]L\ne0$ by primitivity. Multiplying out,
\[
 [T y^5]P=2H(x)[y]L\,[y^3]C\,[T y]C .
\]
Indeed the constant horizontal coefficient of $C^2$ starts at
$y^6$, and its linear horizontal coefficient starts no earlier
than $y^4$. Thus on $B$ outside the zeros of $H$, one of the two
increased orders always applies. The discriminant of the squarefree
quartic is nonzero, so
\[
 3(|G|-h)+|B|-h\le12D+6e .
\]
This is impossible since $3|G|+|B|\ge13.88D$ while
$12D+4h+6e\le12D+4E\le12.12D$.

## Reproduction

~~~sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuarterMultiplicityGroups.lean
~~~
