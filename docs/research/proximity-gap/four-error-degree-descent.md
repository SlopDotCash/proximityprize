# A uniform list bound at two extra agreements

Let $p$ be prime, $n\mid p-1$, $k/n\in\{1/2,1/4,1/8,1/16\}$, and
$P=\binom n{k+1}/n$. Evaluate on any multiplicative coset of size $n$.
Let $L(t)$ be the maximum, over centres, of the number of distinct
interleaved words with at least $t$ joint agreements. Uniformly in
every positive width and as $n$ grows,
$$
              P/p\ \ll\ L(k+2)\ \ll\
                       P\left(n^{-5/3}+1/p\right).             \tag{1}
$$
In particular **$L(k+2)=\Theta(P/p)$ whenever $p\le n^{5/3}$**.
There is no dyadic assumption or restriction on the received word.
This is a written asymptotic theorem. The constants have not been
evaluated at $2^{30}$. The estimate addresses a particular radius.
It leaves the general prize threshold open.

For the lower bound normalize to $G=\mu_n$. Partition the monic
locators $L_A=\prod_{u\in A}(X-u)$ of $(k+2)$-sets by their
coefficient $b$ in degree $k+1$ and their constant term $c$.
There are at most $pn$ classes by the product constraint.
With $H(X)=X^{k+2}+bX^{k+1}+c$, the polynomials $(H-L_A)/X$
in a largest class have degree below $k$ and are distinct.
They agree with $H/X$ on their respective sets. Repeating the
row proves the lower bound since $\binom n{k+2}\asymp\binom n{k+1}$.

## Large fields and the source of the saving

Assume first $p\ge n^{4/3}$. Use [four retained errors](four-error-surface-punctures.md),
including its finite-extension packing and the classification in
Section 5. The [extra moment estimate](four-error-graph-concentration.md)
bounds all exceptional messages, including initial removals, by
$O(P(n^{-11/6}+1/p))$. Every other message contributes
$\gg n^4$ incidences with columns of $k+6$ sites. In a column the
four ordered errors determine the message. We show that the number
of retained tuples in each column is $O(n^{4/3})$. As a result the
robust messages contribute at most
$$
       O\left(\binom n{k+6} n^{4/3}/n^4\right)=O(Pn^{-5/3}).
$$

The bottleneck in the first surface count is a union of plane
curves along which an auxiliary polynomial has high multiplicity.
On this union it suffices to impose the Taylor equations **modulo
the equation of the union**. The saving in the number of conditions
lets us choose another polynomial with high multiplicity along
less than half the total degree. Each round uses new parameters
chosen from the current degree. This argument uses the
[transverse derivative and restriction rank calculation](four-error-jet-restriction.md#2-a-lower-bound-on-the-restriction-rank).
It does not need a torsion point estimate on the high curves.

## Start with one column

Work over the algebraic closure and write $z,w$ for the last two
errors. If the column contains a retained tuple the chart in
[Sections 2 and 3](four-error-surface-punctures.md#2-a-rational-chart-and-independent-jets)
applies. Each projected retained point determines at most two ordered
lifts. Let $C$ be the absolute constant in the inverse Jacobian
argument and take
$$
 B=\lfloor c_0 n^{1/3}\rfloor,\quad
 A=\lfloor n/(8CB)\rfloor,\quad N=\lceil C_1 nB\rceil .
$$
Here $C_1$ is an absolute degree bound chosen as in
[the auxiliary space](four-error-jet-restriction.md#1-the-auxiliary-space).
Take $c_0$ small enough that $2N<p$ for large $n$, also at equality
in the field hypothesis. We have $4CAB<n$ and $A+nB<p$.
The auxiliary space has dimension $\gg A^2 B^4\gg N^2$ and its
numerators have degree at most $N$ after clearing a common denominator
which is nonzero on the counted points.

Choose order $D=\lfloor c_1 n^{2/3}\rfloor$ with $c_1>0$ small
enough that the $O(D^2(A+D)^2)$ Taylor conditions leave a nonzero
numerator. Let $F$ be the squarefree product of all its factors
of multiplicity at least $D/2$ containing a projected retained
point. By the [low-multiplicity count](four-error-surface-punctures.md#4-low-and-high-component-multiplicities)
there are $O((N/D)^2)=O(n^{4/3})$ counted points off $F$.
Its degree $E$ satisfies $E\le 2N/D\le C_0 n^{2/3}$ for an absolute
constant $C_0$. If there are no such factors we are done.

## The iteration on a union of degree E

We may start this step with any squarefree union of degree
$0<E\le C_0 n^{2/3}$ all of whose components contain a counted
point. We bound the projected points on it. For bounded $E$ the
elementary polynomial zero bound on $G^2$ gives $En=O(n\sqrt E)$,
so it suffices to treat $E$ larger than a fixed absolute constant.
This time choose
$$
 B=\lfloor c_2\sqrt E\rfloor,\quad
 A=\lfloor n/(8CB)\rfloor,\quad N=\lceil C_1 n B\rceil,\quad
 D=\lfloor c_3 E\rfloor,\quad d=\lceil D/2\rceil .
$$
Choose $c_2>0$ sufficiently small in terms of $C_0,C_1$ to ensure
$2N<p$ as above. With $c_2$ fixed, choose $c_3>0$ sufficiently
small as specified below. Increase the bounded-degree cutoff
afterwards so all floors preserve the orders of magnitude and
$d\ge2$. In particular
$$
             A\asymp n/\sqrt E,\qquad N\asymp n\sqrt E,
             \qquad D\le A .
$$
The last inequality follows by $E^{3/2}=O(n)$ and the choice of $c_3$.

For each Taylor coefficient of total order below $D$ use the
modified numerator from the surface argument. It has degree
$O(A+D)$ with a fixed denominator invertible at the counted points.
Require the numerator to vanish modulo $F$. Among polynomials of
degree at most $b$ in two variables, the dimension modulo a nonzero
polynomial of degree $E$ is at most $(b+1)E$. Indeed multiplication
by $F$ injects the polynomials of degree at most $b-E$ into the
kernel, and subtraction of the two triangular dimensions gives
the bound, also when $b<E$. These conditions suffice at each
counted point on $F$ since the Taylor expansion there uses
$x^n=y^n=z^n=w^n=1$. Their total codimension is therefore
$$
                           O(D^2 A E).                       \tag{2}
$$
This is smaller than the auxiliary dimension for small enough
$c_3$, because $D^2 A E/N^2\ll c_3^2 E^{3/2}/n$.
In particular there is a nonzero solution.

As in [the generic choice argument](four-error-jet-restriction.md#1-the-auxiliary-space),
choose a solution $Q$ whose factors of multiplicity at least $d$
occur to that multiplicity in every solution. Let $F'$ be the product
of just the factors of $F$ occurring to multiplicity at least $d$
in $Q$. Write $e=\deg F'$. We claim $2e<E$. If $2e\ge E$, the
restriction rank $r_0$ of the original space modulo $(F')^d$
is $O(D^2 A E)$ by (2). The rank inequality applies to this
subproduct since $ed\le N$ and each of its components has a counted
point. Put $R=d(1+\lfloor N/(ed)\rfloor)$. Then
$$
 R\le 2N/e\le 4N/E=O(A),\qquad
 N^2\ll (R/d)(1+R/A)^2r_0\ll N D A.
$$
The constants here are independent of $c_3$. But
$DA/N\ll c_3$ and $c_3$ may be chosen small enough to contradict
this inequality. This proves the degree drop.

Now bound the counted points on $F$ outside $F'$. The singular
points of the squarefree union $F=0$, including intersections of
distinct components, cost $O(E^2)$ by intersecting with a generic
directional derivative, using $E<p$. At each remaining point there
is exactly one smooth component. Divide $Q$ by all factors shared
with $F$, with their full multiplicities in $Q$. At such a point
this removes less than $d$ orders, leaving at least $D-d+1\ge D/2$.
The resulting polynomial is coprime to $F$. Bézout, with local
intersection multiplicities, bounds the number of these points by
$2NE/D=O(n\sqrt E)$. Since $E^2=O(n\sqrt E)$ as well, the cost of
one step is $O(n\sqrt E)$. Recurse on $F'$ until the bounded-degree
case or the empty union. The costs form a bounded geometric sum,
so the original union accounts for $O(n\sqrt{C_0 n^{2/3}})=O(n^{4/3})$
points. This proves the required column estimate.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/SurfaceDegreeDescent.lean)
checks the half-degree implication from the rank comparison, the
singular cost inequality and the iteration with a geometric weight.
The chart, interpolation, rank estimates and their geometric application
remain written arguments.

## The smaller primes

Assume now $p<n^{4/3}$. We give the short two-error argument to
specify the dependence on $p$. Pack the rows in a finite extension
as above. Apart from at most one message by minimum distance,
each message has at least $(n-k)/2$ errors. Fix $k+2$ of its
agreements $A_0$. Take two ordered errors $u,v$ and omit one
$x\in A_0$. The column $U=(A_0\setminus\{x\})\cup\{u,v\}$
has $k+3$ sites. On polynomials of degree at most two put
$$
 \Phi(J)=\sum_{z\in U} y(z)J(z)/L'_U(z),\qquad
 L_U(X)=\prod_{z\in U}(X-z).
$$
Subtracting the message shows that $\Phi$ is a sum of evaluations
at $u,v$ with nonzero weights. In particular the two by two moment
matrix of orders zero through two is nonsingular, since its determinant
is the product of the weights times $(u-v)^2$. The equation
$\Phi((X-u)(X-v))=0$ therefore describes the graph of a Möbius
transformation in the two variable sites, determined by the column.

Retain the pair and omission only if the derivative at $T=1$ of
$\Phi((X-uT)(X-vT^\sigma))$ is nonzero for both $\sigma=1,-1$.
The derivative is
$$
 -u\lambda(u)(u-x)-\sigma v\lambda(v)(v-x),\qquad
 \lambda(u)=(y(u)-f(u))/L_{A_0}(u).
$$
The two linear factors in $x$ are independent since $u\ne v$, and
the coefficients are nonzero. At most two choices of $x$ are lost.
Thus each message contributes $\gg n^3$ incidences. The graph cannot
be a scaling or scaled reciprocal since the corresponding motion
would make the derivative zero. Its two coordinates are therefore
multiplicatively independent modulo constants, by their zeros and
poles on the projective line. Their $n$th powers have nonzero
differentials. [Corvaja and Zannier, Theorem 2](https://ems.press/content/serial-article-files/31918#page=3)
gives $O(n^{2/3}+n^2/p)$ grid points. Each pair in the column
determines the message on the remaining $k+1$ sites, and the omitted
site is then determined by its fixed $A_0$. Dividing the total over
$\binom n{k+3}$ columns by the row bound gives
$O(P(n^{-4/3}+1/p))=O(P/p)$. The singleton is absorbed. This
completes (1).
