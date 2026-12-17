# The height of a polynomial evaluated on the whole list

## How much of a second word is needed?

Let $k=2^{27}$, $n=8k$, $t=17k/16$. Take $m\ge 2^{126}$
distinct scalar messages $f_i$ of degree below $k$ agreeing at
least $t$ times each with one word on any $n$ distinct sites.
We work over a field $K$ and may extend constants at will.
All the estimates below apply at the proposed eighth-rate
threshold, conditional only on having such a list.

For $G\in K(X)[Y]$ of positive $Y$-degree $j$, let $H(G)$ be
the projective height of
$$
 [1:G(X,f_1):\cdots:G(X,f_m)].
$$
Clear the least common denominator and take the largest degree
of the resulting polynomials, including the denominator.

**Theorem.**

* If $1\le j\le m/2048$, then
  $$
  H(G)\ \ge\ j\left(\frac{k}{1760}+\frac1{55}
                       -\frac{111jk}{110m}\right). \tag{1}
  $$
  Thus **every nonconstant assignment of constants to the
  messages** needs interpolation degree greater than $m/2048$.
  Already for $1760\le j\le m/2048$, $H(G)\ge k$.
  There is no requirement on the transformed symbols.
* If the outputs are polynomials of degree below $k$ agreeing
  with one new word on **all actual hits** of the original word,
  then $j\le28$ or $j>m/2048$.
* If $G$ maps the set of messages into itself and $j\le m/2048$,
  then $j=1$. This conclusion requires no preservation of the
  hits and no assumption that the map permutes the list.

The same argument gives a quadratic determinant bound for the
space of all powers of the messages. A [second proof using
resultants](list-rational-height.md) deals with maps which are
rational in $Y$, including defective agreements.

### Why a change of weights matters

Take the average order of contact of two different messages at
each point of the projective line. Added over all points, this
is just the degree budget. Two messages agreeing with the word
at the same site have paid for at least the first layer of
contact there.

What if we change the distribution on the messages separately at
each site? Discount the messages agreeing with the word *there*,
at a small cost of increasing all the other weights. The gain
from removing pairs is linear in the discount. The cost beyond
the linear term is quadratic. The linear coefficient is positive
precisely because there are more hits than the degree budget.
The gap survives at the actual target.

Why does this tell us anything about $G$? A large pole of the
leading coefficient makes the values of a monic polynomial small
on the whole list in that local field. The roots must then
account for a lot of contact between messages. This remains true
for every choice of weights. But the poles we have to pay for
belong to one rational function, independent of those choices.
The freedom to use different local estimates on a shared global
quantity was suggested by the [December reading](list-local-heights.md).
The proof uses no conjectural arithmetic input.

## 1. The contact tree

Put $D=k-1$. At a finite place $v$ over the algebraic closure
use $F_i=f_i$, and at infinity use $F_i=u^D f_i(1/u)$ with
$u=1/X$. All these local sections are integral. Write
$d_{il}=v(F_i-F_l)$, infinite on the diagonal. Then
$$
 \sum_v d_{il}=D\qquad(i\ne l).
$$
For probabilities $p_i$ let $E_v(p)=\sum_{i\ne l}p_i p_l d_{il}$.
Contact through $q$ layers, including the diagonal, is
$$
 \sum_{i,l}p_i p_l\min(q,d_{il})
 =\sum_{r=1}^q\ \sum_{C\bmod \pi^r} p(C)^2, \tag{2}
$$
where $\pi$ is a local parameter and the classes consist of
messages with the same first $r$ coefficients.

Suppose a monic degree-$j$ polynomial $Q$ over the local field
has $v(Q(F_i))\ge h$ for every $i$, with $h$ a positive integer.
Then (2) through $h$ layers is at least $h/j$.

Here is a direct proof without splitting the polynomial.
Divide out the minimum coefficient valuation, which is
nonpositive by monicity, thus retaining demand at least $h$.
The reduction is nonzero of degree at most $j$. Every occupied
residue $c$ is a root. Denote its multiplicity by $s_c$.
After $Y=c+\pi Z$ the new minimum coefficient valuation is
at most $s_c$, since the coefficient at index $s_c$ has exactly
that valuation. After removing the content, the reduction has
degree at most $s_c$ as well. Thus the first layer in that
residue costs $p_c^2$, and the next layers by induction cost at
least $p_c^2(h-s_c)_+/s_c$. This induction uses only a nonzero
reduction of the indicated degree bound at each step.
The total is at least $h\sum p_c^2/s_c\ge h/j$ by Cauchy.
In particular
$$
 j E_v(p)\ge h(1-j\max_i p_i). \tag{3}
$$
This argument also works inside an already specified residue,
using its actual root multiplicity in the first reduction.

## 2. A weighted estimate without a second word

Let $r=1/110$, $L=1+r$. Start from the uniform weights $p^0$
at every place. At a grid site let $a$ be the mass of the
original hit class. Redistribute the weights uniformly inside
the hits and inside the misses with new hit mass
$$
 b=(La-r)_+ .
$$
Empty classes stay empty. Each resulting weight is at most
$L/m$. Write $p_v$ for these weights, leaving the uniform
distribution elsewhere.

Compare with scaling every old weight by $L$. On the hit pairs
alone the first layer saves at least
$(La)^2-b^2-L^2/m$, since this last term covers all diagonals.
All other changes also save contact. As $(La)^2-b^2\ge 2Lra-r^2$,
$$
 C:=\sum_v E_v(p_v)
 \ \le\ L^2D-2Lrt+r^2n+nL^2/m .
$$
Consequently
$$
 D-C\ \ge\ 2r(t-D)-r^2(n+D-2t)-nL^2/m
 \ \ge\ k/1760+1/55. \tag{4}
$$
The last comparison uses $nL^2/m\le1/12100$.

Multiply $G$ by the common denominator of its outputs, calling
the resulting polynomial in $Y$ now $P$. Its coefficients may
still be rational in $X$. Its outputs have degree at most
$H=H(G)$. Write $A$ for the leading coefficient in $Y$.
At infinity take the presentation $u^H P(1/u,u^{-D}Y)$, with
leading coefficient $u^{H-jD}A(1/u)$. At all finite places use
$P$ unchanged. If $h_v$ is minus the local order of that leading
coefficient, the divisor identity is $\sum_v h_v=jD-H$.
Dividing by the leading coefficient makes the local polynomial
monic, with demand at least $h_v$ on every row. Apply (3) at
the positive demands. This gives
$$
 (1-jL/m)(jD-H)\le jC.
$$
Using $H\ge0$, $D\le k$ and (4) proves (1).
The right side of (1) is concave in $j$. It exceeds $k$ at
$1760$ and at $m/2048$ for all $m\ge2^{126}$. It is strictly
positive throughout $1\le j\le m/2048$.

For the self-map assertion suppose $2\le j<1760$. Iterate the
map until its degree first reaches 1760. That degree is less
than $1760^2<m/2048$. All outputs still belong to the original
list and therefore have height below $k$, a contradiction.
This also works with a fixed scaling $X\mapsto\gamma X$ of
the entire output at each step, since the field automorphism
preserves the degree in $Y$ and the degree of each message.

## 3. Counting a second agreement at the same site

For outputs of degree at most $d$ that are polynomials agreeing
on every original hit, we can do better for small $j$.
For $29\le j<m$, put $c=114/113$. Then
$$
 d\ \ge\ ct-(c-1)n-\frac jm
              \left(n+\frac{jD}{1-j/m}\right). \tag{5}
$$

Use uniform weights, and $G$ directly with $d$ replacing $H$
at infinity. At a grid site subtract the second word symbol
before dividing by the leading coefficient. For $h=h_v\ge0$
the demand on the hit class is now $h+1$, and it is $h$ on all
other residues. Let $a$ be the original hit fraction. We claim
that the contact $E_*$ through $h+1$ layers including diagonals
satisfies
$$
 jE_*\ge h+ca-(c-1). \tag{6}
$$

For $a=0$ this follows from (3) before removing the diagonals.
For $a=1$ use demand $h+1$ directly. Otherwise the hit residue
uses $\ell$ root multiplicities of the first reduction, with
$1\le\ell\le j$. This is the point where it matters that **all**
messages in that residue get the extra demand. By Section 1,
$$
 E_*\ge a^2\max(1,(h+1)/\ell)+(1-a)^2h/(j-\ell).
$$
If $\ell=j$ then $h=0$ and we use just the first term.
For $0\le h\le\ell-1$ the lower estimate for $jE_*-h$ is
affine. Above $\ell-1$ its slope is nonnegative by Cauchy.
At $h=0$ it suffices to show $ja^2\ge ca-(c-1)$, which follows
from $4j(c-1)\ge c^2$. At $h=\ell-1$ with $b=j-\ell>0$, put
$z=1-a$. The surplus after multiplication by $b$ is
$$
 b^2-(2j-c)bz+j(j-1)z^2
 =\big(b-(j-c/2)z\big)^2
       +\big(j(c-1)-c^2/4\big)z^2\ge0 .
$$
This proves (6). Negative $h$ gives the desired lower bound
even without diagonals, since $h\le-1$.

Away from the grid use the plain uniform demand with no
first-order adjustment. Removing the diagonals costs at most
$j(\sum_v (h_v)_+ +n)/m$ in the summed inequality. By (3)
$\sum_v (h_v)_+\le jD/(1-j/m)$. Finally
$\sum_v E_v(p^0)=(1-1/m)D$, whereas $\sum_v h_v=jD-d$.
These estimates imply (5). For $29\le j\le1760$ its main term
is at least $k+k/904$ and the error is below $k/904$.
Section 2 handles the rest through $m/2048$.

## 4. The determinant of the power space

For $1\le s\le m/L$ let $\Delta_s$ be the projective height
of all $s$-row minors of the matrix with columns
$1,f,\ldots,f^{s-1}$. The Vandermonde identity gives
$$
 \Delta_s=\binom s2 D-\sum_v\min_{|I|=s}
                  \sum_{\{i,l\}\subseteq I}d_{il}.
$$
Indeed the minimum finite orders remove the common factor,
and the minimum at infinity records how much the largest minor
degree falls short of $\binom s2D$.

At each place independently choose an $s$-element set with
inclusion probabilities $s p_{v,i}$ and pair probabilities
at most $s^2p_{v,i}p_{v,l}$. These marginals are at most one.
To round them, take two fractional coordinates and move them by
opposite amounts until one becomes integral, randomizing between
the two endpoints to preserve both expectations. Their product
is concave along that segment, so each pair product has
nonincreasing conditional expectation. Since the sum is the
integer $s$, the procedure ends with an $s$-set.

The minimum is at most the expected cost at each place.
Equation (4) therefore gives
$$
 \Delta_s\ge \frac{s^2}{2}\left(\frac{k}{1760}+\frac1{55}\right)
          -\frac{sD}{2}.
$$
In particular $\Delta_s\ge s^2k/7040$ for $s\ge3520$ in this
range. This is an obstruction for the entire space of powers,
even when no particular second filling has been supplied.

## 5. Changing the filling eliminates even low nonlinear powers

There is an independent way to deal with the degrees below 29,
at the price of changing the word. This part uses a derivation in
the space of fillings. It applies to arbitrary **marked** hits
and need not keep additional hits of the initial word.

Here is a general lemma. Let $V\subseteq E^m$ have dimension
$q\ge2$ over a field $E$ of characteristic zero or greater
than $m$. Assume the all-ones vector belongs to $V$, and that
the coordinate functionals on $V$ are distinct. Choose a basis
$v_1,\ldots,v_q$ and put
$$
 F=\sum_{a=1}^q z_a v_a,\qquad
 J=1+\lfloor (m-2)/(q-1)\rfloor
$$
for independent variables $z_a$. After extending scalars to
$E(z_1,\ldots,z_q)$, the vectors $F^2,\ldots,F^J$ are linearly
independent modulo $V$. Powers are entrywise.

**Proof.** Otherwise $P(F)\in V$ for some polynomial $P$ of
degree $2\le j\le J$ over this extended field. Expand
$P(F)=\sum b_a v_a$. Use the derivation
$$
 \delta=\sum b_a\partial_{z_a}.
$$
It fixes the basis and sends $F$ to $P(F)$. Thus every
successive derivative of $F$ lies in $V$. Starting with $P_0=Y$,
the polynomials
$$
 P_{i+1}=\delta P_i+P\,\partial_Y P_i
$$
represent these derivatives, with $\delta$ acting only on the
coefficients of $P_i$. Inductively $\deg P_i=1+i(j-1)$ through
$i=q-1$. The second summand has strictly higher degree than
the first and its leading coefficient is nonzero by the
characteristic assumption. These degrees are all below $m$.
Evaluation at the $m$ distinct entries of $F$ is injective
in this degree range. The vectors $1,P_0(F),\ldots,P_{q-1}(F)$
are therefore $q+1$ independent members of $V$, impossible.

**Application to the physical sites.** Take any $m=2^{126}+1$
members of the list, with $t$ marked hits apiece, in a prime
field of size $p>2^{254}$. Take $E=K(X)$ and the rational span
of the [active templates and the ones](list-relation-degrees.md).
It has dimension $q\le111$ since the sum of relation degrees is
at most $n-t=111(t-k)$ and each active degree exceeds $t-k$.
The original filling separates the entries. We can take all
the basis vectors to be actual polynomial fillings of degree
below $k$.

In fact the generic conclusion holds for **some choice over the
original prime field**. Multiply a nonzero minor witnessing the
independence by all the nonzero pair differences of $F$.
This is a polynomial over $E$ in the $z_a$ of total degree at
most $\sum_{i=2}^J i+\binom m2<m^2<p$. It cannot vanish on all
of $K^q$. At a nonzero choice the resulting list is distinct,
realizes the marked incidences and has no nonlinear polynomial
map of degree through $J$ into **any** compatible filling.
In particular $J\ge\lceil m/110\rceil$. This is an existence
result about choosing the filling of a fixed pattern. The
conclusion for the original filling in Sections 2 and 3 had
different hypotheses.

### A first-order test at the original filling

There is also a statement at the original separating vector
$f\in V$, in the same prime-field application. A single actual
polynomial filling $g$ can obstruct **all** nonlinear relations
$P(f)\in V$ of degree $2\le d\le J$ to first order. Precisely,
with $U_d=\operatorname{span}_E(1,f,\ldots,f^d)$, it satisfies
$$
 P'(f)g\notin V+U_d \tag{7}
$$
for every such $P$. This rules out continuing a relation
along $f+\epsilon g$ with $\epsilon^2=0$, even if one changes
both the output in $V$ and all polynomial coefficients through
degree $d$.

Every element of $E^m$ has a unique interpolating polynomial
in $f$ of degree below $m$. Call a degree a pivot if it occurs
as the degree of a nonzero element of $V$ in these coordinates.
There are $q$ pivots, including zero and one, by ordinary
elimination. If no nonlinear pivot occurs through $J$ the test
is vacuous. Otherwise start with the largest such pivot $d_0$.
From the current pivot $h$, move to any pivot in
$[h+1,h+J-1]$ as long as possible. There are at most $q-3$
moves, so at termination
$$
 h+J-1\le1+(q-1)(J-1)<m .
$$
For $T\in V$ of interpolation degree $h$, the vectors
$fT,\ldots,f^{d_0-1}T$ are independent modulo $V+U_h$.
Indeed every nontrivial combination has a degree in the
pivot-free interval, with no reduction modulo the list
polynomial. Every element of $V+U_h$ of degree above $h$
has a pivot degree.

The same independence holds for some actual filling $g$ in
place of $T$. A minor witnessing independence in the quotient
is nonzero as a polynomial in the coefficients of a physical
basis of $V$ and has degree at most $d_0-1<p$. Choose those
coefficients in $K$ as before. The nonconstant part of $P'$
is nonzero, and its degree is at most $d_0-1$. Its constant
part times $g$ belongs to $V$. This proves (7). A continuing
relation would have first-order term $P'(f)g+Q(f)$ for
$\deg Q\le d$, contradicting (7).

There is a related obstruction for a **fixed** nonpolynomial
rational map $P$ of degree $j$ with $(2q-1)j<m$ and $P(f)\in V$.
Write $A$ for its pole divisor on the $Y$ projective line.
Coefficient variations of a presentation of degree $j$ have
poles bounded by $2A$, by differentiating the quotient in
homogeneous coordinates. Write $L(B)$ for the rational functions
with poles bounded by $B$. If continuation were possible in
every physical direction, their span would satisfy
$$
 P'(f)V\subseteq V+L(2A)(f).
$$
Starting at $R_0=P$ choose $R_{i+1}=P'R_i-Q_i$ with
$Q_i\in L(2A)$ so that $R_{i+1}(f)\in V$. At a finite pole
of $P$ of order $b$, the order of the pole of $R_i$ is
$b+i(b+1)$, since $b<p$ and the new order always exceeds
$2b$. All $R_i$ lie in $L((2i+1)A)$. The distinct orders imply
that $1,R_0,\ldots,R_{q-1}$ are independent. Their evaluation
stays independent since a nonzero function with fewer than
$m$ poles counted with multiplicity cannot have $m$ distinct
zeros. This contradicts $\dim V=q$. Thus some physical
direction obstructs this particular rational map. The proof
does not require that the direction work simultaneously for
different rational maps.


## 6. An intrinsic consequence for the derivative

Take **any sublist** of $M\ge2^{26}$ distinct messages with
the original agreement counts, in a prime field $p>2^{254}$.
There is no polynomial $R\in K(X)[Y]$ of degree at most
$M/2048$ in $Y$ such that
$$
 f_i'=R(X,f_i)
$$
for all members of that sublist. Here no second word or
preservation of hits is assumed. There is an automatic second
coordinate, namely the tangent of the given message, and its
required interpolation degree is linear in the sublist size.

To see this, use Section 2 with $M$ in place of $m$,
retaining the finite error in (4). For
$14000\le j\le M/2048$ we get
$$
 \frac{H(G)}{jk}\ge
 \frac1{1760}-\frac{8(111/110)^2}{2^{26}}-
                    \frac{111}{110\cdot2048}>\frac1{14000}.
$$
Now take $G=R$ if its degree $j$ lies in this interval.
The outputs have degree below $k$, impossible. If instead
$2\le j<14000$, iterate the derivation
$\partial_X+R\partial_Y$ on $Y$. After $h$ steps the
polynomial has degree $1+h(j-1)$ in $Y$ as long as these
degrees are below $p$, by the leading term calculation.
Its values are precisely $f_i^{(h)}$. Stop on first reaching
degree 14000. The degree is below $28000<M/2048$ and the
height bound again gives a contradiction.

Finally if $R$ is affine, including the constant case,
all differences have the same logarithmic derivative.
Ratios to one fixed nonzero difference have zero derivative
and are constant, since both numerator and denominator
degrees are below $p$. Thus the entries lie in a pencil
$f_i=f_1+c_i(f_2-f_1)$ with distinct constants $c_i$.
Outside the at most $D$ common roots there is at most one
hit per site, contradicting $M(t-D)>n$.


### A separate count with no word at all

There is also a simple statement for arbitrary lists, without
hypotheses on their agreements. Over a field of positive
characteristic $p$ let $A\in K[X,Y]$ have $Y$-degree $j\ge2$,
and let $B\in K[X]$. If $1+k(j-1)\le p$, at most
$$
 1+k(j-1)
$$
distinct polynomials $f$ of degree below $k$ satisfy
$A(X,f)=B(X)f'$. No degree bound on $B$ or on the coefficients
of $A$ in $X$ is needed. This includes the equation obtained by
clearing rational coefficients in $X$.

Starting at $Q_0=Y$, use
$$
 Q_{h+1}=B\partial_X Q_h-hB'Q_h+A\partial_Y Q_h.
$$
On the solution set $Q_h(X,f)=B^h f^{(h)}$ by the product rule.
The last summand has strictly higher degree in $Y$ than the
others, so $Q_h$ has degree $1+h(j-1)$ through $h=k$.
Every solution is a root of the nonzero $Q_k$ over $K(X)$.
In particular at $k=2^{27}$, $p>2^{254}$ and population at
least $2^{126}$ we must have $j>2^{99}$. The
[Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/ListDifferentialSections.lean)
includes the coefficientwise chain rule, iteration, root count
and this specialization. The stronger linear bound in Section 6
uses actual agreements and the written height argument.

A rational function in **both** variables admits a related
written estimate. Take $k\ge1$ and $R=A/B\in K(X)(Y)$ in reduced
form, now with $B$ nonconstant in $Y$, and put
$j=\max(\deg_Y A,\deg_Y B)$. Suppose $2kj<p$. At most
$(2k-1)j$ distinct $f$ of degree below $k$ can have $f'=R(X,f)$.
Indeed, put $\partial=\partial_X+R\partial_Y$.
For $h\ge1$ write
$$
 \partial^h Y=N_h/B^{2h-1}.
$$
We have $N_1=A$ and
$$
 N_{h+1}=B^2\partial_X N_h-(2h-1)B(\partial_X B)N_h
    +A\big(B\partial_Y N_h-(2h-1)(\partial_Y B)N_h\big).
$$
Hence $\deg_Y N_h\le(2h-1)j$. At a finite pole of $R$ of
order $b$, the order of the pole of $\partial^h Y$ is
$h(b+1)-1$ for $1\le h\le k$. In the splitting field the
$X$ derivative can raise pole order by at most one, whereas
the $R\partial_Y$ term raises it by $b+1$ with nonzero
coefficient. This differentiation is legitimate since the
denominator splits in a separable extension when $j<p$,
and the orders are below $p$. Thus $N_k$ is nonzero.
Every solution kills $N_k$ by the chain rule, giving the
bound.


## 7. What if the derivative is only known implicitly?

The previous count assumes a formula for a derivative. Here
we allow a polynomial relation among several derivatives. The
following is a consequence of the Taylor reconstruction and
incidence method used for [order-three lists](third-order-list-bounds.md).
The point for this argument is that singular solutions can be
counted at **lower order** by eliminating the highest derivative.

Write $J_r f=(f,f',\ldots,f^{(r)})$ and $E=K(X)$. Put
$B=224k$, and assume $p>2^{254}$, $0\le r<k$,
$1\le d$ and $d^{2^r}<p$. For every nonzero polynomial
$Q\in E[Y_0,\ldots,Y_r]$ of total degree at most $d$, the
number of distinct messages with at least $t$ hits satisfying
$Q(J_r f)=0$ is at most
$$
 M_r(d)=\sum_{h=0}^r B^{r-h}d^{\,2^h(r-h+1)}. \tag{8}
$$
Thus on any putative list of $2^{126}$ messages at the proposed
eighth-rate threshold, the monomials in the displayed jets
through the following degrees are **linearly independent over
$K(X)$**.

| Coordinates | Total degree through which independence holds |
|---|---:|
| $f,f'$ | 53193770617979 |
| $f,f',f''$ | 454868 |
| $f,f',f'',f'''$ | 42 |

In particular, producing even one nonzero relation of total
degree 42 among the third jets of all such messages would
exclude the list. The coefficients in $X$ could be arbitrarily
complicated.

### The incidence estimate

Suppose the solutions are identified with distinct points of
a variety of dimension $s$ and degree $\delta$, with each
physical evaluation represented at those points by a rational
function with numerator and denominator of degrees at most
$L\ge1$, and denominator nonzero. Then at most
$\delta(112L)^s$ such points can have $t$ hits each.

Work on irreducible components over the algebraic closure
and sum their degree bounds. On a component containing at
least two selected points, let $c$ be the number of site
equations which vanish identically after clearing denominators.
Since two distinct messages coincide on at most $D$ sites,
$c\le D$. Every other site cuts properly, so the sum of
degrees of the resulting components is at most $L$ times
the original degree by Bézout. Induct on dimension, counting
each point at least $t-c$ times in the $n-c$ proper tests.
The new factor is at most
$$
 L\frac{n-c}{t-c}\le L\frac{n-D}{t-D}<112L .
$$
The cases of a singleton or dimension zero are immediate.
This argument also applies when the parametrization is only
defined on an open set containing the selected points.

### Differential reconstruction

For $r=0$ use root counting. Factor the equation over $E$
and first treat an irreducible factor of degree $d$ and
exact order $r\ge1$. Set
$$
 S=Q_{Y_r},\qquad
 \partial=\partial_X+\sum_{i<r}Y_{i+1}\partial_{Y_i},\qquad
 \mathcal D=S\partial-(\partial Q)\partial_{Y_r}.
$$
On a solution with $S(J_r f)\ne0$, the chain rule says
that differentiation is $\mathcal D/S$. In particular for
$s\ge1$ the derivative $f^{(r+s)}$ is represented by
$N_s/S^{2s-1}$ where
$$
 N_1=-\partial Q,\qquad
 N_{s+1}=S\mathcal D N_s-(2s-1)N_s\mathcal D S .
$$
The total degree of $N_s$ is at most $d+2(s-1)(d-1)$,
since $\partial$ does not increase total degree and
$\mathcal D$ increases it by at most $d-1$. Taylor's identity
$$
 f(a)=\sum_{\ell=0}^{k-1}(a-X)^\ell f^{(\ell)}(X)/\ell!
$$
is valid because $k<p$. On clearing to the largest required
power of $S$, the numerator and denominator have degrees at
most $2kd$. This includes $r=k-1$ when no reconstruction is
needed. The jet points are distinct by their first coordinates.
The incidence estimate on the hypersurface $Q=0$ therefore
gives at most $d(Bd)^r$ regular solutions.

For the others use $\operatorname{Res}_{Y_r}(Q,S)$.
It is nonzero by irreducibility and $d<p$. Its total degree
is at most $d^2$. In fact if the degree in the last variable
is $b$, every resultant term uses $b-1$ coefficients of $Q$
and $b$ of $S$. Their total last-variable index is $b(b-1)$
by scaling that variable. The degree remaining is at most
$(b-1)d+b(d-1)-b(b-1)\le d^2$. Thus the exceptional solutions
are counted by $M_{r-1}(d^2)$. This proves (8) by induction.
A lower-order factor is already covered by $M_{r-1}(d^2)$ at
its own degree. For a product of factors use that the sum of
their degrees is at most the original degree and that the
positive powers in (8) are superadditive on nonnegative inputs.

The [arithmetic replay](../../../scripts/probes/probe_list_power_height.py)
tests each table entry and the next degree using integer
comparisons. These are sufficient cutoffs from (8). They do
not certify dependence at the next degree. The reconstruction
and elimination are written proofs.


## 8. What remains

The [generic rational theorem](list-generic-filling.md) extends
the freedom to choose the filling to rational transformations,
preserving even the individual misses of each member.

These results restrict attempts to recover a new coordinate
from an existing one. They supply no reason why a second
coordinate must exist with moderate interpolation degree.
Indeed a compatible space of rational dimension two already
consists of affine functions of the original message.
A proof of the unrestricted prize statement must still control
the number of possible entries in that situation, among others.

The [exact checks](../../../scripts/probes/probe_list_power_height.py)
test the numerical comparisons and small local examples.
The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/ListPowerHeight.lean)
covers the weight saving, removal of a factor in the height
inequality, and the local quadratic comparisons in the two
height arguments. The tree, divisor, determinant and derivation
arguments are written proofs.
