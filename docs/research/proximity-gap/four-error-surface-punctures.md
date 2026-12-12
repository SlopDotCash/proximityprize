# Four retained errors and a two-dimensional Stepanov bound

Let $n\mid p-1$ with $p$ prime, $k/n\in\{1/2,1/4,1/8,1/16\}$,
and $P=\binom n{k+1}/n$. Evaluate on a multiplicative coset
of size $n$. Uniformly in the centre and every positive interleaving
width, as $n$ grows,
$$
 p\ge n^{16/9}\qquad\Longrightarrow\qquad
             L(k+2)=O(P n^{-13/9}).                          \tag{1}
$$
The length need not be dyadic. This is a written asymptotic result
on the list size at two extra agreements. The field hypothesis
includes polynomial field sizes, but the right side is much larger
than the prize budget for polynomial $p$. No numerical constant at
length $2^{30}$ is asserted.

The [transposition approach](reflection-list-sampling.md) retains two
errors with one extra agreement. A graph estimate $O(n^{2/3})$ then
gives $O(P n^{-4/3})$. We retain four errors and both extra
agreements. The resulting two-dimensional surface admits a
Stepanov polynomial of degree $O(n^{4/3})$ with multiplicity
$\Omega(n^{2/3})$ at every counted point. Its large-multiplicity
components require a separate curve estimate.

[The four-coordinate argument](four-error-curve-wronskian.md) improves this bound by keeping the four coordinates on the lifted curves.

## 1. Columns and motions

Normalize the coset to $G=\mu_n$. Pack the interleaving rows in a basis
of the finite field extension of degree equal to the width, so
equality in that field is joint equality. Work over its algebraic
closure $K$.
Write $y$ for the received function, $L_S(X)=\prod_{a\in S}(X-a)$,
and $\mathcal P_d$ for polynomials of degree at most $d$.

A column is a set $U$ of $k+6$ sites. A message $f$ of degree
less than $k$ contributes through an ordered tuple of its four
errors $S$ in $U$. This tuple determines the message.
On $\mathcal P_5$ define
$$
 \Phi(P)=\sum_{a\in U}\frac{y(a)P(a)}{L'_U(a)}
       =\sum_{u\in S}\frac{\lambda(u)P(u)}{L'_S(u)},\qquad
 \lambda(u)=\frac{y(u)-f(u)}{L_{U\setminus S}(u)}\ne0 .
$$
The second equality is Lagrange interpolation applied to $fP$,
whose degree is at most $k+4$. Both $\Phi(L_S)$ and $\Phi(XL_S)$
vanish. Conversely we only use these two equations as necessary
conditions on the tuple. Put $m_i=\Phi(X^i)$ and
$\Delta_i=m_i m_{i+2}-m_{i+1}^2$.

We retain tuples with $\Delta_i\Delta_{i+1}\ne0$ for at least one
$i\in\{0,1,2\}$ and with the following
motion condition. For every nonzero integer vector $v$ of length
four with $\|v\|_\infty\le6$, replacing the four sites $u_i$ in
the locator by $u_i t^{v_i}$ gives nonzero derivative at $t=1$
in at least one of the two equations. The two derivatives are
$$
             -\sum_i v_i u_i\lambda(u_i),\qquad
             -\sum_i v_i u_i^2\lambda(u_i).                 \tag{2}
$$
This follows by evaluating the differentiated locator at the four
errors. We first prove that a column contains $O(n^{14/9})$
retained tuples, then verify a row lower bound.

## 2. A rational chart and independent jets

Write the tuple as $(x,y_1,z,w)$ and the two quadratic factors
as $F=X^2-aX+b$ and $H=X^2-cX+d$, with
$a=x+y_1$, $b=xy_1$, $c=z+w$ and $d=zw$. For a polynomial $J$ of
degree at most two put
$$
        M(J)=(\Phi(X^{i+j}J))_{0\le i,j\le1}.
$$
The pair of equations $\Phi(FH)=\Phi(XFH)=0$ is linear in $a,b$
with determinant up to sign $\det M(H)$. At a counted tuple this
determinant is nonzero. In fact the functional $P\mapsto\Phi(HP)$
has two nonzero evaluation weights at $x,y_1$ on $\mathcal P_3$,
so its determinant is their product times $(x-y_1)^2$. The same
holds for any choice of the pair of retained coordinates.
Thus $a,b$ are rational functions of $z,w$ of bounded degree,
regular at the tuple. This determines at most two ordered lifts
of each such $(z,w)$.

Choose $i$ for which $\Delta_i\Delta_{i+1}\ne0$. Use one of the
following three changes of variables and normalize $H$ up to a
nonzero scalar:
$$
\begin{array}{c|c|c}
 i&(r,s)&H\\ \hline
 0&(1/z,1/w)&(1-rX)(1-sX)\\
 1&(1/z,w)&(1-rX)(X-s)\\
 2&(z,w)&(X-r)(X-s).
\end{array}
$$
At $(r,s)=(0,0)$, $H=X^i$ and the matrix has determinant
$\Delta_i\ne0$. Let $F_0=X^2-a_0X+b_0$ be the resulting solution.
Then $b_0=\Delta_{i+1}/\Delta_i\ne0$ by Cramer's rule. In
particular both roots are finite nonzero, possibly equal.

The map $(r,s)\mapsto(a,b)$ has generically nonzero Jacobian.
Indeed the two coefficient pairs $(c,d)$ and $(a,b)$ determine
each other rationally by the same two equations, on an open set
containing a counted tuple since both complementary determinants
are nonzero there. Thus the coefficient maps are birational and
have mutually inverse differentials there. The ordered-to-symmetric
map from $(z,w)$ has Jacobian nonzero at $z\ne w$. Finally the
changes from $(r,s)$ are invertible on the torus.

We need a bounded loss of Taylor order even if this Jacobian
vanishes at the origin. Let $C$ be a fixed upper bound for one
plus the order there of its determinant. Such a bound exists
since the chart entries are rational of absolutely bounded degree
with denominators nonzero there. For any polynomial $P(a,b)$ of
order $m<p$ at $(a_0,b_0)$, its pullback has order at most $Cm$.
Indeed each pulled-back partial with respect to $a,b$ is computed
by the inverse Jacobian from the $r,s$ partials. Differentiation
drops order by at most one, multiplying by regular cofactors does
not lower it, and dividing by the determinant loses at most $C-1$.
Here order on rational functions is the order of the numerator
minus that of the denominator. Iterating $m$ times gives some
partial nonzero at the base point, proving the bound.

Choose positive integers $A,B$ with $4CAB<n$ and $A+nB<p$. Put
$E=\{i+nj:0\le i<A,\ 0\le j<B\}$ and use the symmetric monomials
$$
        S_{e,f}(x,y_1)=x^e y_1^f+x^f y_1^e,
        \qquad e,f\in E,\ e\le f .
$$
They are polynomials in $a,b$. Every nonzero combination has
order at most $2(AB-1)$ at either ordered pair of roots of $F_0$
in the $(x,y_1)$ plane. Indeed, in each variable the first $AB$
Taylor coefficients at a nonzero site form an invertible matrix
on the powers indexed by $E$, by the binomial Vandermonde formula
and distinct exponents below $p$. Take the tensor product. Passing
to $a,b$ cannot increase this upper bound on order, since composition
with the root-to-coefficient map cannot lower the order of a
vanishing polynomial. The pullback bound just proved therefore gives
order at most $2C(AB-1)<n$ in $r,s$.

It follows that the rational functions
$$
            z^{nj}w^{nk'} S_{e,f}(x,y_1)
                   \qquad (0\le j,k'<B)                    \tag{3}
$$
are independent. In a proposed relation clear negative powers by multiplying by
$n(B-1)$st powers of precisely the inverted variables among $r,s$. Among nonzero coefficient blocks in the
symmetric monomials, choose the least total degree of their
shifting monomials in $r,s$. Up to that degree plus $n-1$, blocks
at this least degree have disjoint monomial supports and no later
block contributes. The order estimate contradicts vanishing.

## 3. Taylor costs on the chart

There are at least $A^2B^4/2$ variables in a linear combination of
(3). We impose vanishing to order at least $D$ at every counted
$(z,w)$ by $O(D^2(A+D)^2)$ homogeneous linear equations. All
implicit constants here are absolute. We give the details since
directly expanding the entire numerator would cost too much.

In the function field with the two ordered roots of $F$ adjoined,
use total Taylor degree less than $D$ in increments of $z,w$.
At the sites in question the roots are distinct and nonzero and
$z,w$ are nonzero. Thus all four functions $u=x,y_1,z,w$ admit
Taylor expansions there. In a term $u^{i+nj}$ replace its expansion
by
$$
                u^i\left(1+\frac{u_{\rm shifted}-u}{u}\right)^{i+nj}.
$$
This is exact at every counted base point since $u^n=1$. For
the last two variables use $i=0$. The replacement is made before
the symmetric terms are added. At each total order $q<D$ the
result is symmetric in the roots and has a common denominator
and numerator of degree $O(A+q)$ in $z,w$.

Here is one explicit justification for the degree assertion.
With $a,b$ rational of bounded degree, write $\delta=a^2-4b$.
The shifted roots use the two signs of
$$
 \sqrt{\delta}\sum_{j=0}^{q}\binom{1/2}{j}
       \left(\frac{\delta_{\rm shifted}-\delta}{\delta}\right)^j
$$
together with the shifted $a$, all divided by two. This formula
uses $q<p$. Taylor coefficients of a bounded-degree rational
function at positive total order $e$ have denominator dividing
a fixed denominator to power $e+1$ and numerator degree $O(e+1)$
by geometric series. In any product of positive orders summing
to $q$ there are at most $q$ factors. The same linear bound on
degrees and denominator powers therefore applies to the square
root expansion, then again to the displayed powers of the four
functions. Inverting a root uses the other root divided by $b$.
The low powers contribute $O(A)$ more factors. Pairing the two
signs eliminates odd powers of $\sqrt\delta$ and replacing its
square by $\delta$ gives the claim. A common denominator is a
power $O(A+q)$ of a fixed bounded-degree product of the chart
denominator, the numerators of $b,\delta$, and $zw$. None vanish
at counted sites. If a column has no retained tuple there is
nothing to prove, so these are nonzero rational functions.
Clearing denominators and setting every numerator coefficient to
zero gives $O((A+q)^2)$ conditions per Taylor coefficient, hence
the claimed count.

Take $B=\lfloor n^{1/3}\rfloor$, $A=\lfloor n/(8CB)\rfloor$,
and $D=\lfloor c n^{2/3}\rfloor$ for a sufficiently small fixed
$c>0$. All the preceding size hypotheses hold for large $n$.
There are more variables than conditions. By independence (3),
a nonzero solution gives a nonzero polynomial $Q(z,w)$ after
clearing the original chart denominator. It has degree
$N=O(A+nB)=O(n^{4/3})$, since symmetric monomials of total
degree $O(A+nB)$ are polynomials of at most this degree in $a,b$.
Every counted point has multiplicity at least $D$ on $Q$.

## 4. Low and high component multiplicities

Factor $Q=\mathrm{const}\prod_i Q_i^{r_i}$ over $K$ and put
$e_i=\deg Q_i$. At a counted point off every component with
$r_i\ge D/2$, write $m_i'$ for its multiplicity on $Q_i$ and
$T=\sum_i r_i m_i'\ge D$. Then
$$
 \sum_i r_i^2 m_i'(m_i'-1)+
 \sum_{i\ne j}r_i r_j m_i' m_j'
      =T^2-\sum_i r_i^2 m_i'\ge D^2/2 .
$$
Summing the first type of multiplicities on each curve costs at
most $e_i(e_i-1)$ by intersecting with a nonzero first partial,
using the local intersection lower bound by the product of
multiplicities. The partial exists since $e_i\le N<p$ for large
$n$. The other sums cost at most $e_i e_j$ by Bézout. Hence there
are $O((N/D)^2)=O(n^{4/3})$ such points.

The remaining components have total degree at most
$2N/D=O(n^{2/3})$. Fix one of degree $e$ containing a counted
point, and restrict to the open set where the chart is valid,
all four coordinates are nonzero and pairwise distinct, and all
the complementary pair determinants are nonzero. This includes
every counted tuple above this curve. Lift to the ordered roots
$x,y_1$ by the quadratic equation for $x$ and $y_1=a-x$. There
are at most two irreducible curves upstairs, each dominating
the given curve. Indeed on this open set the cover is finite
étale of degree two by the nonzero discriminant. Each lifted
curve has degree $O(e)$ in the affine four-space of the tuple
by Bézout, using the plane equation and two bounded-degree chart
equations. In particular each projection onto a pair of coordinates
has closure of degree $O(e)$, as is also seen by pulling back a
generic line.

On a lifted component through a retained tuple, some pair of the
four coordinate functions is multiplicatively independent modulo
constants. Otherwise the subgroup they generate modulo constants
has rank one, since the curve is nonconstant and a function with
a constant positive power is constant. Thus the four functions
are constant multiples of powers of a single nonconstant function.
Along the resulting one-parameter translate through the tuple,
both locator equations hold identically. In each equation group
the monomials with equal exponent along that translate. Each group
sums to zero at the tuple. Exponent differences within groups are
ternary rows in four variables of joint rank at most three. Extend
a basis of the rows to three independent rows with coordinate
vectors, then take the signed vector of maximal minors. This is
a nonzero integer vector of sup norm at most six preserving every
group cancellation. It contradicts (2).

Project onto such an independent pair. Every projected counted
point has at most two lifts among counted tuples, since its
complementary quadratic is uniquely determined. On the smooth
projective normalization of the plane image the two coordinates
$u,v$ have degrees $O(e)$, genus $O(e^2)$ for the curve, and
$O(e)$ total zero and pole sites. The functions $u^n,v^n$ have
nonzero differentials since the coordinate degrees are positive
and below $p$ and $p\nmid n$. They are multiplicatively independent
modulo constants. Every projected grid point lifts to at least
one place with both $n$th powers one. Therefore
[Corvaja and Zannier, Theorem 2](https://ems.press/content/serial-article-files/31918#page=3)
bounds the number of retained tuples above this component by
$$
             O\left(n^{2/3}e^{4/3}+n^2e^2/p\right).
$$
Summing over the components gives
$O(n^{14/9}+n^{10/3}/p)=O(n^{14/9})$. The low-multiplicity count
has at most two ordered lifts per point as well. This proves the
column estimate.

## 5. Many quadruples or a nearly rational received word

By minimum distance set aside at most one message with fewer than
$(n-k)/2$ errors. Also discard messages with at least $k+3$ hits,
of which there are at most $\binom nk/\binom{k+3}k=O(Pn^{-2})$ by
interpolation on $k$ hits. For each remaining message write $A_0$
for its exact set of $k+2$ hits.
On its error set $E_0$ define
$\lambda(u)=(y(u)-f(u))/L_{A_0}(u)$, agreeing with the column
definition when $U=A_0\cup S$. For $i=0,1,2,3$ use the vectors
$$
        V_i(u)=(1,u,u^i\lambda(u),u^{i+1}\lambda(u)).
$$
A quadruple has $\Delta_i\ne0$ if and only if its four vectors
$V_i$ are independent. Indeed singularity means there is a nonzero
linear polynomial $B$ of degree at most one (a constant is allowed)
such that
$$
 \sum_{u\in S}\frac{u^i\lambda(u) B(u)u^j}{L'_S(u)}=0,
                  \qquad j=0,1.
$$
The two checks on four sites cut out exactly the evaluations of
polynomials of degree at most one, by Lagrange interpolation and
dimension. Thus $u^i\lambda(u)B(u)=C(u)$ on the quadruple for some
$C$ of degree at most one, precisely a linear dependence. A relation
with $B=0$ is impossible on distinct sites.

Fix $\epsilon=1/1024$. Call a system robust if each hyperplane
misses at least $\epsilon n$ errors. Suppose some two consecutive
systems are robust. There are then
$\Omega(n^4)$ quadruples independent in both systems. For details,
sample eight distinct errors uniformly in order. With probability
at least $(\epsilon/2)^8$ the first four are a basis in the first
chosen system and the last four are a basis in the second, by successive
avoidance of a hyperplane containing the previous span and exclusion
of at most seven used sites. On this eight-element set take a
largest common independent set $I$, necessarily of size at least
two since any pair is independent in both systems. If $|I|\le3$,
pick $u$ extending it in the first system and $v$ extending it in
the second. Neither extends in the other system and they are
distinct. The expression for $u$ on $I$ in the second system and the
expression for $v$ on $I$ in the first system each use at least two
indices, so their supports intersect. Replacing a common index
by both $u,v$ enlarges the common independent set, a contradiction.
A union bound over the $\binom84$ four-subsets of the sample now
gives the claim.

For each fixed motion in (2), vanishing of both derivatives fixes
at most one value of a remaining error after fixing the other
three, provided its motion coordinate is nonzero. Indeed the
ratio of the two required remaining terms determines the site,
since $p>6$ and the first term is nonzero. The finitely many
motions therefore discard only $O(n^3)$ ordered tuples. Every
message in this case contributes $\Omega(n^4)$ incidences.

Suppose instead that no two consecutive systems are robust.
For each nonrobust index $i$, on all but $\epsilon n+1$ errors
we have $u^i\lambda(u)=C_i(u)/B_i(u)$ for nonzero polynomials
of degree at most one. This follows from its hyperplane relation,
discarding any denominator zero. The different formulas for
$\lambda$ agree as rational functions because they agree on more
than five sites. Write their common value as $R_0$. The nonrobust
indices meet all three consecutive pairs, so the least such index
is at most one and the greatest at least two. If $X^i R_0$ and
$X^j R_0$ have numerator and denominator degrees at most one,
the same holds at every intermediate exponent. Indeed multiplying
a reduced fraction by $X$ first cancels any denominator factor
$X$, then increases numerator degree. Thus both $X R_0$ and
$X^2 R_0$ have this property. Writing $X R_0=C/B$ in reduced
form, either $C$ is constant or $B$ is proportional to $X$.
The possibilities for $R_0$, with $c\ne0$, are exactly
$$
 \frac cX,\qquad \frac c{X^2},\qquad
 \frac c{X(X-a)},\qquad \frac{c(X-a)}{X^2}
                  \qquad(a\ne0\text{ in the last two}).       \tag{4}
$$

The rational function $R=f+R_0 L_{A_0}$ has numerator degree at
most $k+3$ and denominator degree at most two. It agrees with the
received word except on at most $\epsilon n+3$ sites, counting
poles as exceptions. Indeed this holds on the good errors and on
the hits apart from possible denominator zeros. Consequently
**the same $R$ works for every exceptional message**. Two possible
functions agree on at least $n-2\epsilon n-6>k+5$ sites and their
cross-product difference has degree at most $k+5$.

## 6. Concentration on graphs in finite groups

We record a fixed-size sampling bound. Let $D$ be a set of $m$
distinct elements of a finite abelian group $H$, written additively.
Assume the following for a fixed $j=2$ or $3$.

* Every ordered $j$-term sum, with repetitions permitted, determines
  its multiset of summands.
* A subgroup coset containing at least $m/4$ points of $D$ has
  subgroup size at least $c_0 m^{j+1/2}$, for a fixed $c_0>0$.

For a uniformly random $h$-subset of $D$ with $h/m$ bounded
away from zero and one, every atom of the sum has probability
$$
                  O\left(\sqrt{\log m}\ m^{-j-1/2}\right).      \tag{5}
$$

Let $b(\chi)=m^{-1}\sum_{u\in D}\chi(u)$ for characters of $H$.
Orthogonality and the first property give
$\mathbb E_\chi |b(\chi)|^{2j}\le j!m^{-j}$.
For a large fixed $K_0$ let
$$
 V=\{\chi:1-|b(\chi)|^2\le K_0\log(m)/m\}.
$$
The quantity $\sqrt{2(1-|b|^2)}$ is the root mean square of
$\chi(u-v)-1$ over independent uniform $u,v\in D$. By the triangle
inequality it is subadditive under character multiplication.
Thus for $t=\lfloor c_1\sqrt{m/\log m}\rfloor$ with $c_1>0$
sufficiently small, $tV$ (products of $t$ elements) lies in
$|b|\ge1/2$, and has density $O(m^{-j})$.

If $tV$ is smaller than the subgroup generated by $V$, take a
shortest path of length greater than $t$ from the identity to an
element outside it using steps in $V$. The set $V$ is symmetric
and contains the identity. Translates of $V$ by every third vertex
through step $t-1$ are disjoint and contained in $tV$. Thus the
density of $V$ is $O(m^{-j}/t)$. Otherwise $tV$ is a subgroup.
Averaging $|b|^2$ over it gives at least $1/4$, which is the
probability that $u,v$ belong to the same coset of its annihilator
in $H$. One such coset contains at least $m/4$ sites. By the second
property the density of $tV$ is at most $c_0^{-1}m^{-j-1/2}$.
In both cases the density of $V$ has the bound (5).

To pass to a fixed size, first use independent Bernoulli bits of
probability $\rho=h/m$. The Fourier formula for a specified sum
and size has absolute value bounded by the average over $\chi$
and a uniform angle $\theta$ of
$$
 \prod_{u\in D}|1-\rho+\rho e^{i\theta}\chi(u)|
 \le \exp\{-\rho(1-\rho)m(1-\Re(e^{i\theta}b(\chi)))\}.
$$
Outside $V$ this is at most $m^{-10}$ by taking $K_0$ large.
Inside $V$, $|b|\ge1/2$ and integrating over the angle gives
$O(m^{-1/2})$ by $1-\cos t\gg t^2$ on $[-\pi,\pi]$.
The probability of size $h$ is $\gg m^{-1/2}$ by Stirling.
Dividing proves (5).

We apply (5) to the following graphs with $u$ in any subset of
$G$ of size $m\ge n/2$, omitting $u=a$ in the shifted case.
Products are used on multiplicative coordinates. The first
coordinate always belongs to $G$. The additive coordinates are in
$\mathbb F_p$, and a shifted multiplicative coordinate belongs
to the multiplicative group of any finite extension containing $a$.

* For $(u,u)$ and $(u,1/u)$ use $j=2$. The product and either
  additive sum determine the quadratic locator. A large subgroup
  coset has projection of size at least $m/4$ on $G$ and full
  additive projection, so the subgroup has size at least $mp/4$
  by coprimality.
* For $(u,u,1/u)$ use $j=3$. The product and the two sums
  determine all coefficients of the cubic locator. The additive
  projection of a large coset cannot lie on an affine line since
  a nontrivial equation $A u+B/u=C$ has at most two solutions.
  Thus the subgroup has size at least $mp^2/4$.
* For $(u,u-a)$ with $a\ne0$ use $j=2$. The two products
  determine the sum of a pair as well. Let $J$ be a subgroup
  with a coset containing graph points on a set $S$ of size at
  least $m/4$. Its first projection has size $\gg n$. Denote
  the kernel in the second coordinate by $K_1$ of order $q$.
  Since $\sum_{t\in G}|S\cap t^{-1}S|=|S|^2$, some $t\ne1$
  gives $\gg n$ sites $u$ with $u,tu\in S$. The ratios
  $(tu-a)/(u-a)$ all lie in one coset $bK_1$ by taking quotients
  in $J$ with first coordinate $t$. On the projective line the
  functions $X^n$ and $((tX-a)/(b(X-a)))^q$ are multiplicatively
  independent modulo constants, have nonzero differentials since
  $p\nmid nq$, and have four distinct zero or pole sites in total.
  [Corvaja and Zannier, Theorem 2](https://ems.press/content/serial-article-files/31918#page=3)
  gives $n\ll(nq)^{1/3}+nq/p$. Hence $q\gg\min(n^2,p)$ and
  $|J|\gg n\min(n^2,p)$.

All these subgroup bounds suffice for (5) when $p\ge n^{16/9}$.

## 7. Counting the exceptional messages

Write $A=A_0$, $h=k+2$, $L=L_A$, and $\eta=(-1)^h$.
Thus $L(0)=\eta\prod_A u$ and $L'(0)=-L(0)\sum_A 1/u$.
The rational function $R$ from Section 5 is fixed. In each case
a hit set determines at most one message.

* For $R_0=c/X$, $XR=Xf+cL$ fixes $c$ and $\sum_A u$ by its
  two leading coefficients since $\deg Xf\le k$, and fixes
  $L(0)$ by evaluation at zero. For $R_0=c/X^2$, $X^2R$ fixes
  $c$ by its leading coefficient and fixes $L(0),L'(0)$ at zero.
  The first two graphs give a proportion
  $O(\sqrt{\log n}\,n^{-5/2})$ of all $h$-sets in either case.
* For $R_0=c(X-a)/X^2$, the polynomial $X^2 R$ fixes $c$,
  $a+\sum_A u$, $a L(0)$ and $L(0)-aL'(0)$ from its leading
  two and lowest two coefficients. There are at most $n$ choices
  for $L(0)$, each determining $a\ne0$ and both sums. The triple
  graph gives the same proportion after this factor $n$.
* For $R_0=c/(X(X-a))$, first suppose $a\notin A$.
  Then $a$ is the unique nonzero finite pole of $R$. The leading
  coefficient of $X(X-a)R$ fixes $c$, and evaluating at zero and
  $a$ fixes the two products. Apply the shifted graph on $G$
  with $a$ removed if present.
* Finally if $a\in A$, write $A'=A\setminus\{a\}$. Now
  $XR=Xf+c L_{A'}$ fixes $c$ by its leading coefficient and
  $L_{A'}(0)$ at zero. Also $R$ agrees with the received word on
  $A'$ and disagrees at $a$, since $R(a)-y(a)=cL_{A'}(a)/a\ne0$.
  Thus $L_{A'}(a)$ is fixed given $a$. Let $m_0$ be the number
  of disagreements between $R$ and the received word on $G$.
  There are $m_0$ choices of $a$. For each, the shifted graph
  on the $n-m_0$ agreement sites bounds the number of $A'$ by
  $O(\sqrt{\log n}\,n^{-5/2})\binom{n-m_0}{h-1}$ since
  $m_0\le\epsilon n+3$. The extra factor is harmless:
  $$
   m_0\binom{n-m_0}{h-1}\le
   m_0 e^{-m_0(h-1)/n}\binom n{h-1}=O\left(\binom nh\right).
  $$

The exceptional messages therefore contribute at most
$O(\binom n{k+2}\sqrt{\log n}\,n^{-5/2})=O(P n^{-13/9})$.
For the robust messages, the column and row estimates give
$$
 O\left(\binom n{k+6}n^{14/9}/n^4\right)=O(P n^{-13/9}).
$$
Combining these estimates with the initial removals proves (1).
