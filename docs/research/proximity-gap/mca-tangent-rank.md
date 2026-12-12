# Counting tangent rows by rank at the second prime

For $p=2^{30}(2^{129}+13)+1$, $n=2^{30}$, tolerance $2^{-128}$, any
injective grid in the prime field and every positive interleaving width,
the integer budget is $2n=2,147,483,648$. The following are written bounds.

| Rate | Safe through | First failure at least | Bad scalars at most | Margin |
|---|---:|---:|---:|---:|
| $1/2$ | 313,906,003 | **313,906,004** | 2,147,473,871 | 9,777 |
| $1/4$ | 535,637,031 | **535,637,032** | 2,147,469,651 | 13,997 |

The gains over [the core multiplicity argument](core-multiplicity-mca.md)
are 656,003 and 1,212,031 errors. Neither threshold is determined.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaTangentRank.lean)
proves the weighted selection and rank inequalities in §5. The
[integer verifier](../../../scripts/probes/probe_mca_tangent_rank.py)
checks the boards, height comparisons and allocations. The surface
geometry, its application to tangent costs and the resulting MCA bounds
are written mathematics.

## Why the two counts interact

A witness specifies a polynomial section of a surface. Its tangent in
the scalar direction almost recovers both received rows. To count how
often it fails, one can keep just the slope in the **coordinate**
direction on a second graph. A component contracted to one affine point
there must spend slope degree. This same slope satisfies a small
differential equation from a separate interpolation. Its leading
coefficient gives a sharper height bound than treating the whole
gradient as an arbitrary tuple of partial derivatives.

There is also a loss in charging all expensive tangents and then paying
for one curve containing the inexpensive ones. If very few directions
are inexpensive, those rows span a small space, whose population can
be estimated with a much lower degree curve. If many directions are
inexpensive, they already fill most of a determinant. Only a few
additional rows are needed to complete it. Section 5 proves an inequality
that uses both facts simultaneously.

The starting points are the [received-line interpolation](core-multiplicity-mca.md),
[Gauss graph](gauss-polar-section-heights.md),
[blow-up calculation](half-blowup-gauss-window.md) and
[tangent determinants](tangent-polar-windows.md).
The two graph counts, the slope coefficient bound and the rank allocation
below are the changes relative to those arguments.

## 1. Heads and the two ordinary equations

Use the indicated error count $e$, put $t=n-e$, $d=k-1$, and fix one
witness per bad scalar $z$, keeping its entire nonjoint support. The
[width reduction](../../../ArkLib/Data/CodingTheory/ProximityGap/InterleavingStabilityMCA.lean)
can be seen directly. On each such support, the combinations of the
rows having a joint explanation form a proper subspace. Otherwise every
coordinate has an explanation. The union over at most $p$ scalars
has size at most $1+p(p^{w-1}-1)<p^w$ for width $w$. Project outside
this union. Write $L_x(Z)=u_0(x)+Zu_1(x)$, $P_z$ for the projected
polynomial of degree at most $d$ and $T_z$ for any $t$ sites of its
witness. Work over the algebraic closure $\kappa$.

A head $Y=A(X)+ZB_1(X)$ with both degrees at most $d$ is rich if it
contains more than $K$ of these sections. Use $K=120000$ at half rate
and $60000$ at quarter rate. Two sections determine the head over the
original field. On its core of size $c$ the received pair equals
$(A,B_1)$. Each of its $N'$ sections needs at least one hit outside
that core by nonjointness, and each outside site pays at most once,
so $N'\max(1,t-c)\le n-c$. Thus $N'\le e+1$ and every rich core has
size at least $C=t-1-\lfloor e/K\rfloor$.

Let $j$ count rich heads. Finiteness follows already from determination
by two sections. Any three are collinear over $\kappa(X)$. Indeed the
determinant with rows $(1,A,B_1)$ has degree at most $2d$ and order
at least $(w-1)_+$ at a site with $w$ matches among the three.
Here $3C>n+2d$. For $j\ge2$ use a coprime polynomial direction pair
of maximum degree $h_0$ on their line. Differences are polynomial
multiples of that pair, so pair overlaps have size at most $d-h_0$.
Put
$$
 U=\max\left(\{0\}\cup\left\{
 \left\lceil\frac{2ijC-j(j-1)d}{i(i+1)}\right\rceil:1\le i<j\right\}\right).
$$
For $j\ge2$ the union has size at least $U+h_0$ by summing
$(w-i)(w-i-1)\ge0$ over covered sites with $w$ matching heads, since
$j(j-1)\ge i(i+1)$. Skip $U>n$. Assign sections on rich heads to one
such head each. On the union, every fresh scalar must cancel the same
nonzero direction at that site. Off it at most $j$ scalars are possible.
Their charge is at most
$$
                  J_j=\min\{j(e+1),U+j(n-U)\}.
$$

For the other sections choose $h=\min(j,5)$ rich heads and crop each
core to $C$ sites. Write $o_x$ for the number of cropped cores at $x$.
Use two boards $(r,s,u)$ and $(R,S,u')$ with drops $(u,u')=(1,2)$
when $h>0$ and both zero otherwise. The six rows per rate in the
verifier are indexed by $h$. For the primary put $w_0=rt-hud$,
$v=\lfloor(w_0-1)/d\rfloor$. Use $X^i Z^c Y^a$ with $i+da<w_0$,
$c+a\le s$. Impose order $r-u o_x$ at $(X-x,Y-L_x(Z))$. With
$J(k)=\sum_{a<k}(k-a)(s+1-a)$, the number of conditions is at most
$$
 nJ(r)-hC[J(r)-J(r-u)]+\binom h2d\,u^2(s+1).
$$
Translate to the line, apply the checked quadratic upper estimate on
$J(r-u o_x)$ for $0\le o_x\le h$, and count single and pair matches.
There are $\sum_{a=0}^v(s+1-a)(w_0-da)$ columns, strictly more.
Every remaining section meets each cropped core on at most $d$ of its
hits by the univariate root bound. The resulting multiplicity at its
hits is at least $w_0$, forcing the identity on the section.
The companion uses the same construction with value cap $B$.
In particular the **unconditioned** companion in row zero vanishes
on all original sections and $S\le K$ there. Every rich head divides
it by substitution at more than $S$ scalars. Hence $j$ is at most
the row-zero $B$, independently of which boards are subsequently used.

### Strict assignment and cancellation

For each irreducible primary factor $G$ let $b=\deg_Y G$,
$m=\deg_{Z,Y}G$, $W=\max(i+da)$, and $i_x$ be the ordinary site order.
All four measurements add on products by multiplication of initial
forms. Assign each remaining section to a factor with
$\sum_{T_z} i_x>W$, possible by strictness for the product. The factor
vanishes on the section. It has $b>0$ by the root bound over $\kappa(Z)$,
and $i_x\le b$ by restricting to the nonzero fiber $G(x,Z,Y)$.
Consequently $bd\le W<bt$. For such a factor,
$$
 \sum_x i_x\ge W+\delta,\qquad
 \delta=\max\{0,re-hu(C-d)-(v-b)(n-d)\}.                    \tag{1}
$$
Indeed any cofactor of value degree $b'$ and weight $W'$ has total
orders at most $W'+b'(n-d)$. Its leading value coefficient has
coordinate degree at most $W'-db'$ and vanishes at every site to
at least the excess order above $b'$. Subtract from $rn-huC$,
using $W+W'<w_0$, and also use strictness.

Keep the assigned factors dividing the companion as active common
factors. Preserve their original sections. Move every other section
lying on any of them to one such factor. Each active factor retains
a strict witness, though the new sections need only lie on it.
Divide one copy of each active factor out of the companion. Its
residual still vanishes on the noncommon sections because none of
the removed factors vanishes identically there. The product of their
assigned noncommon primary factors is coprime to this residual over
$\kappa(X,Z)$ by primitivity. Let $M,L_b$ be the sums of $m,b$ on
the active common factors. The value resultant over $\kappa(X)$
charges at most
$$
              (s-M)(B-L_b)+(v-L_b)(S-M)                   \tag{2}
$$
distinct noncommon labels by its scalar degree. A common specialized
root kills the Sylvester determinant even at a degree drop. An empty
population costs zero.

An active linear factor carrying $N'>25m$ sections must be a head.
At least $t-mn/N'$ sites kill $G(x,Z,L_x(Z))$ identically, since
every other site supplies at most $m$ hits. At each identity site the
leading coefficient in $Y$ is nonzero as a polynomial in $Z$ by
irreducibility, so at most $m$ sections actually miss. The $m+1$
sections missing fewest identity sites each miss at most $mn/(N'-m)$
of them. Every three have more than $d$ common hits since $6(t-d)\ge n$.
The determinant in $(1,z,P_z)$ vanishes by degree. Thus two sections
determine a head containing all $m+1$, also when $m=1$. Substitution
gives more than $m$ scalar roots and hence divisibility. As rich heads
were already removed, the linear price is at most $\max(25m,K)$.

## 2. Poles and lost agreements on two graphs

For an active nonlinear $G$ exclude scalars at which the leading
coefficient or the value resultant of $G,G_Y$ becomes identically
zero in $X$. This costs at most $2bm$ since the resultant is nonzero
by irreducibility and $p>b$. If none remain this cost suffices.
Use $V=-G_Z/G_Y$ and $a'=G_X/G_Y$. On a retained section
$a'=-P_z'$. Use one chart $X_{\rm old}=c+1/X$,
$Y=X^dY_{\rm old}$ for all heads, factors, sections and data.
Choose $c$ outside the grid and away from all retained velocity poles
and the zeros of the retained leading coefficients and resultants.

Multiplying the transformed equation by $X^W$ preserves $W$ by the
nonzero fiber at $c$. There is no factor $X$ by attainment of the old
weight, so localization proves irreducibility. Both plane degrees and
all site orders are preserved by the invertible changes. Transform
velocities by $X^d V_z(c+1/X)$, so their order of pole at infinity is at
most $d$. Thus $R_z=P_z-zV_z,V_z$ have reduced common denominator degree
$c_z$ equal to the sum of finite pole orders, with numerators of degrees
at most $d+c_z$. Let $\ell_z$ count selected hits where $V_z$ has a
pole or differs from $u_1(x)$, using the transformed data. At each other
selected hit $(R_z,V_z)$ equals the received pair.

Take the normalization of the closure of the graph of
$[G_X:G_Y:G_Z]$ and $[G_X:G_Y]$ in
$(\mathbf P^1)^3\times\mathbf P^2\times\mathbf P^1$ over the surface.
Write $H_X,H_Z,H_Y$ for the base point classes and $L,A$ for the
two target hyperplane classes. All are nef, meaning their degrees
on curves are nonnegative. The incidence surface of the two targets
is the blow-up of the gradient plane at $[0:0:1]$. Its exceptional
divisor pulls back to an effective divisor $B_0$ of class $L-A$.
Homogenizing the partials to $D_0=W H_X+m H_Z+b H_Y$ and dividing
on each target chart by a nonvanishing coordinate makes $D_0-L$
and $D_0-A$ effective. By projection to the base surface of degrees
at most $(W,m,b)$,
$$
 B_0 H_Z,\ A H_Z\le 2Wb,\quad H_YH_Z\le W,\quad
 H_X A\le 2bm,\quad LA\le 6Wbm.
$$
Throughout $p>\max(2rtv,2rtS,2vS,S^2)$. Sections lift at the generic
point by smoothness and extend by properness, with inverse projection
to $X$.

### Contraction of the pole components

At a finite pole of a section velocity the graph coordinates $a'$ and
$v'=G_Y/G_Z=-1/V$ are finite and $v'=0$ cuts out $B_0$. More generally
consider a component $E$ of $B_0$ through a point with finite base
coordinates, retained scalar $z$ and finite $a'$. At its generic point
the normal surface is smooth and
$$
                 dZ=-v'(dY+a'\,dX).
$$
Hence $dZ=0$ along the curve. Positive degree of $Z$ there would be
at most $B_0H_Z<p$ and therefore separable. Thus $Z=z$. Since
$G=G_Y=0$ there, the retained resultant forces constant $X$.
At least one of $Y,a'$ varies by finiteness of normalization on this
original graph. With $r_E=\operatorname{ord}_E(Z-z)$ the effective
fiber gives
$r_E\deg_E Y\le H_ZH_Y$ and $r_E\deg_E a'\le H_ZA$, hence $r_E<p$.

Write $Z-z=u^{r_E}w$ with uniformizer $u$ and $w$ a unit. At a general
smooth point of the reduced curve on the smooth locus, $dZ$ has order
$r_E-1$ and leading coefficient a nonzero multiple of $du$. Dividing
by $v'$ still gives a regular form whose restriction to the curve
vanishes, since its reduction is zero or a multiple of $du$. Thus
$dY=0$ there. The same degree guard implies constant $Y$. This leaves
**varying slope** on every such component. This argument precedes
further birational modifications, which could introduce curves with
all these coordinates constant.

### Pole and loss bounds

At each finite pole on a section use the equations $a'+P_z'(X)$ and
$v'$. They form parameters because the first is generically nonzero
on each component of the second through this point. In the normal
surface local ring, which is Cohen–Macaulay, the intersection length
can be computed in either order. On the cycle of the first equation
the section contributes at least the pole order. On the cycle of the
second the length counts zeros on normalized branches, with component
multiplicities. Since $X$ is constant there, the total on each component
is at most its slope degree. Distinct scalars use disjoint components.
This proves
$$
                   \sum_z c_z\le B_0 A=LA .                 \tag{3}
$$
Here $A^2=0$ by the slope map to a line. For background on the length
calculation see [the Stacks Project on Cartier intersections](https://stacks.math.columbia.edu/tag/0ER4)
and [principal divisors under pushforward](https://stacks.math.columbia.edu/tag/02RS).

For the lost hits, work on the **normalized slope graph alone**,
keeping the three base coordinates. The full graph dominates it and
the products of their shared classes agree by projection. At the
lifted point of a hit, if a pole divisor of the rational function $V$
passes through the point, its strict transform on the full graph lies
in $B_0$. Indeed the map is an isomorphism at the generic point of a
downstairs divisor, $a'$ is generically finite there and $1/V$ vanishes.
The strict transform maps onto the divisor, so contraction applies
over this point and gives a constant base point with varying slope.

Otherwise $V$ is regular at the point by normality and restricts to
the section velocity. Consider a component of $X=x$ through it. If
$Y=L_x(Z)$ on it with varying $Z$, restriction of $dY=VdZ-a'dX$
gives $V=u_1(x)$, since the degree of $Z$ is at most $H_XH_Z\le b<p$.
Regularity gives this equality at the hit. If the component maps to
one plane point, the slope varies by finiteness of normalization of
the smaller graph. In all other cases it maps to a curve other than
the received line in the nonzero fiber $G(x,Z,Y)=0$. Removing all
copies of that line and substituting $Y=L_x(Z)$ leaves a nonzero
polynomial of degree at most $m$, hence at most $m$ distinct scalars
per site in that case. Each contracted component with varying slope
uses at least one unit of $H_XA$ and pays for at most one scalar.
Consequently
$$
                   \sum_z\ell_z\le n(m+H_XA).               \tag{4}
$$
On the larger graph a contracted component could vary only in the
velocity, which would invalidate this last charge.

## 3. A smaller slope equation

In the transformed chart construct $J(X,Z,Y,S_1)$ with derivative
degree at most two, total $(Z,Y,S_1)$ degree at most $y$ and weight
below $lt$ for weights $(1,0,d,d-1)$. Put
$a=\lfloor(lt-1)/d\rfloor=\lfloor(lt+1)/d\rfloor$.
Impose identically
$$
 J(x+T,Z,L_x(Z)+TU,U+TC')=0\bmod T^l .
$$
On a hit choose $U=(P_z(x+T)-P_z(x))/T$ and $C'=U'$.
The root count forces the global identity at $S_1=P_z'$.
Group translated monomials $T^i(Y-L_x)^j S_1^h$ by $k=i+j,w=j+h$.
Their images use $T^{k+c}U^{w-c}(C')^c$ with $c<l-k$ and at most
$\min(w,2)+1-(w-k)_+$ choices of $h$. Thus the row count is bounded
by the sum of the smaller of these two numbers times $y+1-w$ for
$0\le k<l,\ 0\le w\le k+2$. This uses the translated scalar powers
through $y-w$. The columns sum $(y+1-w)(lt-dw+h)$ over
$0\le w\le a$, $0\le h\le\min(w,2)$.

| Rate | $(l,a,y)$ | Rows per site | Surplus |
|---|---|---:|---:|
| $1/2$ | $(11,15,306)$ | 51,496 | 919,129,241 |
| $1/4$ | $(7,14,180)$ | 12,118 | 1,207,578,933 |

For $b>a$, if $G$ does not divide $G_Y^2J(X,Z,Y,-G_X/G_Y)$,
the value resultant charges **all** its assigned labels by at most
$b(y+2m)+m(a+2b)$. Differentiating each section identity for $G$
justifies the cleared substitution even at a section with zero
separant. Otherwise write $J=\sum_{i=0}^h J_i S_1^i$ with its actual
derivative degree $h$. Since $b>a$, $J_h$ stays nonzero on $G$ and
$h\in\{1,2\}$. Substituting $C'=(S_1-U)/T$ loses at most $h$ powers
of $T$. Thus every $J_i$ has ordinary site order at least $Q=l-h$,
as $Y-L_x=TU$ detects the entire initial form.

## 4. Intersecting the slope and gradient

Take the quotient projective bundle of
$\mathcal O\oplus\mathcal O\oplus\mathcal O(-d)$ over the coordinate
line, with tautological class $H$ and base fiber $F$. The coordinates
$[T:Z:Y]$ have classes $H,H,H+dF$. Blow up $T=Z=0$ with divisor
$E_\infty$, then the disjoint received lines in their fibers with
divisors $E_x$. They miss the first center. Set
$$
 D_G=mH+WF-(m-b)E_\infty,\qquad D=H+dF,\qquad
 N'=yH+(lt-1+h)F-(y-a)E_\infty-Q\sum_x E_x.
$$
The strict surface has class $D_G-\sum i_xE_x$. Homogenization uses
base powers to fill the weight and powers of $T$ to fill plane degree.
Attainment of $W,m,b$ prevents extra components at base infinity,
$T=0$ and the first exceptional divisor respectively. Pass to a common
normal graph dominating the strict surface and the earlier graphs, by
normalizing their joint graph closure. Shared numerical products are
unchanged by projection.

### Saving one class with the leading coefficient

Each $J_i$ defines a section of $N'-iD$. Its caps are $y-i,a-i$ and
$lt-1-i(d-1)\le lt-1+h-id$. The first exceptional correction
therefore stays $y-a$, and the site corrections follow from §3.
It suffices to divide at generic points of exceptional divisors
because the ambient blow-ups are smooth.

Let $\tau$ be the section of $D$ obtained from $T$ times the $d$th
power of the base coordinate cutting out infinity. It is 1 in the
affine trivialization. For the signed slope $[u:v]=[-G_X:G_Y]$
the two sections of $A$ have no common zeros. On the common graph,
$$
                  \sum_{i=0}^h J_i(\tau u)^i v^{h-i}=0 .
$$
All summands lie in the same class and the identity holds on the dense
affine open. The rational section $J_h\tau/v$ has no divisorial poles.
At a divisor with $\operatorname{ord}v>\operatorname{ord}\tau$, $u$
is a unit. Dividing the identity by $(\tau u)^h$ shows that $J_h$
vanishes to order at least $\operatorname{ord}v-\operatorname{ord}\tau$.
At other divisors the assertion follows immediately. Normality extends
the section everywhere. It is nonzero, proving that $N-A$ is effective for
$$
 N=N'-(h-1)D=Y_0H+T_0F-(Y_0-A_0)E_\infty-Q\sum E_x,\quad
 (A_0,Y_0,T_0)=(a+1-h,y+1-h,lt-1+h-(h-1)d).
$$
The argument works at base points of the coefficient tuple, including
points on the boundary. In particular $H_X A\le F N=A_0m+b(Y_0-A_0)$
on the surface.

### A nef bound for the gradient

Use the original strict set of $t$ hits to choose
$0\le\lambda_x\le(i_x-1)_+$ with sum $W-t$, initially zero elsewhere.
This is possible since $\sum_{T_z}i_x>W\ge bd>t$ here. If
$\delta\ge n$, increase the weights to sum $W$, using all sites.
The total capacity is at least $W+\delta-n$ by (1).
In either case $\sum i_x\lambda_x\ge (W-t)^2/t$ by Cauchy on the
initial weights.

Put $M_0=D_G-\sum\lambda_x E_x$. The corrected partials give
effective $M_0-L$ by dividing by a gradient coordinate. For nefness
first decompose
$$
 D_G=(m-b)(H-E_\infty)+b(H+dF)+(W-bd)F .
$$
These classes are generated by the resolved pencil, the twisted
bundle and the base projection. The restriction of $M_0$ to $E_x$
is $m f+\lambda_x s_0$ with ruling fiber $f$ and negative section
$s_0$ on the first Hirzebruch surface, nef since $m\ge\lambda_x$.
On $E_\infty$ there is no site correction. Other vertical curves of
plane degree $c$ cost at least $bc$ before correction and lose at
most $\lambda_x c$ by intersection with the received line. On
horizontal curves outside $E_\infty$, the class $H$ is nonnegative
by the pencil, hence $D_G$ contributes at least $W$ times base degree.
Each $E_x$ intersects such a curve in at most its base degree by the
effective strict fiber. Thus $M_0$ is nef.

Intersect first with $A$, then with $M_0$, to get
$$
 LA\le M_0 A\le M_0N
 =D_G^2 D_J-Qm\sum_x(i_x+\lambda_x)-(Y_0-Q)\sum_x i_x\lambda_x,
$$
where $D_J=N+Q\sum E_x$ and the last expression uses the strict surface
in the ambient threefold. This order avoids requiring nefness of $N$.
For clarity, the nonzero products before the site blow-ups are
$H^3=-d,H^2F=1,HE_\infty^2=d,FE_\infty^2=-1,E_\infty^3=2d$
from the projective bundle relation and the normal bundle
$\mathcal O(-d)^{\oplus2}$. Each received line has normal bundle
$\mathcal O(1)\oplus\mathcal O$, so $E_x^3=-1,D_GE_x^2=-m$,
$D_J E_x^2=-Y_0$. Terms with one exceptional factor and two
pullbacks vanish. Expanding gives
$$
 D_G^2D_J=m[2A_0W+2b(T_0-A_0d)]
  +Y_0b(2W-bd)-2bA_0(W-bd)-b^2T_0 .
$$

### Uniform charges

Use $w=\min(bt,w_0)-1$. We charge (3) by $H_bm+E_b$ and (4) by
$F_bm+I_b$. For $b\le a$ take
$(H_b,E_b,F_b,I_b)=(6bw,0,(2b+1)n,0)$ directly by §2.
For $b>a$ in the slope identity case set $q=l-2$ and take
$$
\begin{aligned}
 H_b&=2(a-q-1)w+2b(lt+1-ad)-q\delta+(q+1)t\,\mathbf1_{\delta<n},\\
 E_b&=yb(2w-bd)-2ba(w-bd)-b^2(lt-1)
      -(y-q-1)\lfloor (w-t)^2/t\rfloor,\\
 F_b&=(a+1)n,\qquad I_b=b(y-a)n .
\end{aligned}
$$
Indeed insert the three sum bounds in the product above. Its continuous
upper estimate has derivative in $W$ equal to
$2(A_0-Q)m+2(Y_0-A_0)b-2(Y_0-Q)(W-t)/t>0$
by $m\ge b$, $Y_0>A_0>Q$ and $W<bt$.
One can thus use $w$ before rounding. The verifier compares the
slope in $m$ and the constant term separately for $h=1,2$.

## 5. Counting all ranks of a tangent determinant

At the generic coordinate $X$ the plane curve of $G$ is irreducible
by primitivity. A retained section is a smooth rational point, so the
curve is geometrically integral. Over the separable closure the
components are conjugate and only one contains that fixed point.
Pure inseparability cannot split the underlying component and generic
multiplicity would preclude smoothness there.

Use plane monomials through degree $z$ and order $o$ as in the table
below, with $M_z=\binom{z+2}2$, $f=\min(j,3,z+1)$,
$F_0=M_z-f$. Choose $f$ fixed rich heads as rows. They are independent
over $\kappa(X)$ by products of separating linear forms. Project
the tangent rows $(R_i,V_i)$ modulo these fixed evaluation rows.
Any independent $F_0$ of them complete a nonzero determinant and satisfy
$$
 \sum_i (z c_i+o\ell_i)\ge
 g=o(F_0t+fC)-n\binom{o+2}3-dz(z+1)(z+2)/3 >0.
$$
Indeed clearing each variable denominator to power $z$ gives degree
at most $dz(z+1)(z+2)/3+z\sum c_i$. Translate the columns by the received
pair at a site, a unit triangular operation. With $w'$ matching regular
rows, every term vanishes to order at least $ow'-\binom{o+2}3$
by summing all column shortfalls below $o$.

**Rank inequality.** Suppose the total variable cost is at most $E$,
and at most $B_r$ variable rows lie in the span of any $r<F_0$
independent projected rows. Then the number of variable rows is at most
$$
                \max_{r<F_0}\{B_r+(F_0-r)E/g\}.            \tag{5}
$$
Otherwise every partial independent family of size $r$ has strictly
more than $(F_0-r)E/g$ available extensions. Choose the least expensive
extension at each step. If $a_{r+1}$ is its cost, start at $a_0=0$.
The available sets are nested and each available row has cost at least
$a_{r+1}$. Charge the increment $a_{r+1}-a_r$ to every available row.
A row pays at most its cost. Since the full determinant requires
$\sum a_{r+1}\ge g$, at least one increment is positive. Hence
$$
 E>\frac Eg\sum_{r=0}^{F_0-1}(F_0-r)(a_{r+1}-a_r)
   =\frac Eg\sum_{r=0}^{F_0-1}a_{r+1}\ge E ,
$$
a contradiction. [The Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/McaTangentRank.lean)
uses the same charge as an invariant during selection and works also
when the rows do not span.

For $k'=r+f\le z$, at most $k'$ distinct tangent pairs can lie in
that span before projection, by separating $k'+1$ points with products
of linear forms. Each pair is a single line in the primal plane and
contains at most $m$ points of the nonlinear curve. Use $B_r=k'm$.
Otherwise choose the least $z'\le z$ with $M_{z'}>k'$. Projection
to those lower degree columns gives a nonzero polynomial through all
the corresponding pairs. Use $B_r=2z'bm$.

To justify the latter estimate, tangent pairs represent primal lines
$Y=R T+V Z$. The tangent map of a nonlinear plane curve is nonconstant
and has degree at most $m(m-1)<p$ by a general polar. Thus it is
separable. Differentiating incidence at a general moving point shows
that its tangent covector and the derivative of the covector annihilate
the point. This recovers the point as tangent to the dual curve.
A dual line is impossible, and dual degree at most $z$ would imply
$m\le z(z-1)$ by a general polar on the dual. The bands ensure
$m>z(z-1)$. Hence the polynomial, homogenized at its actual degree,
cuts the dual properly (a nonzero constant leaves no points).
Substitute the gradient. At $[Z:Y:T]=[0:1:0]$ the primal multiplicity
is at least $m-b$ and the partials vanish to order at least
$(m-b-1)_+$. Subtracting the local product from Bézout leaves at most
$z'b(2m-b-1)\le2z'bm$ affine points, including when $m=b$.
Distinct scalars give distinct primal points.

Use (5) with $E=z(H_bm+E_b)+o(F_bm+I_b)$, adding $2bm$ for exclusions.
For the transverse alternative, a tangent off the common head line
has a nonzero determinant against one head and the primitive direction.
After clearing it has degree at most $d+h_0+c_i$ and at least
$t-\ell_i+U+h_0-n$ roots from covered regular hits. On-line tangents
use the linear polar. The price including exclusions is then
$$
       4bm+((H_b+F_b)m+E_b+I_b)/(t+U-n-d).
$$

| Rate and rich count | $(z,o)$ bands by plane degree $m$ |
|---|---|
| Half, $j=0$ | Through 6 use $(1,1)$, through 12 use $(3,2)$, through 182 use $(4,3)$, then $(14,12)$ |
| Half, $j=1,2$ | $(1,1)$ throughout |
| Half, $j\ge3$ | Transverse |
| Quarter, $j\le3$ | Same first three bands as half at zero, then $(14,10)$ |
| Quarter, $j\ge4$ | Transverse |

## 6. Finite allocation

For each feasible $j$ choose integers
$\alpha\ge\max(25,a+4v,B+v)$ and $\beta\ge\max(y,K,s-S)$.
This covers both the linear and the proper slope resultant cases by
$\alpha m+\beta b$. Raise $\alpha$ to cover all final-band slopes
in $m$, and raise $\beta$ to cover all prices at both endpoints of
each band clipped to $b\le m\le S$. For fixed $b$ and rank these are
affine inequalities. Sum to obtain $\alpha M+\beta L_b$ for the active
factors. Adding (2) makes the bill increasing in $M$ for fixed $L_b$,
then increasing in $L_b$ at $M=S$. Including the heads gives
$$
                J_j+(s-S)(B-v)+\alpha S+\beta v .
$$

Run `python3 -B scripts/probes/probe_mca_tangent_rank.py`
with assertions enabled. The verifier checks all four corners of
this bill and independently recovers the minimum union by balancing
the multiplicities on a proposed set of sites.

| Rate | Cases | Endpoint tests | Worst $j$ | $U$ | $J_j$ | $\alpha$ | $\beta$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Half | 270 | 228,928 | 4 | 982,795,499 | 1,255,624,016 | 12,462 | 124,633 |
| Quarter | 220 | 334,928 | 5 | 898,868,034 | 1,773,236,984 | 11,339 | 68,599 |

Both worst cases use the transverse alternative. The rank estimate
is useful at smaller $j$, particularly three heads at quarter rate.
Monotonicity extends safety to every smaller error count.
