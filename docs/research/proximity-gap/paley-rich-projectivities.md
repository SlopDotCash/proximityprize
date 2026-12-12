# Projective maps with many incidences and the Hasse gap

For $P\subseteq\mathbb F_p^2$ of size $N\le p$, let $L_k$ count the
elements $g\in\mathrm{PGL}_2(\mathbb F_p)$ whose graphs contain at
least $k$ points of $P$. Poles give no incidence. We obtain, for
$140<k\le\sqrt N$,
$$
                 L_k\le 4375 N^3/k^5.                 \tag{1}
$$
In particular, for $A\subseteq\mathbb F_p$ of size $m\le\sqrt p$,
let $R(\lambda)$ count ordered distinct quadruples in $A$ with
cross-ratio $\lambda$, in the convention of
[the four-site normalization](paley-trace-endpoints.md#normalization-with-its-sign).
Then
$$
                    \sum_\lambda R(\lambda)^2\le265m^6.            \tag{2}
$$
For the signed discrepancy $\Delta$ in [the endpoint estimate](paley-trace-endpoints.md)
this yields, for an absolute $c>0$,
$$
       n\Delta^4\le \sqrt p\left(2-c(m^2/p)^{2/3}\right)
       \quad\text{if}\quad m/p^{7/20}\longrightarrow\infty,\quad m\le\sqrt p .
                                                                    \tag{3}
$$
There is no structural assumption on the two sets or the two real vertex
weights of modulus at most one. For each fixed $0<b\le1$ and
$m\sim b\sqrt p$ with $m\le\sqrt p$, this gives a fixed gap below
full bias at $n=\lfloor2\sqrt p\rfloor$. In particular it works for
$b<1/4$ where the rectangle has fewer than $p/2$ entries.

**Proof status.** The incidence argument below is a written proof.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRichProjectivities.lean)
checks the two evaluation directions, the univariate root step, a
second-derivative cancellation, reconstruction from the two-jet,
the final height contradiction and summation of the tail given (1)
and the triple count. The algebraic geometry and external trace estimates
are outside this formalization. The [finite probe](../../../scripts/probes/probe_paley_rich_projectivities.py)
checks 931,800 projectivities over 11 prime fields and 5,358 choices of
the numerical parameters.

## Why use the whole space of projectivities?

Pinning one site on each side leaves an affine incidence problem.
The estimate at each occupancy scale then costs the same in the fourth
moment, leading to a logarithm. Instead we interpolate once in the
three-dimensional space of projectivities. Following the use of
an auxiliary parameter in [Lewko's incidence argument](https://arxiv.org/pdf/2609.27023#page=5),
we let the evaluation point vary. At a map with many incidences the
polynomial acquires high multiplicity in two independent directions.
The main issue is a curve of such points. In positive characteristic
a function with zero differential may still vary. We use Frobenius
and recover the map from its value and two derivatives to treat this
possibility.

## Interpolation and horizontal contact

Write a matrix as $X=[a:b:c:d]$ acting by $g(t)=(at+b)/(ct+d)$.
Every point $(t,u)\in P$ specifies a plane
$H_{t,u}=\{at+b=u(ct+d)\}$. Set
$$
 e=\lfloor3k/5\rfloor,\quad D_0=\lfloor5N/k\rfloor,\quad
 r=\lceil2k/5\rceil,\quad J=\lceil4k/25\rceil,\quad H=\lceil2k/25\rceil.
$$
There is a nonzero polynomial $S(X,T)$ over $\mathbb F_p$, homogeneous
of degree $D_0$ in the four matrix entries and of degree at most $e$ in
$T$, such that
$$
                   S(X,t)|_{H_{t,u}}=0\quad ((t,u)\in P).          \tag{4}
$$
These are polynomial identities. There are at most
$N\binom{D_0+2}2$ conditions on $(e+1)\binom{D_0+3}3$ unknowns,
and $(e+1)(D_0+3)>3N$. Replace $S$ by the product of its distinct
irreducible factors in the polynomial ring over $\mathbb F_p$.
The factors are homogeneous in the matrix variables, with degree zero
allowed. Each restriction is to an integral domain, so (4) persists.
Both degree bounds still hold.

Put $E=\mathbb F_p(T)$ and $K=\overline E$. For any incident rational
matrix $X_g$, perturb its entries to
$$
                  (a+U,b-TU,c+V,d-TV).
$$
At $T=t$ this fixes both $at+b$ and $ct+d$. The coefficient of $U^i V^j$
in the perturbed $S$ has degree at most $e+i+j$ in $T$.
At a $k$-rich map it vanishes at $k$ distinct input coordinates by (4).
Thus all coefficients of order $i+j<r$ vanish identically.

Over $E$ take the affine chart $cT+d=1$ and coordinates
$$
                  x=a,\qquad y=c,\qquad z=aT+b.
$$
Every rational invertible matrix has a unique representative here.
By homogeneity the same vanishing holds in these coordinates, since
rescaling the matrix only rescales $U,V$ and the whole polynomial.
The perturbations are now precisely the $x,y$ directions with $z$ fixed.
At the point $q_g$ of a rational map one has $z_g=g(T)$.

The resulting polynomial is squarefree over $E$, since localization,
the invertible linear change and dehomogenization preserve
squarefreeness up to units. Remove factors in $z$ alone,
equivalently the content over $E[z]$ in $x,y$. This discards at most
$D_0$ maps because distinct rational maps have distinct values at $T$.
Write $F\in E[x,y,z]$ for what remains and $D=\deg F\le D_0$.
At every remaining rich point
$$
          \operatorname{ord}_{(x_g,y_g)}F(x,y,z_g)\ge r .          \tag{5}
$$
A nonzero constant leaves no such points. Otherwise $F$ is coprime
over $K$ to a generic horizontal derivative $F_1=\alpha F_x+\beta F_y$.
Indeed over $E$ each factor depends on $x$ or $y$ and has degree
below $p$, so only finitely many proper linear conditions must be
avoided. Choose $\alpha,\beta\in E$, an infinite field. Coprimality
persists over $K$ since extension of the ground field preserves the
dimension of the common zero set. A nonzero constant
derivative also leaves no rich points.

## Separating the curve components

Work with the affine complete intersection $F=F_1=0$ over $K$.
Its curve components $\Gamma$ have degrees $s_\Gamma$ and generic
intersection lengths $m_\Gamma$, with
$\sum_\Gamma m_\Gamma s_\Gamma\le D^2$ by Bézout. We use ordinary
projective degrees of the closures. In the next steps we use only
proper intersections with hypersurfaces and the
[local length formula for complete intersections](https://stacks.math.columbia.edu/tag/0B01).
Only components meeting the invertible locus need be counted.

Call a component persistent if all horizontal derivatives of $F$ of
orders less than $J$, including $F$, vanish along it. Ordinary derivatives
suffice since $D<p$. A generic linear combination $F_2$ of these
derivatives contains none of the other components. For a class of components
$\mathcal C$ write $B(\mathcal C)=\sum_{\Gamma\in\mathcal C}m_\Gamma s_\Gamma$.
Away from persistent components the sum of the local lengths of $F,F_1,F_2$
is at most $D B(\mathcal C_0)$ for $\mathcal C_0$ the nonpersistent
components. Indeed intersect each such component with $F_2$, weighted by
$m_\Gamma$. Locally away from persistent components this computes the
length by additivity of intersection with a Cartier divisor on the
complete intersection curve. Equivalently use the associativity formula
for multiplicity with parameter $F_2$ in the one-dimensional
Cohen–Macaulay local ring.

At a rich point in this part, quotient further by $z-z_g$.
By (5) all three equations on that plane belong to the
$(r-J+1)$-st power of the point ideal. Thus even the quotient has
length at least $\binom{r-J+2}2\ge(6k/25)^2/2$. Hence this part
contributes at most
$
      \frac{2D}{(6k/25)^2}B(\mathcal C_0)
               \le\frac{174N}{k^3}B(\mathcal C_0)
$
maps.

For any collection of components of total degree $s$ meeting the
invertible locus, the number of rich maps on them is at most
$$
                              Ns/(k-2).                             \tag{6}
$$
Each component lies in at most two incidence planes, since two distinct
generic invertible maps agree at at most two inputs. Each other plane
cuts the component in at most its degree many points. Count incidences
on each component separately.

Here is a useful lower bound for **every** persistent component.
At a general smooth point of the component away from all others,
take a transverse plane. The local length cut by $F,F_1$ on that
plane is $m_\Gamma$. Indeed the plane meets the reduced component
simply and the same local intersection formula applies. Cut further
to a horizontal line in this plane through the point. Both restricted
equations vanish there to order at least $J-1$ by persistence. Thus
$m_\Gamma\ge J-1$. This extra factor will be important for five labels.

We first apply (6) to two disjoint classes of persistent components.

* Let $\mathcal C_1$ consist of those where $F$ has ambient order at
  least $H$ at a general point. Then $m_\Gamma\ge H(H-1)$. On the
  transverse plane the two equations have orders at least $H,H-1$.
  Modulo the $(2H-1)$-st power of the maximal ideal the ring has
  length $\binom{2H}2$. The two generators remove at most
  $\binom H2+\binom{H+1}2$ dimensions, leaving at least $H(H-1)$.
  Thus the cost in (6) is at most
  $NB(\mathcal C_1)/((k-2)H(H-1))\le174NB(\mathcal C_1)/k^3$,
  using $174(1-2/141)(2/25)(2/25-1/141)>1$.
* For the other components contract $\Gamma$ to $E$ and denote the function field of the
  contracted curve by $L\subseteq K(\Gamma)$. If $T\in L^p$ then
  $m_\Gamma\ge p$. On a nonempty open of the contracted reduced
  curve its coordinate algebra contains $E(T^{1/p})$ and is flat over
  that field. Extending scalars to $K$ therefore makes it flat over
  $K[\varepsilon]/(\varepsilon^p)$. At the geometric generic point
  the filtration by powers of $\varepsilon$ has $p$ nonzero successive
  quotients by flatness. This ring is a quotient of the local
  intersection ring since both original equations are defined over
  $E$. Calling this class $\mathcal C_2$, its cost in (6) is at
  most $NB(\mathcal C_2)/((k-2)p)\le 2B(\mathcal C_2)/k$.

## Curves with small ambient multiplicity

Let $\Gamma$ be one remaining persistent component of degree $s$.
For $h\ge0$ let $\ell_h$ be the least horizontal derivative order
at which a derivative of $\partial_z^h F$ is nonzero at the generic
point. Allow $\infty$. Then $\ell_0\ge J$ and some $h+\ell_h<H$.
Consequently for some $h\ge1$ with $\ell_h$ finite,
$\ell_{h-1}\ge\ell_h+3$. Otherwise $\ell_0\le\ell_h+2h\le2(H-1)<J$
at the index witnessing small multiplicity. Taking the indicated
horizontal derivative of order $\ell_h$ on $\partial_z^{h-1}F$
gives a polynomial $G$ with
$$
 G=G_x=G_y=G_{xx}=G_{xy}=G_{yy}=0,\qquad G_z\ne0                    \tag{7}
$$
at the generic point. Differentials relative to $K$ now give $dz=0$
on the curve. Thus $z$ is a $p$-th power in $K(\Gamma)$ by
[the differential criterion](https://stacks.math.columbia.edu/tag/031W).

Let $\theta=T^{1/p}\in K$. Write $g$ for the generic matrix viewed
as a fractional linear function of its input. We only need components
containing an invertible rational matrix, so the denominator at $\theta$
is not identically zero. At every rational matrix on the curve we have
$$
                              z=g(\theta)^p .                         \tag{8}
$$
This is independent of the scalar used to normalize the matrix. Both
sides are $p$-th powers as functions on the curve. On its smooth
projective normalization each evaluation of $g$ at a constant input is
a ratio of linear forms, of pole degree at most $s$. Therefore, if (8)
is not an identity, the difference has pole degree at most $(p+1)s$
and every zero has order at least $p$. It accounts for at most $2s$
rational matrices. At such matrices both denominators are nonzero,
so every branch above the point gives a zero.

### Ruling out an identity

Because $T\notin L^p$, a derivation $\partial$ of $L$ with
$\partial T=1$ exists by [extension to a $p$-basis](https://stacks.math.columbia.edu/tag/07P0).
All the equalities in (7) descend to $L$. In this paragraph subscripts
$T$ differentiate coefficients only. Put $z_1=\partial z$ and
$z_2=\partial^2 z$. Differentiating (7) gives
$$
 z_1=-G_T/G_z,\qquad
 z_2=-(G_{TT}+2G_{Tz}z_1+G_{zz}z_1^2)/G_z .
$$
Indeed $G_{Tx}+G_{zx}z_1=G_{Ty}+G_{zy}z_1=0$ by differentiating
$G_x=G_y=0$. These cancel the terms involving the horizontal velocities.

Measure pole degree on the geometric normalization by $h(\cdot)$.
The formulas imply $h(z_1)\le Ds$ and $h(z_2)\le3Ds$ by substituting
for $z_1$ and clearing denominators. The resulting numerators and
denominators have spatial degrees at most $D$ and $3D$ respectively.

If (8) were an identity, then in $L$ we would have
$$
                       z=(a^pT+b^p)/(c^pT+d^p).
$$
Here $\partial$ annihilates the $p$-th powers. Hence for
$w=g(\theta)$, $u=g'(\theta)$, $v=g''(\theta)$, where primes
differentiate the input, we have
$(z,z_1,z_2)=(w^p,u^p,v^p)$ in $K(\Gamma)$.
This argument differentiates only in $L$, before embedding in the
geometric field. It does not require a derivation on $K$ extending
$d/dT$.

Now $u\ne0$ by invertibility and $p>140$. The matrix for the shifted
input $g(\theta+X)$ is represented by
$$
                    [\,2u^2-wv:2wu:-v:2u\,].
$$
Its projective height is $s$, since this is a constant invertible
linear change from the degree-$s$ projective curve in matrix space.
In detail, the pullback of the hyperplane bundle to the normalization
has degree $s$. Clearing the poles in this displayed tuple gives an
upper bound of $h(w)+2h(u)+h(v)$ for that degree, since removing any
common base divisor only decreases the degree. We obtain
$$
                 ps\le s+2Ds+3Ds,
$$
contrary to $1+5D\le1+25N/k<p$. This excludes the identity.
Call these last components $\mathcal C_3$. Their combined cost is at
most $2B(\mathcal C_3)/(J-1)\le14B(\mathcal C_3)/k$ by the transverse
line bound.

## Counting the maps and the collisions

The classes are disjoint and their total weighted degree is at most
$D^2$. Since $k^2\le N$, all four cost coefficients are at most
$174N/k^3$. Adding back the discarded factors,
$$
 L_k\le D_0+\frac{174N}{k^3}D^2
      \le\frac{5N}k+\frac{4350N^3}{k^5}
      \le\frac{4375N^3}{k^5},
$$
as claimed. For $\sqrt N<k\le N$ the same computation with the maximum
of $174N/k^3$ and $14/k$ gives $O(N/k)$ when $k>140$.

Take $P=A\times A$ and let $k_g$ be its number of incidences with $g$.
Write $(a)_j=a(a-1)\cdots(a-j+1)$. Sharp three-transitivity gives
$\sum_g(k_g)_3=(m)_3^2$. Two ordered distinct quadruples are matched
by exactly one projectivity when their cross-ratios agree and by none
otherwise. Indeed the map matching three labels is unique and after
mapping those three to $0,1,\infty$ the fourth coordinate is the
cross-ratio. Hence $\sum_g(k_g)_4=\sum R^2$.

Truncate all occupancies at $140$. The truncated fourth factorial
moment is at most $140m^6$ by the triple count. Every additional
level $k$ costs at most $4k^3 L_k$. Therefore
$$
 \sum R^2
 \le 140m^6+17500m^6\sum_{k>140}k^{-2}\le265m^6,
$$
using $1/k^2\le1/(k-1)-1/k$. This proves (2).

There is a second consequence. Normalize three of five ordered distinct
labels to $0,1,\infty$. Let $R_5(u,v)$ count the resulting pairs of
coordinates of the other two. Then
$$
 \sum_{u,v}R_5(u,v)^2=\sum_g(k_g)_5
 \le 140^2m^6+21875m^6\sum_{141\le k\le m}1/k .
$$
Indeed the fifth factorial increment at level $k$ is at most $5k^4$.
Thus, uniformly for $m\ge5$, the fraction of tuples captured by any
set of $h$ parameter pairs is $O(\sqrt{h\log m}/m^2)$ by Cauchy–Schwarz.
In particular a fixed positive fraction needs $\gg m^4/\log m$ pairs.

## Application to Paley rectangles

Use the [extreme parameter count](paley-trace-endpoints.md#counting-extreme-parameters)
$|H_\tau|\ll p\tau^{3/2}+\sqrt p$. By (2), the fraction of distinct
quadruples with parameter in $H_\tau$ is at most
$$
            \frac{\sqrt{265}\,m^3\sqrt{|H_\tau|}}{(m)_4}
               \ll\frac{\sqrt p\,\tau^{3/4}+p^{1/4}}m .
$$
Take $\tau=c_0(m^2/p)^{2/3}$ for sufficiently small absolute $c_0>0$.
For $m/p^{1/4}\to\infty$ this fraction is at most half for all large
$p$. Thus the mean absolute projective trace is at most
$(2-\tau/2)\sqrt p$. As in the [repeated-label calculation](paley-trace-endpoints.md#repeated-labels-and-the-size-threshold),
the cost of returning to the signed fourth moment is $O(1+p/m^2)$,
which is $o(\tau\sqrt p)$ for $m/p^{7/20}\to\infty$. This proves (3).

### An explicit constant

For $m\sim b\sqrt p$ with $0<b\le1$ and $m\le\sqrt p$, the relative
density of $R/(m)_4$ against the uniform measure on parameters has
$L^2$ norm at most $\sqrt{265}/b+o(1)$ by (2). For uniform parameters,
$L(\lambda)/\sqrt p$ tends in distribution to the semicircle law of
density $\sqrt{4-x^2}/(2\pi)$ on $[-2,2]$ by
[Kaplan and Petrow, Proposition 1](https://arxiv.org/pdf/1510.03980#page=8)
with the trivial group. For any fixed $0<\rho<2$ the limiting mean of
$(|x|-2+\rho)_+^2$ is at most
$$
   \frac2\pi\int_0^\rho(\rho-t)^2\sqrt t\,dt
                  =\frac{32}{105\pi}\rho^{7/2}.
$$
By Cauchy–Schwarz the upper limit of the normalized mean absolute
projective trace is at most
$2-\rho+\sqrt{8480/(105\pi)}\,\rho^{7/4}/b$.
Minimize in $\rho$ and use the same repeated-label estimate to obtain
$$
 \limsup\frac{n\Delta^4}{\sqrt p}
    \le 2-\frac37\left(\frac{4b}7\sqrt{\frac{105\pi}{8480}}\right)^{4/3}.
$$
For $b=1/5$ and $n\sim2\sqrt p$ this gives
$\limsup\Delta<0.99966$ using $\pi>3.14159$.

This argument saves a fixed amount from the coefficient at the
square-root scale. Its absolute values still discard the correlation
of the projective twist with the elliptic trace. The estimate permits
$\Delta=1$ whenever $n=o(\sqrt p)$.
