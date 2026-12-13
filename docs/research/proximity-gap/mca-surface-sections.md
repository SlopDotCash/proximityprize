# Counting polynomial sections without paying for the physical degree

For each label $t_i$ there is an entire polynomial $f_i(X)$. What
if a single equation $P(X,t_i,f_i(X))=0$ holds for every label?
The degree of $P$ in the physical coordinate $X$ could be enormous.
Counting exceptional fibers by that degree leaves very little room
for a useful auxiliary equation.

There is an alternative involving two discriminants. The first
measures how the branch points move with the challenge. The second
measures when those points collide. A polynomial solution picks out
a degree-one component in a challenge fiber. At a simple branch point
this component has no intersection with the ramification divisor.
At a collision it can have some, but it must save at least one unit.
An intersection inequality on the surface supplies the complementary
lower bound. The same physical degree appears on both sides and
cancels.

This is a written proof using standard results about algebraic
surfaces. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaSurfaceSections.lean)
checks the numerical application, the integral rounding at collisions
and the elimination of the physical ramification degree **given** the
intersection estimates. It does not formalize the geometry.

## The counting theorem

Let $C=\overline{\mathbb F}_p$ for the BLS scalar prime $p$,
$n=2^{30}$, $d=2^{29}-1$ and $A\ge132\cdot2^{22}+2451$.
On any injective grid of size $n$, suppose $M$ distinct challenges
have genuine witnesses of at least $A$ hits for one received pair,
with polynomial messages $f_i$ of degree at most $d$.
Suppose $0\ne P\in C(X)[T,Y]$ of bidegree at most $(a,b)$ vanishes
at every $(t_i,f_i(X))$. For $b\ge1$ assume
$$
             p>2b\max(1,a,db(a+1)(b+1)).
$$
Then for every real $h>0$,
$$
 M\le b(n+192)+
 \big[192+2(b-1)(h+2b+b/h)\big]a .                            \tag{1}
$$
For $b=0$ use $M\le a$. The choice $h=\sqrt b$ gives the coefficient
$192+4(b-1)(b+\sqrt b)$.

For instance take $a=10^{30}$, $b=6168$, $h=79$. The right side
lies strictly below the budget $\lfloor p/2^{128}\rfloor$.
Consequently every over-budget family gives **linearly independent**
columns $(t_i^u f_i(X)^v)_i$ over $C(X)$ throughout this rectangle,
including every lower degree. Dependence would be exactly such a $P$.

## 1. Height and the constant curve

First replace the equation by a relation from maximal minors of the
monomial evaluation matrix. A basis of columns and one further column
give this relation on all rows by Cramer's rule. The coefficients can
therefore be taken polynomial of $X$-degree at most $db(a+1)(b+1)$.
Divide out their common factor and work one irreducible factor at a
time, assigning each label to a factor on which it vanishes. Write
$H,a,b$ for that factor's degrees in $X,T,Y$, reusing the degree
letters locally. Pure challenge factors cost at most their degree.
A factor of positive $Y$-degree has $p>2b\max(1,a,H)$.

Let $L$ be the field of the irreducible equation over $C(X,T)$,
with root $y$. Take the relative algebraic closure of $C(T)$ in $L$,
say $C(B)$ for a smooth projective curve $B$. Write
$$
         \delta=[C(B):C(T)],\qquad r=[L:C(B)(X)],\qquad
         \delta r=b .
$$
These are separable extensions since $b<p$. Let $\Phi$ be the
primitive polynomial of $y$ in $X,Y$ over $C(B)$, of $Y$-degree $r$.

Its coefficient vector defines a map from $B$ to projective space.
The degree of the pullback of the hyperplane bundle is **$a$**.
Indeed on a common normal closure the original primitive polynomial
is a scalar times the product of the $\delta$ conjugates of $\Phi$.
For each place the minimum coefficient valuation is additive under
products by Gauss's lemma. Summing its negative over places computes
the degree, independent of scalars by the product formula. If the
normal closure has degree $l$ over $C(T)$, the original vector has
degree $la$ there by primitivity, and each conjugate contributes
$l/\delta$ times the degree on $B$. This proves the assertion.
Likewise $\deg_X\Phi=H/\delta$.

At a place over a selected label normalize every factor to minimum
valuation zero. Reduction is then a product of nonzero polynomials,
up to a unit. Substitution of $Y=f_i(X)$ shows that some specialized
factor vanishes identically. Thus we can choose $c_i\in B$ above
$t_i$ with $\Phi(c_i,X,f_i(X))=0$. These $c_i$ are distinct even
when the map $B\to\mathbf P^1_T$ ramifies.

## 2. Degree one over the physical line

When $r=1$, write the equation as $Q(X)Y-N(X)=0$ over $C(B)$.
At a grid site $x$ the section
$$
           N(x)-(u(x)+T v(x))Q(x)
$$
either vanishes identically or has at most $a+b$ zeros, since $T$
has degree $b$ on $B$. On an identity site, $Q(x)$ is not identically
zero by coprimality and vanishes at at most $a$ points. Here coefficient
vectors are interpreted as sections, so simultaneous zero values of
$Q(x),N(x)$ are already covered.

Let $s$ count identity sites. If $s\le d$ the number of labels is
at most $(n-s)(a+b)/(A-s)<32(a+b)$. Otherwise call a label regular
if it has fewer than $(s-d)/3$ zeros of $Q(x)$ among these sites.
Any three regular messages share more than $d$ ordinary identity
sites and hence lie on the same affine polynomial line in the label.
Two determine that line. Each genuine label on the line requires a
private discrepancy site, so there are at most $n$ regular labels.

Each remaining label spends at least
$(A-s)_++(s-d)/3\ge(A-d)/3$ incidences on nonidentity hits or
exceptional zeros at identity sites. There are at most $n(a+b)$ such
incidences. Since $3n/(A-d)<192$, this case costs at most
$n+192(a+b)$.


## 3. A surface when $r\ge2$

Normalize $Y_0=\mathbf P^1_X\times B$ in $L$, then take a minimal
resolution $\pi:S\to Y_0$ of this finite cover, contracting any
exceptional smooth rational curves of square $-1$ above singularities.
These operations exist for projective surfaces in our characteristic
by [resolution](https://stacks.math.columbia.edu/tag/0BGJ) and
[contraction](https://stacks.math.columbia.edu/tag/0C2M).
The fibers over $B$ are connected by
[Stein factorization](https://stacks.math.columbia.edu/tag/03GX),
since $C(B)$ is relatively algebraically closed in $L$.

Use the classes $F,E$ pulled back from a fiber over $B$ and a fiber
over $\mathbf P^1_X$, respectively. Thus
$F^2=E^2=0$ and $F\cdot E=r$. Put
$$
 R=K_S-\pi^*K_{Y_0},\qquad U=R\cdot F,\qquad V=R\cdot E ,
$$
where the divisor $R$ is the effective divisor of the Jacobian.
Separability makes the Jacobian generically nonzero.

Homogenize $\Phi$ in $X$ and $Y$ separately. Its binary discriminant
in $Y$ is a nonzero section on $Y_0$ of degrees
$$
 D_X=2(H/\delta)(r-1),\qquad D=2a(r-1).
$$
It dominates $\pi_*R$ as a divisor. To see this, work at a
codimension-one point of the base. The coefficients in $Y$ are
primitive there. For horizontal points this follows by primitivity
over $C(B)[X]$ including the choice of degree at infinity. For
vertical points use the base point free coefficient vector on $B$.
Choose a unit change of binary variables making the leading
coefficient a unit, possible since the residue field is infinite.
After division the monic algebra is an order in its normalization.
Its trace determinant equals the normalized trace determinant times
the square of the index determinant. In degree $r<p$ all residues
are separable and all ramification tame. The normalized discriminant
valuation is the sum of $e-1$ weighted by residue degrees over the
branches of ramification index $e$. These are exactly the
nonexceptional Jacobian contributions, and exceptional curves push
forward to points.

Consequently
$$
                 0<U\le D_X<p,\qquad 0\le V\le D .
$$
For positivity, the cover of the generic physical line stays
geometrically integral since its function field is separably
generated with constant field $C(B)$. An unramified cover of degree
$r>1$ of that projective line is impossible by
[Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B).
Equivalently, if $U=0$ the normalization on that line would be
finite étale, also after algebraic closure.

### Why the Jacobian has nonnegative square

In fact $R$ is nef. It suffices by effectivity to test its components
of negative square. On an exceptional component $Z$,
$$
 R\cdot Z=K_S\cdot Z=2p_a(Z)-2-Z^2\ge0
$$
by minimality. For a nonexceptional component put
$\alpha=E\cdot Z,\ \beta=F\cdot Z$.
If $\beta>0$ then $\beta\le U<p$. Apply Riemann–Hurwitz to the
separable map from the normalization of $Z$ to $B$. Adjunction gives
$$
 R\cdot Z=2p_a(Z)-2-Z^2+2\alpha-(2g(B)-2)\beta
          \ \ge\ 2\alpha-Z^2 .
$$
For $\beta=0$ one has $\alpha\ge1$ and the lower bound is
$2\alpha-2-Z^2$. This proves nefness and $R^2\ge0$.

### The rational components

Discard the $e_0$ selected fibers contained in the binary
discriminant divisor. For each of the $N$ remaining choices the
root determines a component $\Gamma_i$ in the fiber over $c_i$.
Indeed over its generic point the binary algebra is étale, and
the root determines a factor of residue degree one. It occurs
with multiplicity one. The map $\Gamma_i\to\mathbf P^1_X$ is
finite of degree one, hence an isomorphism. There must be other
components since $E\cdot F=r>1$. By connectedness, the intersection
of $\Gamma_i$ with the remainder of its fiber is positive.
Adjunction and $\Gamma_i\cdot F=0$ now give
$$
           m_i=-\Gamma_i^2=R\cdot\Gamma_i>0 .
$$
Set $G=\sum_i\Gamma_i$, $L_0=\sum_i m_i$. These curves are disjoint,
so $R\cdot G=-G^2=L_0$, $G\cdot E=N$, $G\cdot F=0$.
For $T_0=(hR-G)^2$ we get
$$
 -(2h+1)L_0\le T_0\le {2hU\over r}(hV-N).                   \tag{2}
$$
The lower bound uses nefness. For the upper bound project $hR-G$
onto the span of $E,F$ and apply the
[Hodge index theorem](https://terpconnect.umd.edu/~pbrosnan/notes/Surfaces/shit.html)
on the orthogonal complement. The sum $E+F$ has positive square.

## 4. A second discriminant bounds collisions

Let $H_{\rm all}$ be the reduced branch divisor, the support of
$\pi_*R$. We need a divisor inequality even over singular points,
$$
                    R\le(1-1/r)\pi^*H_{\rm all}.
$$
Off exceptional curves this follows from $e-1\le(1-1/r)e$.
Write $Q$ for right side minus left side. Then $Q\cdot Z\le0$
for every exceptional curve by nefness. A nonzero negative part
$Q_-$ would be exceptional, so $Q_-^2<0$ by Hodge index since
$Q_-\cdot(E+F)=0$ and $Q_-$ pairs positively with an ample class.
This would give $Q\cdot Q_-=Q_+\cdot Q_--Q_-^2>0$, a contradiction.

Write $H_0$ for the reduced horizontal part, of degrees $u,v$
over $B$ and the physical line respectively. We have
$$
                    1\le u\le U,\qquad v+e_0\le D.
$$
Indeed the horizontal components and the discarded vertical fibers
are distinct components of the first discriminant. The separate
inequality $V\le D$ can already count vertical ramification.

At an intersection of $H_0$ with a retained fiber of multiplicity
$j$, the local contribution to $R\cdot\Gamma_i$ is at most
$(1-1/r)j$, since $\Gamma_i$ maps isomorphically to the fiber.
It is integral, hence at most $j-1$. There are no contributions
elsewhere. There is no transversality requirement here.

The reduced divisor $H_0$ is finite flat of degree $u$ over $B$.
It has no vertical components and is given by a binary form in $X$
whose coefficient line bundle has degree $v$, by the projective
bundle formula. Its discriminant has degree $2(u-1)v$. It is nonzero
because the horizontal maps have degrees at most $u<p$. At a given
fiber the valuation of this [trace determinant](https://stacks.math.columbia.edu/tag/0BVH)
dominates the corank of its reduction, by elementary divisors.
Each local factor $C[z]/z^j$ has trace pairing of rank one since
$j<p$. Thus even at a collision among several branches the valuation
is at least the sum of $j-1$. Distinct labels use distinct fibers,
giving
$$
                         L_0\le2(u-1)v\le2Uv.                   \tag{3}
$$
Substitute (3) in (2) and cancel the positive $2U$. This gives
$hN\le h^2 V+r(2h+1)v$. Since $r(2h+1)\ge h$, it follows that
$$
       N+e_0\le(h+2r+r/h)D=2a(r-1)(h+2r+r/h).
$$
Summing over factors proves (1) since their separate degrees sum
to at most the original degrees and the coefficient increases with
$r\le b$. The cancellation explains why an enormous physical degree
need only be compared with the characteristic.

## 5. An increment forced in every primitive presentation

The independent [surface rows argument](https://github.com/SlopDotCash/proximityprize/blob/f55617ede700e4383fed69352f12dfa7b998752c/docs/research/proximity-gap/mca-surface-rows.md)
on the main branch gives a stronger count. Its Section 6, formula (5),
implies for a relation of bidegree $(a,b)$, $b\ge2$,
$$
 M\le b(n-A+1)+(a+b)\max(64,10(b-1)),\qquad p>4b(b-1)d.       \tag{4}
$$
Use total degree $a+b$ and $n/(A-d)<64$. For $b=1$ one can enlarge
the cap to two. For example the same $a=10^{30}$ as above permits
$b=15\,409\,519$ by (4). The proof of (1) does not use this estimate.

Both bounds can detect failure of **growth** in the actual columns,
even when every large rectangle of formal monomials has redundancies.
Use the [primitive presentation](mca-compensation.md) and
[rank filtration](mca-label-filtration.md). Write $K=C(X)$, and let
$T$ act diagonally by $t_i$. The original message vector has the form
$f=U+VT+\sum_j P_j q_j$ with coefficients in $K$ and $h$ primitive
message columns $q_j$. Here $T$ as a column means $T$ acting on the
all-ones column. All products of columns are coordinatewise.

Write $W_b(D)$ for the $K$-span of $T^l q^\alpha$ for
$|\alpha|\le b,\ l+|\alpha|\le D$ and $H_b(D)$ for its dimension.
Fix $1\le b\le D$, put
$$
 W=W_{b-1}(D),\quad W_0=W_{b-1}(D-1),\quad
 a=\dim W_0,\quad c=\dim W-a .
$$
If the count (1) or (4) excludes a relation of bidegree $(a,c)$
on the selected messages, then
$$
                  H_b(D)-H_{b-1}(D)\ge D-b+1 .               \tag{5}
$$

Indeed suppose the increment is $w\le D-b$. Introduce a fresh
variable $z$ and take the quotient of $W$ by $(z-T)W_0$ over $K(z)$.
The map on $W_0$ is injective since $z-T$ is invertible on the
ambient space. The quotient has dimension $c$ and is spanned by
the classes of pure monomials $u=q^\alpha$ of degree at most $b-1$,
since every allowed challenge shift reduces to multiplication by $z$.

For each such $u$, the $w+1$ columns $fT^l u$ for $0\le l\le w$
belong to $W_b(D)$, hence are dependent modulo $W$. Some nonzero
$g_u$ of degree at most $w$ has
$v_u=g_u(T)u\in W_0$ and $fv_u\in W$. For a choice of $c$ pure
monomials forming a quotient basis the $v_u$ still give a basis
since their classes were just multiplied by the nonzero $g_u(z)$.

In coordinates on $W$, form the determinant with rows
$(z-T)e_j$ for a basis $e_j$ of $W_0$, then $(Y-f)v_u$ for this
choice of $c$ monomials. The coefficient of $Y^c$ is nonzero by the
basis assertion. Every row at $(t_i,f_i)$ is annihilated by evaluation
at coordinate $i$, a nonzero functional because $1\in W$. Thus the
determinant gives precisely the forbidden relation. This includes
$c=0$, when the relation is in $z$ alone.

For $D=775681$ the following sufficient ranges at $M>B$ use the
monomial bounds $c\le C_b=\binom{h+b-1}{b-1}$ and
$a\le D C_b-h\binom{h+b-1}{b-2}$, with the subtracted term zero
for $b=1$. The counts increase with these caps.

| $h$ | Layers guaranteed by (1) | Layers guaranteed using (4) |
|---:|---:|---:|
| 61 | 1–9 | 1–16 |
| 44 | 1–11 | 1–19 |
| 30 | 1–14 | 1–26 |
| 22 | 1–17 | 1–36 |
| 21 | 1–18 | 1–38 |
| 10 | 1–47 | 1–161 |
| 5 | 1–336 | 1–3512 |
| 2 | 1–284086 | 1–775681 |
| 1 | 1–775681 | 1–775681 |

The [integer check](../../../scripts/probes/probe_mca_surface_sections.py)
uses no floating-point estimates. Neither column is a terminal
contradiction. For $h=1$ full rank makes the increment exactly
$D-b+1$. A proof still has to exploit restrictions on the actual
values or their contacts beyond the growth of this filtration.
