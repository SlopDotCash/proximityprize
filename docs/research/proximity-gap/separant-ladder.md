# Counting with successive derivatives of the separant

At rate $1/16$ the [primary cylinder](primary-cylinder.md) allows
multiplicity 20. At multiplicity 19 the same count fails on the
cubic of degree pair $(47,24)$. This note lowers its four-section
multiplier from $52522843/8$ to $31686123/8$. The resulting
**written first-failure lower bound is 869,187,308** at $n=2^{30}$
on all injective grids over prime fields of order $p\ge P_{\rm BLS}$
and all positive interleaving widths. The exact first failure
remains unknown.

## Why adjoin several fractions?

On a quadratic hypersurface, adjoining the derivative of the separant
makes the Taylor recursion much smaller. For cubics, differentiating
that fraction introduces a new term involving the third derivative.
Treating this term as a free second fraction is expensive. However,
the fractions use the **same denominator**. A power of the second
fraction can be reduced by two different coefficients. In higher
degrees the fraction of index $j$ admits $j$ such reductions. A cost
of $j$ levels for that fraction then gives a factorial in the
denominator of the final estimate.

Here is a proof with all degree bounds. As in
[the quadratic graph](separant-caps.md), write $z=Y_4$ and
$$
 \mathcal P=\partial_X+\sum_{i=0}^3(i+1)Y_{i+1}\partial_{Y_i},
 \quad R=\mathcal P H,\quad C_i=\partial_z^iH,\quad S=C_1,
 \quad \mathcal A=S\mathcal P-R\partial_z .
$$
Take a last-degree-$q$ equation $H$ of derivative weight at most $w$
and total jet degree at most $d$, with $d\ge w\ge4q$.
One can always increase $d$ to meet this condition. The degrees
of the original equation and the Taylor indices in use are below
the characteristic. Set
$$
 E=d-1,\quad G=w-3,\quad P_i=(d-i,w-4i).
$$
On $H=0$, $S\ne0$, introduce the fractions
$$
 t_j=C_{j+1}R^j/S\quad(1\le j<q),\qquad t_q=0 .
$$
Assign $t_j$ the pair $j(E,G)$ in addition to the ordinary caps
on the original slots. Differentiating on this open set gives
$$
\begin{aligned}
 \mathcal A S&=S(\mathcal P S-t_1),\\
 \mathcal A t_j&=(\mathcal P C_{j+1})R^j
   +j C_{j+1}R^{j-1}\mathcal P R-t_{j+1}
   -j t_j R_z-t_j(\mathcal P S-t_1).
\end{aligned}
$$
Here $\mathcal P$ increases the pair by at most $(0,1)$,
$R$ has caps $(d,w+1)$ and each $C_i$ has caps $P_i$.
The first two terms have caps $(j+1)(E,G)$ and both $R_z$ and
$\mathcal P S$ fit $(E,G)$. On coefficient polynomials in the
original slots $\mathcal A$ increases caps by at most $(E,G)$.
The product rule proves this increment on the entire presentation.

The Taylor coefficients use $N_h=S^hc_{4+h}$, starting at $N_0=z$.
Since the trajectory derivation is $\mathcal A/S$,
$$
             (5+h)N_{h+1}=\mathcal A N_h-h(\mathcal P S-t_1)N_h .
$$
Thus $N_h$ has caps $(1+hE,4+hG)$. The four numerators for
$c_k,\ldots,c_{k+3}$ fit level $k+4$. At the regular targets with
zero polynomial variation space their differentials on the
hypersurface are independent by [Taylor row propagation](saturated-contact.md).
The isolated-point count is at most $(k+4)^4$ times the normalized
filtered degree of the graph. For instance take all products of
fewer than $l$ of the four numerators, with repetitions, times
fixed separators at the target points. The independent linear
parts make them span all ordinary jets of order below $l$ by
triangularity in local degree. This gives $\binom{l+3}{4}$ dimensions
per target at level $l(k+4)+O(1)$. A graph point determines the
trajectory by the triangular Taylor recurrence.

## A degree bound for the graph

For $1\le m\le5$ define
$$
 \Phi(P_0,\ldots,P_{m-1})=
 \frac{(5-m)!}{5!}\partial_{P_0}\cdots\partial_{P_{m-1}}
 \left(\frac{5EG^4-(25/12)G^5}{24}\right),
$$
where the derivatives act on $(E,G)$ with the directions fixed.
The polynomial in parentheses is $V_4(E,G)$ in the chamber $E>G$.
For $2\le q\le5$ the normalized degree is at most
$$
                  \boxed{\sum_{j=0}^{q-1}\frac{\Phi(P_0,\ldots,P_j)}{j!}} .
                                                                    \tag{1}
$$

### A finite free cover

Work over an algebraic closure of the rational function field.
Make the substitution $Y_i=V_i^{12}$ for all five slots, giving
$V_i$ weight $i$. Scale both caps, including the costs of the $t_j$,
by 12. At level $l+O(1)$ the covered graph space contains $12^5$
independent copies of the original level $l$ space. Indeed the
residues $\prod V_i^{a_i}$, $0\le a_i<12$, are a free basis even
after imposing $H=0$ and inverting $S$. Multiplication by the residues
adds at most $(55,110)$ to the covered caps.

In this covered problem replace $C_0,\ldots,C_q$ by independent
generic polynomials of caps $12P_0,\ldots,12P_q$. Keep $R$ fixed.
The fractions now refer to these polynomials. This deformation is
used only for the graph dimension. To see that it bounds the
specialized dimension above, clear a common power of $C_1$ from
the finite list of level monomials. In an ambient ordinary degree
cutoff $M$ large enough for all columns, project modulo the multiples
of $C_0$ by polynomials through degree $M-12d$. The latter subspace
has constant rank by injectivity of multiplication. The rank after
projection cannot increase on specialization, by adjoining a basis
of that subspace before taking ranks. At the generic point this
computes the rank on the open graph, because $C_0$ has degree
$12d$ and is coprime to $C_1$. At the special point further
multiples and localization can only decrease the rank.

### Leading coefficients of monomials in the fractions

Order the monomials first by exponent of $t_{q-1}$, then of $t_{q-2}$
and so on, lexicographically. For a monomial with largest index $j$
we can reduce its coefficient by bounded multiples of $C_0,\ldots,C_j$.
Indeed $C_0=0$ and
$$
 C_1t_j=C_{j+1}R^j,\qquad
 C_it_j=C_{j+1}R^{j-i+1}t_{i-1}\quad(2\le i\le j).
$$
The right sides have smaller monomials in this order. Both sides
have the same assigned caps, using $P_{j+1}+(j-i+1)(d,w+1)
+(i-1)(E,G)=P_i+j(E,G)$ before multiplication by 12.
For the constant monomial take $j=0$ and reduce only by $C_0$.
This proves an upper bound by summing the dimensions of the
respective coefficient quotients, without requiring unique reduction.

For clarity, homogenize both caps with variables $a,b$ of bidegrees
$(1,0),(0,1)$, with $V_i$ of bidegree $(1,i)$. A cap space is
identified with the corresponding homogeneous piece by filling the
slacks with $a,b$. Set $s=l-\sum i m_i$ for exponent vector $(m_i)$.
The coefficient quotient in bidegree $12s(E,G)$ is by homogeneous
multiples of the $j+1$ generic forms of bidegrees $12P_i$.

Here the cover permits a direct regularity argument. At every point
where one of $a,V_0$ and one of $b,V_1,\ldots,V_4$ are nonzero,
each bidegree has a monomial nonzero there. Use the positive-weight
variable alone for weight $12(w-4i)$, then fill the total degree with
the nonzero zero-weight variable. This works since $1,2,3,4$ divide
12 and $0\le w-4i\le d-i$. Independent generic forms therefore
cut in the expected codimension on this open set, or have empty
intersection. Indeed each imposes an independent linear condition on
its own coefficients at a fixed point, and the incidence variety
dimension bounds the generic fibre. Since the ambient polynomial
ring is regular, their Koszul complex is exact in positive degrees
there. Its positive homology modules are finitely generated and
supported on the complement. A power of
$(a,V_0)(b,V_1,\ldots,V_4)$ annihilates each. Their bidegree
$12s(E,G)$ pieces vanish for large $s$ because every monomial has
at least $12s(E-G)$ factors in the first group and at least $3sG$
in the second, up to fixed generator shifts.

Consequently the coefficient dimension for large $s$ is the
$(j+1)$-fold backward difference of the ambient monomial count
in directions $12P_0,\ldots,12P_j$. In this chamber the count at
$(L,W)$, $L>W$, equals
$$
 \sum_{h=0}^W ((L+1)p(h)-u(h)),
$$
where $p$ counts partitions into parts $1,\ldots,4$ and $u$ counts
the aggregate number of parts of these partitions. Their generating
series are $\prod_{i=1}^4(1-z^i)^{-1}$ and that series times
$\sum_{i=1}^4z^i/(1-z^i)$. Hence on each residue modulo 12 the
count is polynomial with leading term $V_4(L,W)/5!$ by the pole at
one. All shifts preserve the residue. This last point matters when
taking three or more differences. The leading term of the resulting
dimension is
$$
             12^5\Phi(P_0,\ldots,P_j)\frac{s^{4-j}}{(4-j)!}.
$$
For $j=4$ this is the eventual constant.

Sum over $m_1,\ldots,m_j$ with $m_j>0$ and $\sum i m_i\le l$.
The leading coefficient for the sum of $s^{4-j}/(4-j)!$ is
$1/(4!j!)$ at degree four by integration on the simplex with
coordinate costs $1,\ldots,j$. Equivalently use the pole at one of
$\prod_{i=1}^j(1-z^i)^{-1}$ times the series for the power of $s$.
Bounded residual levels contribute $O(l^{j-1})$ for $j>0$.
For $j=0$ use the single term directly. Dividing by $12^5$ proves (1).

## Numerical application

Use the [two supports](primary-cylinder.md#the-two-supports)
and strict discounted cutoff $398861940503$ there, now with
$\ell=19$, $A=204554517$. The primary contact margin is 7 and
the margin for the multiplicity-18 cofactor is 137421893.
The auxiliary refund starts at 32935, giving surplus
37213996007697233457886958666. The
[verifier](../../../scripts/probes/fourth_order_lists/separant_ladder.py)
lists the terminal caps in `CAPS_19`, starting at weight $4q$ per row.
It tests all 97 first excluded triples as before. The weakest margin
is 2599068792570393187164395 at $(8,29,3)$.

Use the same initial weight split at 45, taking
$(d_0,w_0,q_0)=(312,148,21)$. The [accounting](primary-cylinder.md#covering-all-exceptional-words)
is unchanged except for (1), used on individual constituents of last
degree three through five whenever cheaper. In particular, the
singular charge covers the initial product even in the case of
an empty terminal product. The verifier recomputes both support ranks,
checks 204,144 cofactor inequalities and covers 5,187 terminal
triples per weight range.

| Initial weight | Maximizing $(d,w,q)$ | Ceiling after summation |
|---|---|---:|
| Through 45 | $(0,0,0)$ | 152039150374171988899347805111762245660 |
| Above 45 | $(41,25,3)$ | 124180664703971532507554625698872126651 |

The remaining budget is at least 2056037247786667529474349415139278825.
Run `python3 -B scripts/probes/fourth_order_lists/separant_ladder.py`.
The rank arithmetic and finite enumeration depend on the written
geometric bounds.

## Arbitrary base varieties

There is also an estimate for a graph over a proper intersection.
This lets us improve the primary count itself. Let $X$ be an
integral affine variety of dimension $s$ in the five jet coordinates.
Use positive integer caps $(E,G)$ per level and write $F_l$ for the
image of the level-$l$ polynomials on $X$, with
$\dim F_l=e\,l^s/s!+O(l^{s-1})$ (or eventual constant $e$ if $s=0$).
Let $R,C_1,\ldots,C_q$ fit level one with $C_1$ nonzero on the
generic point. Define $t_j$ as before and take the closure of its
graph over $C_1\ne0$. Give $t_j$ cost $j$. Then
$$
                  e(\text{graph})\le
                  e\sum_{j=0}^{\min(s,q-1)}\frac1{j!}.                 \tag{2}
$$
There is no restriction on the size of $q$ here.

Make the same twelfth-power cover, retaining the possibly nonreduced
coordinate ring $A$ and using caps $(12lE,12lG)$ to define $U_l$
on it. The graded algebra $\bigoplus U_l T^l$ is finite as a module
over the subalgebra generated by degree one. Indeed, before restriction
to the covered variety, the monomials form the integral points in the
cone over a rational polytope, hence a finitely generated monoid.
The level-one vertices are integral by Cramer's rule, since the nonzero
absolute minors of the two cap rows and coordinate constraints divide
12. A positive power of each positive-level monomial is a product of
vertex monomials by rational convex combination. This proves module
finiteness before restriction, and it passes to the image. In particular
the Hilbert function $h(l)=\dim U_l$ is eventually polynomial.
The free residue basis bounds it above by $12^5\dim F_l$ and below
by $12^5\dim F_{l-K}$ for fixed sufficiently large $K$. Its leading
coefficient is therefore $12^5 e/s!$.

Deform $C_1,\ldots,C_q$ independently to generic level-one forms
on the covered variety. At each successive graded quotient the next
form avoids every associated prime other than the irrelevant maximal
ideal. Indeed a prime containing all degree-one elements must contain
the positive-degree ideal by module finiteness. The remaining finitely
many primes miss a generic linear combination of the degree-one
elements. Consequently the kernel of multiplication by this form is
supported only at the irrelevant maximal ideal and has finite length.
The quotient by the first $j$ forms thus has degree-$l$ dimension
equal for large $l$ to the $j$th backward difference of $h(l)$. It
is eventually zero for $j>s$, and otherwise has leading term
$12^5 e\,l^{s-j}/(s-j)!$.

Choose $K$ large enough for all these eventual statements and the
residue basis. In the covered space keep only fraction monomials of
cost $c\le l$, but give each coefficient the space $U_{l-c+K}$.
Before deformation this contains $12^5$ independent copies of the
original level-$l$ space. After clearing $C_1^l$ its rank can only
increase under generic deformation, by taking matrix minors in a
fixed finite-dimensional piece of $A$. The original denominator is a
nonzerodivisor by freeness over the base domain. The generic denominator
is also a nonzerodivisor, since it has an independent constant
coefficient. Thus clearing computes the dimension on both open sets.

Apply the same leading coefficient reductions, this time starting at
$C_1$ since the base is already imposed. For instance replacing
$C_i t_j$ by $C_{j+1}R^{j-i+1}t_{i-1}$ frees $j-i+1$ levels for
the coefficient, precisely enough for the powers of $R$. No rewrite
increases the cost in the fractions. The fixed offset ensures that
the terms of largest index $j>s$ all reduce away, including on the
boundary $c=l$. Summing the remaining polynomial bounds by the same
simplex calculation proves (2).

For the primary proper intersections in
[the cylinder proof](primary-cylinder.md#the-primary-count-away-from-the-exceptional-product),
use the chosen predecessor $H_0$ and its derivatives, with
$E=\max(i,j+1)$, $G=j+1$ for a factor of pair $(i,j)$. In particular
$R=\mathcal P H_0$ now fits level one. Compute the Taylor numerators
on the ambient chart, then restrict to the component. This avoids any
invariance assumption on the second equation. The recurrence above
also holds with these larger caps. A prefix of length $a$ clears
with $S^{\max(0,a-5)}$ and fits level $a$. The graph retains the
five original coordinates and is isomorphic to the open base.
Thus [pinned incidence](pinned-incidence.md) applies to the
three-dimensional graph. Its regular cost is at most
$(1+1+1/2+1/6)B^3=8B^3/3$ per unit of base degree.
The complementary cut is unchanged. In (1) of the cylinder proof we
may therefore replace $4B^3+K_2$ by $8B^3/3+K_2$.

The same fixed-offset device extends (1) of this note to $q>5$ by
stopping the sum at index four. Keep the cost cutoff $c\le l$ and
give the lifted coefficients the caps $12(l-c+K)(E,G)$. For $j\ge5$
the quotient by the first six forms $C_0,\ldots,C_5$ is zero in these
bidegrees for sufficiently large $K$. On the open of simultaneous
nonvanishing above, six generic forms have common zero set of
dimension at most one by the incidence bound. Each orbit of the
two scaling parameters has dimension two. Indeed a nonzero $a$
or $V_0$ forces the first parameter of a stabilizer to be one.
A nonzero $b$ or $V_i$ with $i>0$ then leaves at most four choices
for the other parameter. Finite stabilizers suffice. For example,
the point with just $a=V_2=1$ nonzero has a sign stabilizer.
Thus the common zero set misses this open. The same irrelevant
ideal power argument as above now applies to the quotient itself,
including the boundary $c=l$ because of $K$. At any fixed
$q$ the earlier argument applies with this offset.

[SeparantLadder.lean](../../../ArkLib/Research/ProximityGap/Frontier/SeparantLadder.lean)
proves the denominator and coefficient identities, differential
recurrence including the terminal generator, and numerator recurrence
assuming the chart chain rule and Taylor rule. The filtered dimensions,
incidence bounds and numerical application remain written.
