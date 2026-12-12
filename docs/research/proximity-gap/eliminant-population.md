# Counting the lower-order alternative at half rate

Take $n=2^{30}$, $k=2^{29}$, $D=k-1$ and $A=722000000$.
On any injective grid over any prime field $p\ge P_{\rm BLS}$,
with any positive interleaving width, use
[scalar packing](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
and write $K=F(X)$ for the resulting function field. For any fixed
centre let the list consist of the messages with at least $A$ hits.

For **any nonzero** $E\in K[Y_0,Y_1,Y_2,Y_3]$ of total jet degree
at most $440000$ and derivative weight at most $240000$,
$$
 \#\{f\text{ in the list}:E(j_3 f)=0\}
 \le 7362021094813369855567540984479146923 .
$$
This uses **less than 5%** of the minimum budget
$B_{\min}=154095187621958656428822154526901524485$. The same
ceiling includes all the outside, singular and removable populations
defined below. There is no coefficient height constraint on $E$.
In particular this applies to the [compressed eliminant](compressed-eliminant.md).

The useful feature is that the Taylor recurrence comes from a small
fourth-order factor. The large equation $E$ enters as one proper
section, costing only linearly in its degrees. The remaining regular
fourth-order population is still open. This is a written necessary
condition for an over-budget list, with no new first-failure integer.

## A second support and its common factors

Assume the list is nonempty. Use the notation of
[critical products](critical-product.md), including
$\gamma=A-D+4=185129093$, the free contact order $g_a$ at site $a$,
and the [Hermite degree layers](hermite-layers.md).
Write $t$ for total jet degree, $x$ for degree in the positive slots
and $w$ for derivative weight. The support $(m,W,v,c,C)$ uses free
order $m$ and caps on $w,t$, last degree and $3t+2x$ respectively.

| Support | $m$ | $W$ | $v$ | $c$ | $C$ |
|---|---:|---:|---:|---:|---:|
| Contact | 2480 | 1843 | 3317 | 401 | 11681 |
| Population | 2990 | 2189 | 4028 | 406 | 14106 |

Use the Population row for the initial count. The support size,
enlarged local rank and cost (with $P,U$ the total degree and weight
moments) are
$$
 Z=122746319147049,\quad R=97101912982909900,\quad
 C_*=DP-U+nR=264489051667855440191737928 .
$$
Set $\ell=27$ and $L=mA-26\gamma+\lfloor26\gamma/6\rfloor
=2154768869651$. By [Hermite trajectory rank](hermite-trajectory-rank.md),
there are at least $Z-\lfloor C_*/L\rfloor=415680060$ independent
equations below this strict discounted cutoff vanishing to order
$\ell$ on the listed fourth jets. The shifted basis argument allows
$Dv>L$.

Use the family of **all** polynomial equations with that support,
cutoff and list multiplicity. No further free-contact condition is
imposed on this family. Let $G_0$ be the squarefree product of all
its common irreducible factors over $K$ involving $Y_4$ with minimum
exponent at least $\ell$. For any squarefree test polynomial the
[degree-layer bound](hermite-layers.md#the-resulting-estimate)
gives these ranks of the family modulo its $\ell$-th power.

| Lower bounds on total degree, weight, last degree and grade | Rank at least |
|---|---:|
| $(130,4,1,390)$ | 130,968,118 |
| $(15,60,1,75)$ | 20,985,331 |

The second row uses that weight 60 requires at least 15 positive
slots counted with repetition. Since the rank for $G_0$ is zero
when $G_0\ne1$, its degree is at most 129 and
$w_0=w(G_0)\in\{0,4,5,\ldots,59\}$, with zero for the empty product.

## Counting a reduced threefold

Here are the details permitting both a generic multiplicity discount
and [differential cuts](differential-cuts.md). Use
$$
 B=kn/A,\quad K_2=1+2B+4B^2,\quad L_3=k+80,\quad
 Q_3=\tfrac83 L_3^3 .
$$
Use [filtered degree](filtered-incidence.md) in five slots with
integer caps $(a,b)$ per level on total degree and weight. For
$a\ge b$ put
$$
 \Phi(a,b;i,j;u,z)=
 \frac{b^2}{288}\big(12b(iz+uj)+(36a-25b)jz\big),\qquad
 \phi(i,j;u,z)=\Phi(i,j+1;i,j;u,z)
$$
where the latter is used for $i\ge j+1$. The
[primary cylinder estimate](primary-cylinder.md#the-primary-count-away-from-the-exceptional-product)
bounds the degree of a proper intersection of actual pairs
$(i,j),(u,z)$ by $\Phi$, including its
[generic lengths](tangent-caps.md#3-keeping-the-multiplicity-during-incidence).
Use the actual pairs before enlarging either by nonnegativity.

Suppose the first equation is $H$, and $a\ge i,b\ge j+1$.
Off the zero set of its leading coefficient in $Y_4$, choose on
each reduced component the predecessor $H_0$ of the first generically
nonzero positive last partial of $H$. This predecessor vanishes
identically on the component. Write $S=(H_0)_{Y_4}$. The open set
$S\ne0$ carries the [successive derivative graph](separant-ladder.md#arbitrary-base-varieties).
Its normalized degree over a reduced threefold of degree $e$ is at
most $8e/3$. The graph is isomorphic to the open base. The
trajectory derivation multiplied by $S$ is
$$
 \mathcal V=S\mathcal P-(\mathcal P H_0)\partial_{Y_4},
 \qquad
 \mathcal P=\partial_X+\sum_{i=0}^3(i+1)Y_{i+1}\partial_{Y_i}.
$$
The [fraction recurrence](separant-ladder.md#why-adjoin-several-fractions)
holds before restricting to the component. Its derivative formulas
raise level by at most two with these enlarged caps. Prefixes of
length $r$ clear at level $r$ and the numerator of $c_k$ fits
level $k$. Actual jets on the open set intertwine the derivation
with differentiation in $X$ because $H_0$ vanishes identically
along those trajectories.

For the proper intersections before the large eliminant cut we claim
a bound $eQ_3$ on this open part **per reduced component**. Their
first and second total degrees are at most 298 and 8056, and the
two equations have levels at most 8056. Work over $K$.

* If the component is not invariant, its generic length $m_C$ in
  the intersection is at most $298\cdot8056$ by ordinary Bézout.
  The [generic derivative argument](differential-cuts.md#derivatives-at-a-generic-point)
  supplies an iterate of $\mathcal V$ of order at most $m_C$ of
  one of the original two equations, nonzero on the component.
  This still vanishes on every target. On the reduced graph the
  cut costs at most $h=8056+2\cdot298\cdot8056$ levels. The remaining
  dimension is at most two, and [pinned incidence](pinned-incidence.md)
  costs at most $(8e/3)hB^2\le eQ_3$ since $hB^2<k^3$.
* If the component is invariant, the derivation descends to its
  reduced coordinate ring. On this open it is an integral divisor
  on the smooth fourfold $H_0=0$. Its prime is locally principal
  there since regular local rings are factorial, so it is
  Cohen–Macaulay. When $c_k=0$ identically, the
  [invariant image bound](differential-cuts.md#invariant-components)
  applies directly. Otherwise cut the reduced component by the
  numerator of $c_k$, a nonzerodivisor of level at most $k$.
  Continue the [dimension induction](differential-cuts.md#cutting-the-other-components)
  on this base. The next schemes are successive proper sections
  of a Cohen–Macaulay scheme, so cycle lengths propagate exactly
  as there. The local derivative argument uses only localization,
  the descended derivation and the powers of the maximal ideal
  in the Artinian quotients. The last two level increases total
  at most $2(35+5)=80$. This gives $(8e/3)L_3^3$.

The complementary cut $S=0$ costs $eK_2$ by a level-one section and
[ordinary stratification](graded-primary.md#the-cost-of-solving-a-regular-equation).
For the large $E$ cut we need only the already regular open part,
with **no** length discount. There the ordinary differential-cut
theorem applies directly to the proper complete intersection on
the isomorphic graph, charging $Q_3$ per unit of original cycle
degree. In this application the equations fit level 440000.

For leading coefficients in the first four slots, use the
[three-dimensional cylinder chart](differential-cuts.md#a-three-dimensional-component).
Writing $V_j$ for the ambient normalized degree on slots zero
through $j$, the charge for a nonzero equation of caps $(i,j)$ is
$$
 J(i,j)=V_3(i,j+1)(4L_3^3+K_2)+V_2(i,j+1)K_2 .
$$
Indeed count zeros of its leading coefficient in slot three in the
first three slots by ordinary stratification. On the rest, the
predecessor chart in four slots costs $4L_3^3$ per unit of degree
and its complementary section costs $K_2$. If slot three is absent
only the first-three-slot count is needed.

## Outside the common product

Divide the family by the actual minimum powers of the factors of
$G_0$. Away from $G_0=0$ multiplicity $\ell$ is preserved. Use caps
$$
 X_0=4028,\quad y=2189-27w_0,\quad
 V=\lfloor2X_0/\ell\rfloor=298,\quad T=\lfloor2y/\ell\rfloor=162-2w_0 .
$$
Use the [three-cut decomposition](graded-primary.md#the-three-exceptional-sets)
on the common multiplicity locus of this reduced family. Components
of dimension at most two cost at most $V_4(4028,2189)K_2$.
On the remaining components [codimension-two compression](codimension-two-jets.md#compression-on-components-of-high-dimension)
gives one nonzero polynomial with caps $(V,T)$ vanishing at all
the relevant $K$-jets. Charge its leading coefficient by $J(V,T)$.

For each irreducible last-slot factor $H$ of this polynomial with
actual pair $(i,j)$ let $r<\ell$ be its minimum exponent in the
reduced family. Choose a member $H^r R$ attaining it. Use the proper
second equation $Q=R^2(H_{Y_4})^z$ with $z=\min(r,\ell-r)$ from
[primary multiplicity](primary-multiplicity.md#one-equation-on-the-whole-factor).
It vanishes at every target on $H$, including singular ones. Its
pair is bounded by
$$
 (u,b')=2(X_0-ri,y-rj)+z(i-1,j-4)\le(8056,4378)
$$
componentwise.

On each three-dimensional component of $H=Q=0$ where the required
order $\ell$ of $H^rR$ holds generically, the generic intersection
length is at least $2(\ell-r)$. Indeed take orders $e,a$ of $H,R$
in the ambient regular local ring at the generic prime. We have
$re+a\ge\ell$. To see this from partial vanishing, take three
algebraically independent coordinates of the component. The extension
over their rational function field has degree at most $298\cdot8056$
by Bézout, hence is separable since this is below $p$. In the two
remaining coordinates the point over that field is separable,
so after extension to a splitting field the local parameters are
coordinate differences and partial vanishing gives the claimed
order. The extension at one such point is faithfully flat with
extended maximal ideal the new maximal ideal. Thus the order
bound descends. As in the primary multiplicity argument the
associated graded ring is a polynomial ring and
$$
 e\,\operatorname{ord}Q\ge e(2a+(e-1)z)\ge2(\ell-r).
$$
The local length follows by subtracting Hilbert–Samuel functions
on the hypersurface. We may therefore charge its reduced degree
using the indicated divisor of the cycle degree.

If the order condition fails generically, some jet partial of
$H^rR$ of order below $\ell$ cuts the reduced component properly
and still vanishes at every target. This costs at most $X_0$ levels
since the degree and weight are at most $4028,2189$. Ordinary
stratification costs $X_0 K_2$ per unit of reduced degree. Since
$2\ell X_0 K_2\le Q_3$, even this case fits the charge
$(Q_3+K_2)/(2(\ell-r))$ per unit of cycle degree. No pointwise
length is used as a generic length.

For each $y$ take the maximum
$$
 M_y=\max_{r,j,i}
 \frac{\Phi(\max(i,j+1),j+1;i,j;u,b')}{2(\ell-r)j}.
$$
Test $0\le r<\ell$, $4\le j\le T$, $rj\le y$ and the endpoints
of $\lceil j/4\rceil\le i\le V$ subject to $ri\le X_0$.
For fixed $r,j$ the expression is convex piecewise affine in $i$
since $b'\ge0$. The factor weights sum to at most $T$. Hence the
outside count is bounded by
$$
 O(w_0)=V_4(4028,2189)K_2+J(V,T)+T M_y(Q_3+K_2). \tag{1}
$$

## Removing the singular and low-contact trajectories

Assume $G_0\ne1$. Pay $J(129,w_0)$ for the leading coefficient of
$G_0$. For each irreducible factor $H$ of $G_0$ maximize
$$
 \tau(H)=\max_{s,Q}\frac{m_s A-\Delta_*(Q)}
                              {\operatorname{ord}_H Q}
$$
over both supports $s$ and all their nonzero free-contact equations
with order $m_s$ and $\Delta_*<m_s A$. A zero denominator means
infinity. Both families are nonempty by positive surplus.
Choose a maximizing $Q_H=H^u B_H$ with $H\nmid B_H$. Cut $H$ by
$$
             (G_0/H)\,\partial_{Y_4}^{[u]} Q_H .
$$
Modulo $H$ the Hasse partial equals $(H_{Y_4})^u B_H$.
The section is proper by squarefreeness and the last degrees
being below $p$. When $u=0$ it vanishes on the whole list by
free contact and degree. Otherwise the cut includes the separant
zeros, intersections with other factors of $G_0$ and all solutions
on the cofactor. The degree pair is at most $(4028+129,2189+w_0)$.
Using the common filtration $(129,w_0+1)$, sum the actual
first directions by linearity of $\Phi$ and enlarge the second.
The total including the leading coefficient is at most
$$
 D(w_0)=J(129,w_0)+\phi(129,w_0;4157,2189+w_0)(Q_3+K_2), \tag{2}
$$
with $D(0)=0$ by convention. The reduced threefold estimate applies
with no length discount here.

Each remaining trajectory solves a unique factor $H$ of $G_0$
regularly and, on **every** set $I$ of $A$ hits, satisfies
$$
 \gamma\ge \sum_{a\in I}g_a(H)-\Delta_*(H)\ge\tau(H).
$$
This is the [cofactor and separant argument](critical-product.md#individual-and-simultaneous-thresholds)
with the maximizing support. Thus $H$ is critical for both rows.
For either row with surplus $S_s=m_s AZ_s-C_{*,s}$, the lower
bound for the integral excess is $\lceil S_s/\sum_{i\ge1} Z_{s,i}
\rceil$, where $Z_{s,i}$ counts the support with $i$ times
$(d,w,q,\max(3d,5\lceil w/4\rceil))$ deducted for degree triple
$(d,w,q)$ of $H$. Taking the larger lower bound gives

| $(d,w,q)$ | Excess at least |
|---|---:|
| $(1,4,1)$ | 36,340,000 |
| $(15,8,1)$ | 88,445,179 |
| $(16,8,1)$ | 90,074,328 |
| $(10,9,1)$ | 89,685,228 |
| $(12,8,2)$ | 84,953,212 |
| $(17,8,2)$ | 92,673,869 |
| $(5,20,5)$ | 185,022,741 |

The first row applies universally by monotonicity. In particular
[saturated contact](saturated-contact.md) gives zero polynomial
variation and four independent Taylor tail differentials. The
characteristic exceeds $k+3$ and $\Delta_*(H)+4$ since $H$ divides
a free equation below $m_s A$.

## The proper section by the eliminant

Let $G_c$ be the product of factors of $G_0$ critical for both
supports. By the [simultaneous bound](critical-product.md#individual-and-simultaneous-thresholds)
on the Contact row, $w=w(G_c)\le20$. When $w>0$, the same bound
requires $S_s\le\gamma\sum_{i\ge1}Z_{s,i}$ for the product itself.
Testing the first excluded total degree at weight $w$ with $q=1$
gives these upper bounds $d_w$.

| $w$ | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $d_w$ | 64 | 62 | 60 | 59 | 57 | 55 | 53 | 50 | 48 | 45 | 42 | 39 | 35 | 31 | 25 | 19 | 12 |

Every such factor involves $Y_4$ and is therefore coprime to $E$.
For $E$ of pair bounded by $(v_E,W_E)$ use common caps
$(s_w,w+1)$ with $s_w=\max(d_w,w+1)$. Summing the actual first
directions as in (2), the remaining **regular** trajectories on $E$
cost at most
$$
 P_E(w)=\phi(s_w,w;v_E,W_E)Q_3,\qquad P_E(0)=0 .             \tag{3}
$$
This uses the fourth-order recurrence on $H$ regardless of
singularities or multiplicities of $E$. Since each discarded
factor has weight at least four, either $w=w_0$ or $w\le w_0-4$.

## Exact totals and proof boundary

Maximize $O(w_0)+D(w_0)+P_E(w)$ over the permitted pairs of
weights. The table rounds up once.

| Caps $(v_E,W_E)$ | Condition | Maximizing $(w_0,w)$ | Ceiling |
|---|---|---|---:|
| $(440000,240000)$ | Any | $(0,0)$ | 7362021094813369855567540984479146923 |
| $(440000,240000)$ | $w_0>0$ | $(59,20)$ | 7148230216380740216501650389185152074 |
| $(113031,45073)$ | $w_0>0$ | $(4,4)$ | 6151643327401299997273036815744444725 |
| $(113031,45073)$ | $w_0\ge8$ | $(8,8)$ | 5181988851758978039984195053214857149 |

For $w_0=0$ the outside estimate covers the whole list. Hence
for the smaller eliminant caps, an over-budget list would leave
at least **147943544294557356431549117711157079761** trajectories
outside the counted union. The residual product has last degree
at most five. At least one of its factors must therefore have
at least **29588708858911471286309823542231415953** remaining
regular trajectories.

For comparison, if all remaining words lie on a single last-linear
factor of pair $(15,8)$, the [ordinary isolated count](graded-volume.md)
applies by independence of the four tail differentials. Adding
$\frac{164875}{72}k^4-\frac{6335}{12}(k-3)^4$ to the unconditional
bound before rounding gives ceiling
$153744408954667331824288721258663933318<B_{\min}$. This rules
out that single remaining case. It does not sum such an allowance
over multiple possible factors.

Run the [exact verifier](../../../scripts/probes/fourth_order_lists/eliminant_population.py)
with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/eliminant_population.py

The verifier recomputes both ranks and layer sums with two choices
of specialization, checks 253866 endpoints in (1) and enumerates
the weight pairs. In addition to $k>10^4$, $6A\ge n$ and
$10(A-k)\ge n$, it checks the cut levels, the non-invariant
degree allowance and the characteristic guards. In particular
multiplying the total by $2\ell$ restores every possible length
discount, so the check against $B_{\min}2^{128}\le p$ covers
the original cycle degrees times $L_3^3$ in all differential cuts.
The geometric bounds are written arguments.
