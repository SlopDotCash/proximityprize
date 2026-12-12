# Intersecting local blocks in half-rate MCA

Let $1\le k\le n/2$ and take any injective evaluation grid in a prime field, at any positive interleaving width. For one received pair let $M$ count the distinct [bad scalars](grand-challenge-theory.md) with at least $A$ agreements on a support lacking a joint explanation. Put
$$
 s=70177/100000,\qquad A=\lceil sn\rceil .
$$
Then **$M<2^{28}n$**. At $n=2^{30}$ and $p>2^{28}n$ we obtain
$$
 A=753519800,\qquad M\le3901247969673<2^{42}.
$$
Thus for $p\ge2^{170}$ at tolerance $2^{-128}$ the first failure is at least **320,222,025**. The proof is written with exact arithmetic checks and selected Lean lemmas. The [larger BLS budget](full-prize-review.md) already gives a higher floor. The $n$ and $2n$ budgets and the sharp thresholds remain open.

## 1. What to count

The [residual quotient argument](mca-residual-quotient.md), abbreviated RQ below, gives an intersection bound for each polynomial witness. The [packet argument](mca-packet-projection.md) lets a multiplier use more local monomials if we account for how many products can escape the ordinary interpolation space. A difficulty is choosing the extra monomials. Admitting whole blocks needlessly increases the space in which products can land.

A local class has two useful descriptions. One describes a polynomial in the two chart variables. The other keeps track of how much of the original derivative cap remains after multiplication. The truncation at a site makes it possible to choose **different representatives of the same class** for these two jobs. Take the intersection of their images in the truncated ring. Multiplication then respects both descriptions. This produces a rectangular array of new dimensions at each layer. In the hardest comparison below, removing these dimensions changes both surplus signs.

Two further steps reduce the cost. For quartics, evaluating at the mean of the four roots gives an invariant that complements the discriminant. When several irreducible factors survive the two initial equations, apply the derivative estimate to their squarefree product. An auxiliary equation that misses just one of them is enough to reduce the derivative degree. Only one factor can ever require the expensive linear test. This last observation is related to [successive elimination in list interpolation](linear-contact-quotient.md). We claim no priority for the underlying techniques.

## 2. Interpolation and the first reductions

We use [RQ §§2–4](mca-residual-quotient.md#2-the-common-interpolation-test) including its scalarization, source ceiling correction, order tests and local intersection proof. Here are the choices and changes. Assume $p>2^{28}n$ until the end. Project over an infinite algebraically closed constant extension $K$, avoiding the finitely many proper subspaces that would make any selected support jointly explainable. Each label $z_i$ has a witness $P_i$ of degree at most $D=k-1$, and hit indicator $H_{ix}$ for $P_i(x)=L_x(z_i)$ with $L_x(Z)$ the received affine function. Its site mean is at least $s$. Allow $2n$ labels for constant messages as in RQ.

Use strict weight below $W$ for variables $(X,Z,Y,V)$ of weights $(1/n,0,1/2,1/2)$, with $Y=P_i,V=P_i'$, joint degree at most $B$ in $(Z,Y,V)$ and $V$ degree at most $h$. For $a_l=\min(l,h)$ use
$$
 S_B(W,h)=\sum_{l=0}^B(B+1-l)(1+a_l)(W-l/2)_+,\qquad
 C_B(q,h)=\sum_{l=0}^B(B+1-l)\sum_{i=0}^{a_l}(q-l+a_l-2i)_+ .
$$
For a differential equation $g$ of weight $w$, joint degree $j$, derivative degree $v>0$ and chart order $o$ put $b=\lfloor2w\rfloor$ and
$$
 F(W,w)=S_B(W,h)-S_{B-j}(W-w,h-v),\qquad
 G(q,o)=C_B(q,h)-C_{B-j}(q-o,h-v).
$$
If $W\le\mathbb E q_xH_{ix}$ for every retained row on $g$, and $F(W,w)>\mathbb E G(q_x,o_x)$, we have an auxiliary equation $Q$ vanishing on all those rows, with $g\nmid Q$. Section 3 will allow a deduction from $G$. The comparison counts the quotient by **all** global multiples, so this assertion holds for a product as well. Weight, joint degree and derivative degree add under multiplication. The ceiling correction pairs the smaller layers by the jet exponents of a highest-weight term of that product.

Take the two primary equations at $W=rs$, with order $r$ everywhere.

| $r$ | $h$ | $B$ | largest jet degree | $S_B(rs,h)-C_B(r,h)$ |
|---:|---:|---:|---:|---:|
| 19 | 3 | 60000 | 26 | $11377413/50000$ |
| 29 | 9 | 200 | 40 | $2831581/20000$ |

Both vanish on all rows. Factor over $K[X,Z,Y,V]$. Strip all copies of the common irreducible factors of positive $V$ degree from the first polynomial. Any row outside these factors kills the remainder and the second polynomial. Their $V$ resultant is nonzero by Gauss' lemma, since no positive-degree factor is common. If either is independent of $V$, use it directly. This gives one plane equation, with value and joint degree caps $(360,541000)$ from $9\cdot26+3\cdot40$ and $9\cdot60000+3\cdot200$.

Let $g$ be the squarefree product of the common positive-degree factors. Stop if empty. For it and any nonempty subproduct,
$$
 1\le v\le3,\quad j\le200,\quad w<19s,\quad v\le b\le26,\quad o\le b+v.
$$
The order bound follows from the triangular basis of RQ. No factor $X-x$ divides the product. Delete rows on the resultant of the initial product with $g_V$, of caps $(130,1000)$ since $v+(v-1)\le5$. It is nonzero by squarefreeness, primitivity and $p>3$. Each remaining row kills exactly one factor, and has nonzero separant on every subproduct containing that factor.

For $v\ge2$ apply §4 to the current product. Some irreducible factor $f$ of it does not divide $Q$. Thus $\operatorname{Res}_V(f,Q)$ is nonzero and covers all assigned rows on $f$. Its caps are bounded by
$$
 d'=v\lfloor2W\rfloor+(b-v)h,\qquad J'=vB+(j-v)h.                 \tag{1}
$$
Indeed RQ (3) gives these bounds with the degrees of $f$ in place of the product. Both $b-v$ and $j-v$ dominate the corresponding differences for $f$ by additivity and rounding down. Remove $f$ and repeat. There is at most one step each with $v=3,2$, then at most one remaining factor of degree one.

### Specialization of the last linear factor

Write this factor as $g=A_0+B_0V$. If $A_0=0$, irreducibility gives $g$ proportional to $V$, already covered by constant messages. For $b\le5$ and $\deg_Y B_0\le3$ remove identically zero evaluations of the nonzero positive $Y$ derivatives of $B_0$. Their product has caps $(15,600)$. The zeroth derivative was covered by the separant. The quartic argument below uses no derivative exclusions.

Preserve nonzero coefficients of $A_0,B_0$ and, if their $Y$ degrees have positive sum, one nonzero $X$ coefficient of their $Y$ resultant. This costs at most $j(2+2b-1)\le200\cdot53$ labels. The resultant is generically nonzero by coprimality. Its specialized identity implies that every common factor after specialization depends only on $X$. For each grid site $x$, preserve one nonzero coefficient of $g(x,Z,Y,V)$ in $Y,V$, costing at most another $jn$ labels. Such a coefficient exists since $X-x$ does not divide $g$.

Now divide both specialized coefficients by their common divisor in $K[X]$. It is a unit at every grid site. All local orders and initial proportionalities used in RQ §4 are preserved, the specialized coefficients are coprime, and their weights can only fall. The graph division and intersection estimates there apply to this divided pair. If the graph quotient is zero, the divided denominator is a unit, implying ordinary order zero at every grid site. We continue to use the **original** $g$ for interpolation.

## 3. Two lifts of one local class

Work at a site with $T=X-x,\ U=Y-L_x(Z)$ in the chart $U=Tz,\ V=z+Tz_1$ modulo $T^q$. A hit gives regular $z=(P_i-L_x(z_i))/T$ and $z_1=z'$. Use a linear factor $g=A_0+B_0V$ at a radial site in the sense of RQ §4. The common lower bound on ordinary orders is $m$, and the layer $T^m$ after $U=Tz$ is $(V-z)C(1,z)$ with $C$ a nonzero homogeneous form of degree $m-1$. The order in the final chart is exactly $o=m+1$, by the coefficient of $z_1$. For the following discount we have $2\le m<q-h$, $h<q<2h$, $j\le200$ and $B>2h+200$.

Fix scalar power $c$, layer $T^d$ with $d<q$, and homogeneous degree $u$ in $z,V$. Read the polynomial at $z=1$ in the ring $K[V]/(V-1)^{q-d}$. This models the block exactly. The homogeneous lifts of $(V-1)^i$ for $i\le u$ give $T^{d+i}z^{u-i}z_1^i$ after substitution, times $Z^c$. The surviving terms from different blocks are independent since all four indices $c,d,u,i$ can be recovered. Write $[a,b]$ for the span of the classes of those powers of $V$ with exponents from $a$ through $b$. Its dimension is the smaller of the interval length and $q-d$, by invertibility of $V$ at 1 and division by the monic modulus.

The ordinary block for $c+u\le B$ is $[\max(0,u-d),\min(u,h)]$. Indeed a term in $z$ of degree $a$ originally came from $U^a$ and requires $a\le d$. At $d\ge q-h$ and $1\le x'=u-d\le h$ enlarge it to
$$
                    [0,u]\cap[x',h].
$$
When $x'\le0$ the ordinary block already contains the full image $[0,u]$ at these layers. For $u\ge h$ the intersection is ordinary. The two intervals together contain $[0,h]$ and fill the ring. Write $n'=q-d$, $L=(n'-d-1)_+$ and $S'=h+1-n'$. The enlarged dimension is
$$
 \min(n',u+1)+\min(n',h+1-x')-n'.
$$
Subtracting $\min(n',d+1,h+1-x')$ gives
$\big(\min(x',L)-(x'-S')_+\big)_+$. This counts pairs $1\le i\le L$, $0\le k<S'$ with $i+k=x'$. All pairs fit in $1\le x'\le h$. Thus the excess per scalar power summed over the layers is
$$
 R(q,h)=\sum_{d=q-h}^{q-1}(q-2d-1)_+(h+d+1-q)
       =\frac{(a+1)l(l+1)}2-\frac{l(l+1)(2l+1)}3,
 \quad a=2h-q,\quad l=\lfloor a/2\rfloor.
$$
The last equality sums $i(a+1-2i)$ for $1\le i\le l$.

**Multiplication.** Enlarge the ordinary input of caps $(q-m-1,h-1,B-j)$ for scalar powers through $B-h-200$ and the ordinary output of caps $(q,h,B)$ through $B-h$. These scalar ranges apply only to the new directions. They fit because the input additions all have $u<h-1$ and multiplication increases the joint degree by at most $j$.

In the input, the added layers start at $d=q-h-m$. In $g$ group terms $T^t z^{a'}V^{b'}$ by fixed $t$, scalar power and total degree $u_g=a'+b'$. We have $t\ge m$, $a'\le t$, $b'\le1$. The output layer starts at $d+t\ge q-h$. Ignore terms with $d+t\ge q$. Choose one input lift in each interval. They agree through precision $q-m-1-d$. The necessary precision $q-d-t$ is higher only when $t=m$, by one. In that case the grouped multiplier vanishes at $V=1$ by the radial identity, so the products still agree. Grouping before this comparison matters.

The first lift gives a representative in $[0,u+u_g]$. The second lies in $[x'',h]$ if $x''=x'+u_g-t>0$. Indeed $x''\le x'+1$, and an increase by one requires $b'=1$ in every term. When $x''\le0$ the first lift already lands in the ordinary block. If the second representative has powers larger than the homogeneous degree it is used only in the truncated ring. The first representative supplies an actual homogeneous polynomial. No inverse of the specialized slope is used.

Multiplication on the input is injective by additivity of $T$ order in the final chart over $K[Z,z,z_1]$. Ordinary inputs already map to ordinary outputs. Intersect the enlarged image with the ordinary output. Projection modulo the ordinary output can lose at most the added output dimension, by [the dimension lemma](../../../ArkLib/Research/ProximityGap/Frontier/McaPacketProjection.lean). Consequently in the comparison of §2 we may subtract
$$
 \Delta_m=(B+1-h-200)R(q-m-1,h-1)-(B+1-h)R(q,h)                \tag{2}
$$
from the cost $G(q,o)$ at the site. Every resulting condition is a polynomial congruence to a multiple in the chart. It survives specialization even if leading coefficients disappear.

## 4. Numerical comparisons

All tests below are affine in the factor joint degree $j$ on active layers. Check the endpoints $0,200$, using each individual inequality before taking a maximum. All relevant cutoffs are strictly within the joint caps. For each successful comparison take (1).

### Linear derivative, $b=6$

Write $e$ for the radial flag, $o=m+e$ and $I=o^2-e(o+1)$. Use [RQ §4](mca-residual-quotient.md#4-the-residual-inequality) for every retained row,
$$
 \mathbb E I\le11w-18,\qquad
 X_*=(\mathbb E I-10w+35/2)_+\le\mathbb E(mH_{ix}).
$$
In particular $X_*\le w-1/2\le3$. Take $r=1000,h=1015,t=11,B=31000000$, $q=r+tm$, $W=rs+tX_*$. This supplies enough weighted hits. Subtract (2) only at radial sites with $2\le m\le6$. The five discounts in order are
$$
 3936345150360,\quad7725913707000,\quad11346873778786,\quad
 14817173828612,\quad18124166320190 .
$$
Call the resulting cost $C_e(o)$. Set $W_0=rs+5t/2$ and $U_*=(C_1(5)-C_1(4))/8$. For $0\le o\le7$ with $e=1$ allowed only for $o\ge2$, the checks give
$$
 C_e(o)\le C_1(4)+U_*(I-11).
$$
Let $N_B(W,h)$ count the layers of $S_B$ with $l<2W$, weighted by $(B+1-l)(1+\min(l,h))$. Put
$$
 K_*=N_B(W_0,h)-N_{B-j}(W_0-3,h-1),\quad
 N_*=N_{B-j}(rs-7/2,h-1),\quad E_*=18ht(6t+2).
$$
The tangent bound of RQ (6) applies as $2rs-7>h+6$. Its slope in $W$ at $w=3$ has downward jumps of at most $6h$ at half integers, across at most $6t+2$ knots over distance at most $3t$. Hence
$$
 F(W,w)\ge F(W_0,3)+K_*(W-W_0)+N_*(w-3)-E_* .
$$
The exact checks give $U_*>tK_*>0$, $N_*+tK_*>11U_*$ and
$$
 F(W_0,3)-E_*-C_1(4)-4U_* \ \ge\ 586109283691/100>0.
$$
Indeed $x=\mathbb E I-15\le11(w-3)$ and $W-W_0\ge t(x-10(w-3))$, so the extra terms dominate $U_*x$. This proves the strict comparison. Without the enlargement the two reference surpluses are $-951670460131609/100$ and $-953053265005609/100$.

### Linear derivative, squarefree quartic denominator at $b=5$

For this and all remaining cases take $B=1500000$. Put $u=w-5/2$, $B_0=\sum b_iY^i$ of degree four in $Y$ and $r_*=-b_3/(4b_4)$. Evaluate at the mean of the roots,
$$
 R_*=4(4b_4)^3 B_0(X,Z,r_*)=-3b_3^4+16b_4b_2b_3^2-64b_4^2b_1b_3+256b_4^3b_0 .
$$
Translation in $Y$ just translates the center, preserving $R_*$. Its normalized site degree is at most $2+4u$, since the coefficient bounds are $2+u-i/2$. The translated coefficients have orders at least $\phi_i(o)=\max(o-1-i,\mathbf1_{o>i})$ as in RQ §5. For $0\le o\le6$ the discriminant and $R_*$ therefore have respective lower orders
$$
 d=(0,0,1,3,7,12,18),\qquad \rho=(0,0,0,0,3,4,8).
$$
These follow term by term. The discriminant is nonzero and $\mathbb E d_o\le6w-9$.

If $R_*\ne0$, $\mathbb E\rho_o\le2+4u$. From $11(o-4)\le2(d_o-7)+\rho_o-3$ obtain $\mathbb E o\le(1+16w)/11$. If $R_*=0$ the polynomial $E=(4b_4)^5 A_0(X,Z,r_*)$ is nonzero by coprimality, with normalized degree at most $5/2+6u$. We claim $\operatorname{ord}E\ge2(o-2)$. For $o\ge3$, the last three terms in the translated formula for $R_*$ have positive order and hence the translated $b_3$ vanishes at the site. For $o\ge5$ those terms have order at least five, so $b_3$ has order at least two.

When $b_4$ is a unit and $o\ge3$, the regular graph of $r_*$ passes through the received value. On it $g(X,Z,r_*,r_*')=A_0(X,Z,r_*)$ has order at least $o$ by the chart. Here $o\le4$ by $\phi_4$. If $b_4$ vanishes and $o\ge3$, clearing the fifth power already gives order five, using the translated numerator and denominator of the center. For $o\ge5$ this improves to ten if $b_4$ has order at least two. If its order is one the center again passes through the received value, giving at least $5+o$ after clearing. These cases prove the claim and give $\mathbb E o\le13/4+3u$.

Apply the uniform chord test RQ (7) with $r=2000$, $q=r$, $W=rs$. The upper bounds $\mu$ on $\mathbb E o$ are as follows. The last one follows from $5(o-4)\le d_o-7$.

| Condition | $w$ | $h$ | $\mu$ |
|---|---|---:|---|
| $R_*\ne0$ | $[2.5,3]$ | 550 | $(1+16w)/11$ |
| $R_*=0$ | $[2.5,2.8]$ | 650 | $13/4+3u$ |
| $R_*=0$ | $[2.8,3]$ | 650 | $4+(6w-16)/5$ |

### Other cases

* For $v=1$, $b\le5$ and $\deg_Y B_0\le3$, use all 18 subdivisions and charges of RQ §5, including the residual bound. For repeated quartics use its two uniform tests. These all have $r=2000,h\le1000$.
* For $v=1$ and $7\le b\le26$, use $r=400,h=200$ with the RQ upper bound $((2b-1)w-b^2/2+1+l(l+1))/(2l)$ for $\mathbb E o$, where $l=\lfloor0.68b+1/2\rfloor$. The comparison is concave in $w$ after the chord bound, so both endpoints suffice.
* For a product of degree $v=2,3$, the separant bound RQ (4) gives $\mathbb E (o-1)_+H_{ix}\le w-1/2$. Use $q=(r-t(o-1)_+)_+$ and $W=rs-t(w-1/2)$. For each $v\le b\le26$ the [profile table](../../../scripts/probes/probe_mca_block_intersection.py) lists $(r,h,t)$ in order, grouped by shared $r,h$. Compare $F$ with the maximum $G$ over $0\le o\le b+v$. Check the endpoints of $[b/2,(b+1)/2]$ and each point where $2W$ or $2(W-w)$ is integral. The source difference is affine between these points. The 1,210 and 992 comparisons, including both joint endpoints, all have positive margin.


## 5. Counting scalars

Write $L=n-A+1$. For a nonzero plane equation of value and joint caps $(d,J)$ use
$$
 P(d,J)=d\max(L,10J)+5J .
$$
Indeed separate the $\ell$ nonvertical line components over the algebraic closure. They cost at most $\ell L$ on nonjoint rows. The remaining components have value degree at most $d-\ell$ in total. By [the component estimates in the surface proof](mca-surface-rows.md#6-full-column-rank-at-the-four-bls-test-points), each nonlinear component of total degree $j'$ costs at most $\max(5,10(d-\ell))j'$, since $n/(A-D)<5$. Vertical lines cost one each. Sum their degrees and use $\ell\le d$. The characteristic condition $4d(d-1)D<p$ holds for all $d\le6900$.

Here are all the payments, using (1). The profile verifier bounds the two higher derivative rows separately at every weight interval. The last payment uses the largest caps across the cases of §4, including $W\le1000s+33$ for degree six.

| Source | $d$ | $J$ |
|---|---:|---:|
| Outside the common product | 360 | 541000 |
| Product separant | 130 | 1000 |
| Positive derivatives of the denominator | 15 | 600 |
| Degree three elimination | 2050 | 4600000 |
| Degree two elimination | 2050 | 3100000 |
| Last linear factor | 6900 | 31300000 |

Add $202n+10600$ for specialization and constant messages. At $n=2^{30}$ all $10J\le L=320222025$, giving the stated $3901247969673$. Each plane payment is an upper bound. Missing steps cost zero.

### Other lengths

Use $P(d,J)\le dn+10dJ+5J$ to obtain the following costs, each including the specialization and constant allowances. Let $E_0$ use the first three rows, $E_1$ the first five and $E_2$ all six.
$$
 E_0=1951713600+707n,\quad
 E_1=159840213600+4807n,\quad
 E_2=2319696713600+11707n .
$$
For shorter lengths use a second bound on the remaining regular rows. Apply [the shortened Taylor cut, §§2–3](sponsor-mca-interpolation-progress.md#2-a-common-degree-for-all-jet-equations) in order one. With monomial caps $\deg_Z\le200,\ \deg_Y+\deg_V\le a,\ \deg_V\le l$ and $l\le a$, the embedding degree is bounded by $3\cdot200l(2a-l)$ by counting products in the dilated region. For $a\ge b,\ l\ge v+1$, the equation is a hyperplane cut and its separant, the separant times $V$ and $(\partial_X+V\partial_Y)g$ fit. The regular locus on that surface thus costs at most the embedding degree times $(10n/7)^2$, since $\max(2kn/A,L)\le10n/7$. The separant deletion in §2 ensures regularity. Take $(a,l)=(26,4)$ on the entire product, or $(6,2)$ on just the last linear factor when $b\le6$. For $b>6$ the last linear equation has $J\le1600000$ by (1). Overcounting constant and specialization terms once more for that equation gives the following choices.

| Length | Upper bound |
|---|---|
| $10\le n\le1100$ | $E_0+236000n^2$ |
| $1100\le n\le9500$ | $E_1+\max(24500n^2,110408010600+7102n)$ |
| $9500\le n$ | $E_2$ |

Subtract $2^{28}n$. Convexity reduces the first two comparisons to the endpoints, and the last has negative slope. The strict slacks at the endpoints in order, checking the last at 9500, are 709033890, 7766510300, 25017677500, 179125951900 and 230328901900. For $n<10$ there are at most $2^n$ supports, each determining at most one bad label by subtracting any two explanations. Finally if $p\le2^{28}n$ in a prime field, $M\le p<2^{28}n$ since the right side is composite.

## 6. Checks and proof boundary

~~~sh
python3 -B scripts/probes/probe_mca_block_intersection.py
python3 -B scripts/probes/probe_mca_block_checks.py
./scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaBlockIntersection.lean
~~~

The [first verifier](../../../scripts/probes/probe_mca_block_intersection.py) uses the RQ closed forms. The [replay](../../../scripts/probes/probe_mca_block_checks.py) uses the same cases with direct homogeneous sums, including 1,567 local ranks and 2,828 distinct arguments for source and slope counts. It also performs separate finite-field elimination in 29,965 blocks and on 40 products. The tests include leading-coefficient drops, bounded scalar powers and characteristic two. They test the local algebra only. For example the output enlargement has dimension 44 in the bounded $(q,h,m,B)=(10,7,3,13)$ test, but only 34 dimensions are lost. The proof needs only an upper bound on that loss.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaBlockIntersection.lean) checks the intersection calculation given the interval ranks, diagonal counting and the rectangle sum, the multiplication index and precision bounds, the quartic charge combination, and the arithmetic implications of the geometric prices. The polynomial maps, intersection multiplicities, surface estimates and the interpolation profiles are outside this formalization.
