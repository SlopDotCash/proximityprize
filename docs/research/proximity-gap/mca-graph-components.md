# Counting prolonged graphs as components of two third-order equations

**Written result.** At half rate and length $n=2^{30}$, over any prime field of size at least the BLS12-381 scalar prime, for any injective grid and positive interleaving width, **731,521,000 agreements suffice** for MCA safety at tolerance $2^{-128}$. This gives **342,220,824 safe errors** and **first failure at least 342,220,825**, improving the written bound in [the two-order argument](mca-mixed-orders.md) by **179,000**. This uses the written local rank and geometric inputs of that note. No Lean or matching failure claim is made.

Strict contact alone cannot force a nonzero restriction. Two coprime strict third-order equations can both belong to the full saturated graph ideal, with local intersection length exactly one (§6). But if they both vanish, the graph is a whole component of their intersection. We can pay for all such graphs together. A quotient by a *single third-order factor* produces the second equation unless that factor is small. We use the original order-two equation for the tangent and persistence theorems in either case.

## 1. Input spaces

Use $k=n/2$, $D=k-1$, $A=731521000$, $\gamma=A-D$, $K=\mathbb F_p(X)$. Use the projection and original nonjoint sets of [the mixed argument](mca-mixed-orders.md) §1, fixing one witness per label and marking $A$ of its agreements. Use ordinary jets $U_i$, scalar $Z$, site exponent $b$, scalar exponent $c$, jet degree $t$, index $I$, weighted cutoff $b+Dt<mA$, and the backward Taylor charts of that note. Bounds on $(c+t,t,I,\deg_{U_r})$ are given in that order for order $r$. Write $\Delta$ for the maximum of $b+Dt$.

* Use the order-two primary of mca-mixed-orders.md §2 with $(m,W,L,H)=(6600,3013,1431,16450000)$, including both additional caps $i+3j\le3L$, $t+2(i+j)\le3V-2m$. Here $V=8992$, and the surplus is **18473786015767183503150**. Assign a strict irreducible factor to each witness as there. Write $P=(h_0,v_0,w_0,a_0)=(16450000,8992,3013,1431)$. Reserve scalar, lower-order and singular cases as in §4 below. At a remaining witness its strict factor $g$ is regular in $U_2$ and all other order-two factors are units.
* Independently use a third-order interpolant $F$ of multiplicity 64 with caps $B=(3500,87,34,8)$ and $x=\deg_{U_1}+\deg_{U_2}+\deg_{U_3}\le\min(t,34,21+87-t)$ on monomials. This uses exactly the layer proof of mca-mixed-orders.md §3. Recentring preserves the support, and removing the common power of $U_0$ in each layer replaces its positive-jet cap by the indicated minimum. Its source, enlarged one-site rank and surplus are **6923958142250300940**, **6448274362**, **176267143984652**.
* The quotient profile has order three, multiplicity 135 and caps $Q=(7500,183,71,15)$ with no extra constraint. The same calculation using [the capped rank formula](mca-capped-rank.md) §1 gives **504567286107335080444**, **465943684019**, **4264064947494369788**, respectively. Both third-order jet caps are $\lfloor(mA-1)/D\rfloor$.

## 2. Restriction and quotient

Write $S_g=g_{U_2}$ and $D_2=\partial_X+U_1\partial_{U_0}+U_2\partial_{U_1}$. In five variables over $K$ the graph has prime ideal
$$
 I_g=(g,D_2g+U_3 S_g):S_g^\infty.
$$
Indeed on inverting $S_g$ one eliminates $U_3$ over the domain defined by $g$. On this open the graph $\Gamma_g$ is smooth of dimension three. Its closure determines $g$ by contraction to the four base variables. Distinct $g$ therefore give distinct components. All actual assigned witnesses lift to this graph.

If $F\notin I_g$, use $F$ as a proper cut on this graph, charged in §4, and stop for this $g$. If all coefficients in $U_3$ vanish modulo $g$, charge $g$ directly by the small order-two rule in §5. Otherwise, when $F\in I_g$, choose **one** irreducible factor $f$ of $F$ belonging to $I_g$. It has positive $U_3$-degree. Take a primitive representative in the original polynomial ring. Its caps are bounded by $B$ by additivity. Put $b_g$ equal to the least positive integer for which $\partial_{U_3}^{b_g}f\notin I_g$, which exists by the coefficient condition and characteristic. Write
$$
 e_g=\partial_{U_3}^{b_g-1} f,\qquad s_g=\partial_{U_3}^{b_g} f .
$$
In particular $e_g$ vanishes identically on the graph and $s_g$ generically nonzero on the graph. The witness subset where $s_g=0$ is charged as a proper cut in §4. On the others $e_g$ computes all Taylor functions as in mca-mixed-orders.md §4.

If $b_g\ge2$, the graph lies in $f=f_{U_3}=0$. These equations are coprime and we use the component count in §3. For $b_g=1$, collect all remaining witnesses assigned to this same $f$, across all their $g$. They are regular for $f$. Apply the quotient profile to **this $f$ alone**. Strictness for $f$ is unnecessary. Indeed with $\delta=\Delta(f)$ and $m_x=\nu_x(f)$ in the order-three chart, each marked set $J$ satisfies
$$
 \sum_{x\in J}m_x\le \delta+\gamma
$$
by the evaluated nonzero separant and $T f_{U_3}$ having order at least $m_x$ (mca-adaptive-contact.md §1).

Let $d=(h,v,w,l)$ be the four actual degrees of $f$. Write $N(C)$ for the number of scalar and jet monomials under caps $C$, zero if any cap is negative. If
$$
 \gamma\sum_{j\ge1}N(Q-jd)<4264064947494369788,
$$
there is an auxiliary $H_f$ within $Q$, vanishing at every collected witness, with $f\nmid H_f$ over $K$. To recall the argument of mca-quotient.md §2, at stage $j$ use caps $Q-jd$, strict cutoff $135A-j(\delta+\gamma)$, and local orders $(135-jm_x)_+$. Ask for local membership in the multiplication-by-$f$ images from stage $j+1$ with unrestricted site powers. Multiplication is injective on the truncated images by order additivity. Every solution vanishes on the collected witnesses by the displayed contact sum since the local multiples vanish at the witnesses and the remaining contact orders sum to at least the strict cutoff. If every solution is a multiple, division leaves at most the next source dimension plus $\gamma N(Q-(j+1)d)$ by primitivity and cutoff restoration. Explicitly, for global and total site dimensions $S_j,R_j$, the local preimage has dimension at least $S_j-R_j+R_{j+1}$, whereas division would bound it by $S_{j+1}+\gamma N(Q-(j+1)d)$. Summing cancels both source and local dimensions, yielding a contradiction. There are no monomials after step 15 since $l\ge1$.

| Lower bound on $d$ | Sum of populations | Surplus after debit |
|---|---:|---:|
| $(1351,1,3,1)$ | 20939739379 | 188142813735215057 |
| $(28,28,3,1)$ | 21487620180 | 81497767059173768 |
| $(3,3,9,1)$ | 20456363601 | 282231951943359299 |

Since $h\ge v$, $3v\ge w\ge3l$ and $l\ge1$, monotonicity gives such an $H_f$ unless $d\le C=(1350,27,8,2)$. Use §5 for those small factors. Otherwise if $H_f\notin I_g$ it gives a proper cut for §4. If $H_f\in I_g$ use §3.

## 3. When both equations vanish identically

In five variables the coprime pair $f,H_f$ cuts properly, and each retained $\overline\Gamma_g$ is a dimension-three irreducible component by equality of dimensions. The same holds for the polar pair $f,f_{U_3}$. At its generic point the intersection multiplicity is the positive length of the quotient of the ambient regular local ring by the pair. **No transversality of the pair is required.** After recording the multiplicity we may keep the reduced graph with coefficient one, including in the polar case. Work over $K$ throughout.

Use the six-variable toric chamber of mca-mixed-orders.md §5, whose caps are on $(c+t,t,I,\deg_{U_3}+2\deg_{U_4},\deg_{U_4})$ on monomials. For a four-cap tuple $T=(h,v,w,l)$ put
$$
 E(T)=(h,v,w,l,0),\quad J(T)=(h,v,w+1,l+1,1),\quad L(T)=(h-1,v-1,w-2,l,1).
$$
Define the normalized mixed product
$$
 \mathcal P(T,Y)=E(T)E(Y)J(T)L(T)^3.
$$
All caps used belong to the closed chamber $h\ge v\ge w\ge 3l$, $l\ge2\deg_{U_4}^{\max}$. Use the common fan from the interior body $L(B)$, also for bodies on chamber walls. All have half-integral vertices at worst. As in that note, square sections when doubling and cancel the multiplicity of at least two at each cut. We may discard components because remaining intersection classes are nef.

First cut by $F$ in class $E(B)$, retaining once each needed factor $f$ times the free $U_4$ line. On each such component use its **own** $H_f$ in class $E(Q)$, retaining distinct graph components times that line. For the polar account start anew from $F$, using the individual $f_{U_3}$ in class $E(B)$. Paying for $F$ twice avoids any compatibility requirement between the two cuts. At each stage use the closures of affine components, which are among the components of the section divisor by dimension. The retained multiplicities can only reduce the remaining upper bound when replaced by one.

On each retained graph times the line use $\mathcal D e_g$ with $\mathcal D=D_2+U_3\partial_{U_2}+U_4\partial_{U_3}$. This is proper since its coefficient of $U_4$ is $s_g$. It cuts the true fourth derivative on the unit open. It fits $J(B)$. As in mca-mixed-orders.md §§4–5, with $M_0=U_4$ set
$$
 M_{i+1}=(s_g\mathcal D-(\mathcal D^2e_g)\partial_{U_4})M_i-i M_i\mathcal D s_g .
$$
The derivatives of order $4+i$ are $M_i/s_g^i$ on that open, and the terminal numerators at $k,k+1,k+2$ fit $kL(B)$. This equality is on the smooth open of the reduced graph. Rank and persistence come from the strict $g$, independently of the chosen pair or any nilpotents in its intersection. More explicitly, the fixed-scalar tangent test of mca-fixed-scalar-tangents.md §§2–4 gives independent first two Taylor rows at the assigned witnesses, using $\Delta(g)<6600A<p$. Thus the first two terminal cuts are proper along the points counted. An invariant last curve contributes at most $n-A+1\le k$ labels, covered by its degree since $L(B)$ contains the coordinate segments. All this gives total charge at most
$$
 k^3[\mathcal P(B,Q)+\mathcal P(B,B)] .
$$

## 4. Proper restrictions and exceptions

Use the entry embedding of mca-quotient.md §4 with $q=w_0+1$, caps $(h_0,v_0,q,a_0+1)$ on the base coordinates through $U_2$, and $u=2kn/A$. Denote the three normalized volumes there by $d_2,d_1,d_0$. Here they are
$$
 (6692378597787583232,\ 2225947552236056,\ 295755943936).
$$
The exceptional count before proper removals is at most
$$
 E_0=\left\lceil4h_0+(d_2+d_1)(u^2+u+1)+d_0(u+1)\right\rceil
 =16629179141384583972401883359814899421.
$$
This includes singularities of the original squarefree order-two product.

For the proper restrictions, retain the $U_3$ line explicitly. Write $a,b$ for the hyperplane classes of the base embedding and this projective line. The base hypersurfaces $g=0$ have sum of degrees at most $d_2$ as components of one section. Above each, $D_2 g+U_3 S_g$ cuts the graph properly on the regular open, in class $a+b$. On that graph we have either

* just $F$ as a proper restriction, of bidegree at most $(1,8)$, or
* the proper $s_g$ of bidegree at most $(1,7)$ and possibly $H_f$ of bidegree at most $(1,15)$ when it too is proper.

All coefficients in $U_3$ of the product $s_g H_f$ fit the entry embedding.
The bounds on scalar-plus-jet degree, jet degree, index and exponent of
$U_2$ are at most $(11000,270,105,52)$ by adding those for $B$ and $Q$,
using $\lfloor34/2\rfloor+\lfloor71/2\rfloor=52$. Thus **one**
hyperplane in the base suffices even when both restrictions are required.
Take the product of the proper restrictions, padding as needed to
bidegree $(1,22)$ on the affine chart. This also covers the case of
$F$ alone. Each such product is nonzero on the integral graph.

For the terminal equations use $g$ on its regular graph. The three
orders $k,k+1,k+2$ all have bidegree at most $(k,k)$. This follows
from the [terminal degree calculation](mca-clipped-volume.md) §3.
In detail, start with $R=U_3$ and let $i$ be the number of steps of
the cleared recurrence. In the five gradings of that calculation the
caps are bounded by
$$
 (1,1,3,2,1)+i(h_0-1,v_0-1,w_0-1,a_0,1).
$$
This follows by the product rule for the separant, the total derivative
and the second derivative times the partial in $R$. For $i\le k-1$
the five bounds fit $k$ times the entry caps and the line degree
bound. Distribute the powers of $U_2$ as evenly as possible into
$k$ slots. An individual count $j$ then fits $a_0+1$ and
$\lfloor q/2\rfloor$. Each slot has room for $q-2j$ first jets since
$v_0>q$, and these capacities sum to at least the required number.
Fill the zeroth jets and scalars using the two total bounds and
distribute $R$ separately into the line slots. This establishes the
terminal section degrees without requiring all intermediate derivatives
to lie in a single entry section.

At an assigned point the common zero locus has dimension at most one by the rank of the first two rows on the **ambient graph**. Thus on any retained surface containing such a point some terminal equation cuts properly. On a resulting curve use another proper terminal equation if possible. If all vanish identically, the curve is a component of the smooth first-two-equation locus near a selected point. The same persistence proof as in §3 gives at most $k$ labels, paid by $k(a+b)$ since the Segre degree is at least one. This works with reduced supports even on multiple intersections, without asserting independence of restricted differentials on the surface.

For each base threefold times its line, the coefficient of $a^3 b$ in
$$
 (a+b)(a+22b) k^2(a+b)^2
$$
is $25k^2$ and the other terms integrate to zero. This gives a combined bound
$$
 R_0=25d_2 k^2=48223670014749507791732100641796915200.
$$
All bidegree inequalities may be homogenized by padding on the affine chart. Any divisors lost outside this chart or away from the retained open have nonnegative remaining nef degree.

## 5. Small factors and total price

When every coefficient of $F$ in $U_3$ vanishes modulo $g$, the product of those distinct $g$ divides any fixed nonzero coefficient. Hence the sum of their heights is at most 3500, with individual $v\le87,w\le34$. Use the small direct bound of mca-mixed-orders.md §4, giving multiplier $24\cdot 3500\cdot87\cdot36^2=9471168000$ in units of $k^3$.

For the $b_g=1$ case with $f$ bounded by $C$, use the original mixed proof with sections $g,f,\mathcal Df$ and the three terminal equations. For each $g$ with degrees $(h,v,w)$, put $Y_g=(\max(h,w),\max(v,w),w,0)$. This costs $k^3\mathcal P(C,Y_g)$. In particular $W_C=8=3\cdot2+2$ allows all the shifts in $J(C),L(C)$ even though some of the chamber inequalities are equalities. The body $L(C)$ contains the coordinate unit segments including $U_4$. As $h\ge v\ge w/2$ for order two, the sum of the $Y_g$ is bounded coordinatewise by
$$
 Y_*=(h_0+1507,v_0+1507,w_0,0)=(16451507,10499,3013,0).
$$
This sum uses only distinct $g$, each assigned once.

By the volume polynomial of mca-mixed-orders.md §5 the functions $\mathcal P(B,-)$ and $\mathcal P(C,-)$ are linear with rows
$$
 (5840420,278719232,1661058290,524900490),\qquad
 (10458,590058,6986390,1281602).
$$
One can also evaluate this by integrating first over $i+2j\le w$ and the scalar and zeroth jet. The resulting four-volume is
$$
 \tfrac{w^2}{4}(hv-v^2/2)-hw^3/8+7w^4/192.
$$
Replace $(h,v,w)$ by $(h-l-r,v-l-r,w-3l-4r)$, integrate over $0\le r\le b$, $0\le l\le B'-2r$ for last caps $(B',b)$, and take the sixfold finite difference of this ordinary six-volume. This gives the normalized mixed product without any remaining factorial.

| Term | Multiplier of $k^3$ |
|---|---:|
| Direct order two | 9471168000 |
| Polar $\mathcal P(B,B)$ | 105365228964 |
| Quotient $\mathcal P(B,Q)$ | 220617415396 |
| Small $\mathcal P(C,Y_*)$ | 199294872218 |

Adding the four charges to $E_0+R_0$ gives **147601200105420934907735822805138691805** labels. The BLS minimum budget is **154095187621958656428822154526901524485**, leaving **6493987516537721521086331721762832680**. This completes the written bound under the cited campaign inputs.

## 6. A strict-contact obstruction at the full ideal

Here is why strictness alone cannot force a nonzero restriction, or even a higher intersection length. Adapt the linear example in mca-fixed-scalar-tangents.md §6. Take $k$ grid sites with monic vanisher $C_0$ and one other site $x_0$. Use received line zero except $L_{x_0}(Z)=Z$. The zero message at label zero agrees everywhere. Mark $A$ sites including these $k+1$. This is a genuine nonjoint witness because a direction polynomial of degree below $k$ vanishing at the $k$ roots could not equal one at $x_0$.

For a formal jet $U$, using total differentiation, take
$$
 g=C_0^3(U/C_0)'',\qquad f=C_0^4(U/C_0)''',\qquad H=f+C_0 g .
$$
These are polynomial linear forms in the jets. Their highest coefficients are $C_0^2,C_0^3,C_0^3$ and at roots of $C_0$ their zeroth coefficients are $2(C_0')^2,-6(C_0')^3,-6(C_0')^3$. Thus all three are primitive and irreducible, and their separants at the witness are nonzero as elements of $K$. Their $\Delta$ values are $3k-1,4k-1,4k-1$ by the highest coefficients and the degree drops under differentiation.

At a root $x$ write $T=X-x$. In the order-$r$ backward chart the Taylor polynomial through order $r$ with the indicated jets at $X$ has value divisible by $T^{r+1}$ at $x$. Subtract this constant to get a polynomial divisible by the argument minus $x$. Its quotient by $C_0$ is regular near $x$, as are all derivatives through order $r$. Restoring the constant contributes a multiple of $T^{r+1}$ times a pole of order at most $r+1$ to those derivatives. Here the Taylor coefficients are frozen while differentiating in an independent argument, then evaluated at $X$. Consequently the contact orders of $g,f,H$ are at least $3,4,4$ on the $k$ roots. For $C_0g$ the order-three chart restricts to the order-two chart on lower jets and multiplication by $C_0$ adds one. All three strict inequalities follow.

Yet $f=C_0\mathcal D g-3C_0'g$, so **over $K$**
$$
 (f,H)=(g,\mathcal Dg)=I_g .
$$
The separant $C_0^2$ is already a unit. These two independent strict equations have restriction rank zero and local intersection length one at the graph prime. In fact the same holds for the restriction of the entire subspace of combinations of $f,H$ with bounded polynomial multipliers. The two linear forms can even occur as factors of interpolants within the indicated supports. Multiply each by $(X-x_0)^{64}U_0^{64}$, and similarly multiply $g$ by $(X-x_0)^{6600}U_0^{6600}$ for the primary. These products meet all site contacts, their cutoffs follow from $m(D+1)+(r+1)k-1<mA$ for the respective $(m,r)$, and the extra exponent caps are slack. This construction does **not** show that the full interpolation kernel lies in $I_g$ or that such a stack exceeds the sponsor budget. It rules out a proof using only strictness and pairwise coprimality to force proper restriction or excess multiplicity.

## Verification and limits

Run [the verifier](../../../scripts/probes/probe_mca_graph_components.py)
with `python3 -B scripts/probes/probe_mca_graph_components.py`.
It checks the two orders of interpolation, the quotient tests, the
product support in §4, the mixed intersections and the budget. The
result relies on the written geometric reductions. The exact first
failure for general smooth domains is still open.
