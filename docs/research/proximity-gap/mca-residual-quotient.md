# Removing one solution graph in half-rate Grand MCA

Let $1\le k\le n/2$ and take **any injective grid over a prime field** and any positive interleaving width. Set
$$
 s=14049/20000=0.70245,\quad A=\lceil sn\rceil,\quad R=1/2,\quad D=k-1 .
$$
For one received pair let $M$ be the number of distinct [bad labels](grand-challenge-theory.md) at $A$ agreements. Then
$$
                         M<2^{35}n .
$$
In characteristic $p>2^{34}n$, including extension fields, we obtain the more precise bound
$$
 M\le\min\{727192105227600+261302 n,\quad561600 n^2+25000000 n\}.   \tag{1}
$$
At $n=2^{30}$ this gives $M\le1007762991322448<2^{50}$. Thus at tolerance $2^{-128}$ and $p\ge2^{178}$ any first failure is at least **319,491,880**. These counts are written results with exact arithmetic checks. They leave the first failure open. The [larger BLS budget](full-prize-review.md) permits stronger safety conclusions.

## 1. Why remove a graph?

The [earlier linear estimate](linear-mca-occupancy.md) uses a distribution on witnesses to control how often pairs share a site. Such a distribution is difficult to exploit when many labels move together. Here each individual polynomial witness supplies a second intersection bound. The key operation takes place after fixing one label. The differential equation becomes a polynomial vanishing on the graph of the chosen message, so we can divide that graph out. This lowers the degree available to the remaining intersections. A missed site keeps its entire local intersection cost. A hit gets a discount controlled by the common tangent cone. Comparing the two budgets gives a **lower** bound on a weighted count of hits for every single witness.

This sign is useful. The usual derivative estimate gives an upper bound on the cost at hits and motivates lowering the interpolation order at expensive sites. The new inequality sometimes allows us to *increase* that order. Section 5 uses both signs in different ranges. In particular the linear-in-derivative factor of weighted degree near three can have a difficult mixture of orders four and five. The two global budgets control their relative frequency well enough to select an auxiliary equation. There is no sampling of pairs, estimate of shared supports, or transfer from a fixed-centre list. The argument builds on [plane contact](linear-contact-quotient.md), [joint caps](sponsor-mca-interpolation-progress.md) and [the quartic discriminant calculation](half-list-cubic-primary.md). The residual intersection and how it enters the comparison are the new steps here. No priority claim is needed.

## 2. The common interpolation test

Choose one polynomial per label, working with any finite selection. Project all coordinates with one linear combination over an infinite algebraically closed extension $K$. For each original nonjoint support the combinations admitting a joint explanation form a proper linear subspace. It is proper by coordinate projection and descent of linear solvability under field extension. Avoid their finite union. We now have distinct constants $z_i$ and polynomials $P_i(X)$ of degree $\le D$. Write $L_x(Z)=u_x+Zv_x$ and $H_{ix}=1$ if $P_i(x)=L_x(z_i)$, zero otherwise. The full hit set still contains the nonjoint support. Throughout, $\mathbb E$ denotes the uniform site mean. In particular $\mathbb E H_{ix}\ge s$.

When $D=0$, or for a subfamily of constant messages, each witness needs at least $A-1$ pairs of sites with distinct received affine functions. Otherwise all its hit functions coincide, or a partition into at least two nonempty parts would have fewer than $A-1$ cross pairs. Coincidence on the full support contradicts nonjointness. Each such pair determines at most one label. This costs $\binom n2/(A-1)\le 2n$. Assume $D\ge1$ below.

Give $(X,Z,Y,V)$ weights $(1/n,0,R,R)$, where $V=P'$. Write $B$ for a joint degree cap in $(Z,Y,V)$, $h$ for a cap on the exponent of $V$. Use strict weight below $W$. With $a_l=\min(l,h)$ define
$$
 S_B(W,h)=\sum_{l=0}^B(B+1-l)(1+a_l)(W-Rl)_+ ,
$$
$$
 C_B(q,h)=\sum_{l=0}^B(B+1-l)\sum_{i=0}^{a_l}(q-l+a_l-2i)_+ .
$$
Allow $C=0$ at nonpositive orders. The source count replaces each $(W-Rl)_+$ by $\lceil n(W-Rl)_+\rceil$. At a site centre $T=X-x$, $U=Y-L_x(Z)$, use the chart $U=Tz,\ V=z+Tz_1$ with independent $z,z_1$. Translation preserves the caps in both directions. In jet degree $l$ the triangular basis
$$
 U^{l-a_l}(U-TV)^i V^{a_l-i},\qquad 0\le i\le a_l
$$
has leading terms $(-1)^i T^{l-a_l+2i} z^{l-i}z_1^i$. Their $z,z_1$ monomials are distinct. Shifting by powers of $T$ and using all $B+1-l$ scalar powers gives exactly $C_B(q,h)$ dimensions for the local image modulo $T^q$ with unrestricted site degree. At an actual hit take $z=(P_i(X)-L_x(z_i))/T$, $z_1=z'$.

For an irreducible $g\in K[X,Z,Y,V]$ of derivative degree $v>0$, joint degree $j$, weight $w$ and chart order $o_x$ over $K(Z)$, put
$$
 F(W,w)=S_B(W,h)-S_{B-j}(W-w,h-v),\qquad
 G(q,o)=C_B(q,h)-C_{B-j}(q-o,h-v).
$$
A sufficient comparison for a proper auxiliary equation is
$$
                    F(W,w)>\mathbb E G(q_x,o_x).                  \tag{2}
$$
Here $W$ must be at most $\mathbb E q_x H_{ix}$ for each selected witness on $g$. At each site require the source image to equal $g$ times a multiplier in the smaller image modulo $T^{q_x}$. This map on multipliers is well defined and injective by order additivity in the chart. The products fit both caps. Hence the codimension cost is at most the local difference $G$. A global multiple has exactly the smaller multiplier caps by degree additivity. Ceiling errors in the source difference are favourable. Shift each smaller jet monomial by the jet exponents of a term of $g$ of weight $w$. The paired larger layer has the same ceiling correction since the shift of site degree is integral, and at least as many scalar powers since the jet shift is at most $j$. Thus (2) gives a $Q$ outside $(g)$. Its evaluation has degree below $nW$ with at least $nW$ zeros counted with multiplicity, hence vanishes identically.

By primitivity and Gauss' lemma $\operatorname{Res}_V(g,Q)$ is nonzero. It vanishes on each captured $(z_i,P_i(X))$, including at degree drops, by the Sylvester identity. Its value and joint degree caps are
$$
 d'=v\lfloor2W\rfloor+(b-v)h,\qquad j'=vB+(j-v)h,\qquad b=\lfloor2w\rfloor .       \tag{3}
$$
Indeed if $\deg_V Q=h'$ each Sylvester term contains $v$ coefficients of $Q$ and $h'$ of $g$ with index sum $vh'$. Subtract that sum in each degree estimate.

## 3. Two primary equations

Use $W=rs$ and order $r$ at every site. Before factoring, the source minus all local conditions, divided by $n$, is at least the last column.

| $r$ | $h$ | $B$ | maximum jet degree | $S_B(rs,h)-C_B(r,h)$ |
|---:|---:|---:|---:|---:|
| 16 | 3 | 2200 | 22 | $210686/625$ |
| 22 | 7 | 200 | 30 | $175921/2500$ |

Both equations exist and vanish on all rows. Factor the second equation. Its derivative-independent product gives one plane equation. Each positive-order irreducible not dividing the first gives another by a resultant with the first equation. There are at most seven of these. All have caps $(d,j)\le(250,16000)$ by the Sylvester count. We are left with at most three positive-order factors dividing both. Assign the remaining rows to them. Each has $j\le200,\ w<16s,\ b\le22,\ v\le3$. Its chart order satisfies $o\le b+v$. Indeed some translated homogeneous part of degree $l\le b$ is nonzero modulo $T$ before chart substitution by primitivity. In the triangular basis its order is at most $l+v$, and the distinct leading monomials preclude cancellation.

Delete rows killing $g_V$ by its nonzero resultant with $g$. Then
$$
             \mathbb E (o-1)_+ H_{ix}\le w-R .                      \tag{4}
$$
Differentiation in $z_1$ gives $Tg_V$ in the chart, and the evaluated nonzero separant has degree at most $n(w-R)$. All lower-order identities specialize polynomially. When $v=1$, write $g=A_0+B_0 V$. The special case $g=V$ up to a unit costs only constant messages since $p>n$. For $a=\deg_Y B_0\le3$ remove evaluations killing any nonzero $Y$ derivative of $B_0$, including order zero. For $a=4$ we need at most the third derivative. These deletions and the separant use at most five equations per group with the same small caps $(250,16000)$.

For linear equations also keep $A_0,B_0$ nonzero and coprime after specialization of $Z$. Exclude zeros of a nonzero coefficient of each, and of one nonzero coefficient of each of their two resultants in $X$ and $Y$ when the sum of degrees is positive. Over the generic field these resultants are nonzero by coprimality. The specialized identities prevent a common factor of positive degree in either variable. This costs at most
$$
 200(2+2b-1+(2w-R)n)\le200(46+23n)
$$
labels per group, by the sums of the relevant degrees. This precaution also covers common vertical factors.

## 4. The residual inequality

Suppose $v=1$. Let $m$ be the minimum ordinary order of $A_0,B_0$ at $(T,U)=(0,0)$ over $K(Z)$. Write $A_m,B_m$ for their homogeneous terms at degree $m$. If $TA_m+UB_m=0$, set $e=1$ and call the site radial. Then $A_m=-UC,\ B_m=TC$ with $C$ homogeneous of degree $m-1$, $m\ge1$. Otherwise put $e=0$. Substitution in the chart gives
$$
                         o=m+e,\quad I=o^2-e(o+1).
$$
In the radial case the coefficient of $z_1$ at order $m+1$ is nonzero. All lower vanishing conditions and the relation between leading terms survive specialization, including when the specialized leading terms vanish.

For two nonzero coprime plane polynomials in $X,Y$ of respective weights $u,v'$ and value degrees $d,f$, the sum of local intersection lengths at the selected points divided by $n$ is at most $fu+dv'-dfR$. This follows by summing indices in the $Y$ resultant. Its order over the local ring of the site line bounds the local length even at degree drops. Indeed the order is the length of the Sylvester cokernel, which maps onto the local intersection algebra. Modulo $X-x$ at least one polynomial is nonzero by coprimality, so powers below $d+f$ span, and Nakayama's lemma lifts the spanning property. When $d=f=0$ there is no common point. Increasing degrees to the available caps preserves this upper bound.

For a retained row specialize the coefficients to $A_i,B_i$ and set
$$
                 D_i(X,Y)=\frac{A_i+B_iP_i'}{Y-P_i}.
$$
Monic division is exact. If $D_i=0$, coprimality forces $B_i$ to be a unit, so the generic order $o$ is zero everywhere. Otherwise $D_i,B_i$ are coprime, both weights are at most $w-R$ and both value degrees are at most $b-1$.

**Local calculation.** Two orders at least $a',b'$ give intersection length at least $a'b'$. Reduce modulo $(T,U)^{a'+b'}$ and subtract the two multiplier dimensions below $b',a'$. For $A_i,B_i$ this gives $m^2$. At a radial site, the map from those multipliers modulo $(T,U)^{2m}$ has a kernel containing all $(TH,UH)$ with $H$ homogeneous of degree $m-2$. This adds $m-1$ dimensions, zero when $m=1$. Thus the original charge is at least $I$.

At a miss, $Y-P_i$ is locally invertible, so the residual ideal equals the original ideal. At a hit the initial part of $Y-P_i$ is $U-P_i'(x)T$. Hence $D_i$ has order at least $m-1$. For $e=0$ the residual charge is at least $m(m-1)$, with the case $m=0$ immediate. For $e=1$ the degree-$m$ numerator is $-(U-P_i'(x)T)C_i$. The degree-$(m-1)$ term of $D_i$ is therefore $-C_i$. Replacing $B_i$ by $B_i+TD_i$ raises its guaranteed order to $m+1$. The residual charge is at least $(m-1)(m+1)=I-m$.

Consequently, for **each** retained row,
$$
 \mathbb E I\le (2b-1)w-b^2R,\qquad
 \mathbb E[I-mH_{ix}]\le R_b(w):=2(b-1)w-(b^2-1)R .                 \tag{5}
$$
We always use the full hit set. The first inequality also follows over $K(Z)$. The second requires a polynomial trajectory.

The discount applies to the lower bound $I$. Replacing it by the actual intersection length is false. At the origin take $A_0=-U^2+U^6,\ B_0=TU+T^3,\ P=0$. The local ideals reduce to $(U^2,TU+T^3)$ and $(U,TU+T^3)$, of lengths six and three. The predicted lower bound using the actual length would be $6-2=4$. The proved estimate gives $5-2=3$.

## 5. Choosing the local orders

In all comparisons $B=300000000$. The surplus in (2) is affine in $j$ throughout the active layers. We check both $j=0,200$. The function $F(W,w)$ is nondecreasing in each argument for $w\ge vR,\ j\ge v$. For the claim in $W$ pair the smaller layers by multiplying by $V^v$. This explains why the mesh tests below are full interval bounds. When using the artificial endpoint $j=0$, we apply monotonicity at the actual $j$ first, then use affinity to verify the two endpoint inequalities at the lowered arguments.

### Degree six in the weight calculation

Take $b=6$, i.e. $3\le w<7/2$, and put
$$
 r=19078,\quad t=262,\quad h=10120,\quad q_x=r+t m_x,
 \quad W=rs+t\max(0,\mathbb E I-10w+17.5).
$$
By (5) every row has enough weighted hits. Also $rs\le W\le rs+3t$. Put $W_0=rs+5t/2$ and $C_e(o)=G(r+t(o-e),o)$. Let $U_*=(C_1(5)-C_1(4))/8$. For $0\le o\le7$ and both flags, with $e=1$ allowed only for $o\ge2$, the verifier checks
$$
                    C_e(o)\le C_1(4)+U_*(I-11).
$$
Let $N_B(w,h)$ count the jet and scalar monomials with $Rl<w$, each jet layer counted with multiplicity $(1+\min(l,h))(B+1-l)$. Define
$$
 K_*=N_B(W_0,h)-N_{B-j}(W_0-3,h-1),\quad
 N_*=N_{B-j}(rs-7/2,h-1),\quad E_*=6h(6t+2)3t .
$$
Then
$$
 F(W,w)\ge F(W_0,3)+K_*(W-W_0)+N_*(w-3)-E_* .                     \tag{6}
$$
Indeed increasing $w$ from three gives the $N_*$ term by integrating the lower slope. For fixed $w=3$ the slope in $W$ changes only at half integers. At a knot in this range the negative jump from the subtracted layer exceeds the positive one by at most $6h$, since both derivative caps bind and the layers are six apart. Integrating in either direction from $W_0$, at most $6t+2$ such jumps matter over distance at most $3t$. This proves (6) even at the artificially weakened joint cap $j=0$.

The remaining arithmetic checks are
$$
 U_*>t K_*>0,\qquad N_*>11 U_*-tK_*,
 \qquad F(W_0,3)-E_*>C_1(4)+4U_* .
$$
Write $x=\mathbb E I-15$, $u=w-3$. We have $x\le11u$ and $W-W_0\ge t(x-10u)$. Hence
$$
 K_*(W-W_0)+N_*u-U_*x\ge(N_*+tK_*-11U_*)u\ge0.
$$
This gives (2). At the reference point the smaller strict surplus, after the loss in (6), is $1157653279845307/2000$.

### Quadratic and cubic dependence on the derivative

For $v=2,3$ take
$$
 q_x=(2000-t(o_x-1)_+)_+,\quad W=2000s-t(w-R).
$$
Equation (4) gives enough hits. The table lists successive intervals of $2w$ and the $(h,t)$ used on them.

| $v$ | Endpoints in order | Consecutive pairs $(h,t)$ |
|---|---|---|
| 2 | 2, 3, 4, 5, 6, 8, 10, 14, 19, 23 | (250,115), (250,110), (250,105), (250,100), (250,90), (350,100), (500,90), (500,70), (500,60) |
| 3 | 3, 10, 17, 23 | (250,70), (250,55), (500,55) |

On each subinterval $[l,u]$ of width $1/1024$ in $w$ we verify
$F(2000s-t(u-R),l)>\max_{0\le o\le25}G((2000-t(o-1)_+)_+,o)$.
This covers $w\le16s$.

### Small linear factors

For $v=1$ set $\phi_l(o)=\max(o-1-l,\mathbf1_{o>l})$. The coefficient of $U^l$ in the translated $B_0$ has order at least $\phi_l(o)$. Indeed for a radial point its initial term at total order $o-1$ has a factor $T$, and otherwise the ordinary order is $o$. For $0\le l\le a=\deg_Y B_0$ the $l$th derivative at a hit has at least this order. The entire coefficient polynomial has site content of order at least $\phi_a(o)$. Thus for a fixed retained row, writing $x$ temporarily for its hit indicator,
$$
 Z_l=\max(\phi_a(o),x\phi_l(o)),\qquad
                   \mathbb E Z_l\le w-(l+1)R .
$$
We use these estimates only for the derivatives whose identically zero evaluations were removed in §3.

Here and in the remaining uniform tests use $r=q_x=2000,\ W=rs$. Given an affine upper bound $\mu(w)$ on $\mathbb E o$, check
$$
 F(rs,w)>G(r,0)+[G(r,1)-G(r,0)]\mu(w).                             \tag{7}
$$
The chord majorizes $G(r,o)$ on integer orders by convexity of $C$ in its cutoff. The increment is positive. The left side of (7) is concave in $w$, so both endpoints suffice.

For $1\le b\le5$ and $0\le a\le\min(3,b-1)$ choose an expression $E$ from this ordered list according to the table.
$$
 2 Z_a,\quad (1-x)+Z_{a-1}+Z_a,\quad a(1-x)+Z_0,\quad
 \frac{2(1-x)+I-mx+2(Z_0+Z_a)}9 .
$$
Refer to the expressions in order by D, E, F, G in the table. Add the maximum of $o-E$ over $0\le o\le b+1$, the two allowable flags and $x=0,1$ to the corresponding upper bound for $\mathbb E E$ obtained by (5) and $\mathbb E(1-x)\le1-s$. This gives $\mu$.

| Cases | $h$ | Expressions on equal subdivisions of $[b/2,(b+1)/2]$ |
|---|---:|---|
| $a=0,\ b=1,2$ | $100(b+1)$ | D |
| $b=2,3,\ a\ge1$ | 300 | E |
| $b=4,\ a=2$ | 400 | E, F |
| $b=4,\ a=3$ | 400 | E, E, E, G |
| $b=5,\ a=3$ | 500 | G |
| All other cases with $a\le3$ | 300 if $b<5$, else 500 | F |

For $7\le b\le22$ there is no need to split by $a$. Use $h=1100$, $l=\lfloor0.68b+1/2\rfloor$, and $2lo\le I+1+l(l+1)$ by integrality. This yields (7) directly from (5).

### The quartic denominator at $b=5$

Here $a=4$. First suppose $B_0$ is squarefree in $Y$ over $K(Z,X)$. Its discriminant gives
$$
 d(0),\ldots,d(6)=0,0,1,3,7,12,18,\qquad \mathbb E d(o)\le 6w-9 .
$$
The discriminant is translation invariant, of coefficient degree six and index sum twelve. Its normalized degree in $X$ is at most $6(w-R)-12R$. At each site every monomial has order at least $d(o)$ by the $\phi_l$ estimates. The verifier expands the Sylvester determinant, cancels the leading coefficient and checks all 16 monomials.

On $2.7\le w\le3$ take $h=600$ in (7) and $\mu=4+(6w-16)/5$, by $5(o-4)\le d(o)-7$. Near the lower endpoint $w=2.5$ a uniform charge leaves an insufficient margin. On $[2.5,2.7]$ use
$$
 q_x=20000-600\phi_3(o_x),\qquad W=20000s-600(w-2),\qquad h=5800 .
$$
The third derivative of the denominator pays the subtraction on each row. Put $C_o=G(q(o),o)$, $u_*=(C_4-C_3)/4>0$ and $a_*=\max_o(C_o-u_*d(o))$. Over each interval $[l,u]$ of width $1/1000$ check $F(20000s-600(u-2),l)>a_*+u_*(6u-9)$.

Now write the denominator as content in $X$ times a primitive part over $K(Z)$. Write $c$ for the local order of this content, $\bar c=\mathbb E c\le w-5R$. Use the flag $f=1$ if $c=0,\ o\ge3$, or $o\ge c+4$, and $f=0$ otherwise. At a flagged point the primitive specialization has multiplicity at least three at the received line. This follows from $\phi_l$ if $c=0$, and otherwise from $m-c\ge3$. Primitivity ensures the specialization is nonzero.

* If the primitive part is the square of an irreducible quadratic, any radial site off the content has $o=3$. Indeed the initial quadratic-factor form must be divisible by $T$. Its ordinary order is at most two by primitivity. If the order were two, the coefficient of $U^2$ would be nonzero in the initial form, contradicting that divisibility. Thus the factor has order one, the denominator has order two, and radiality gives $o=3$. At a radial point the two initial coefficient forms of $g$ are both nonzero. Consequently $11o\le28+9c+I$ in all cases. Use $\mu=(28+9(w-5R)+9w-25R)/11$.
* Otherwise a repeated factor includes a primitive linear factor $L$ of weight $u$ with $2u+\bar c+2R\le w-R$. At every flagged point $L$ vanishes, since the complementary factor after removing $L^2$ has degree two. Its root is regular there by primitivity. Evaluate $A_0$ at this rational root, clearing the denominator to exponent five. This gives a nonzero polynomial by coprimality. It has normalized degree at most $w+5(u-R)$ and at a flag has order at least $o$. Indeed $B_0$ vanishes along the root and the chart applies to its expansion at the site. Thus $\mathbb E[(5/2)c+of]\le w+(5/2)(w-5R)$. Use $o\le8/3+c/2+((5/2)c+of)/3$.

The displayed pointwise inequalities follow by checking $0\le o\le6$ and $\phi_4(o)\le c\le\max(1,o)$, larger content orders being immediate. In both cases use (7) with $h=1000$.

## 6. Counting labels

[The surface bound, equation (5)](mca-surface-rows.md#6-full-column-rank-at-the-four-bls-test-points) prices one nonzero plane equation of caps $(d,j)$ at
$$
                  P(d,j)=10(d-1)j+dn
$$
for $2\le d\le80000$, since $n/(A-D)<5$ and $4d(d-1)D<2^{34}n$. From (3), the final linear equations cost at most $P(80000,303000000)$ per group, and the quadratic and cubic cases at most $P(20000,901000000)$. Here the caps in the former include $W\le19078s+3\cdot262$ at degree six. We overcount all the earlier equations by 30 copies of $P(250,16000)$, and add $3\cdot200(46+23n)+2n$ for specialization and constant rows. With the maximum final price times three this gives the affine term of (1).

The [elementary plane count](linear-mca-occupancy.md#1-counting-witnesses-on-curves) gives a separate proof with price $(6d+1)jn$ instead. This yields $M\le436321629521402n<2^{49}n$ under $p>\max(n,80000)$, and the same linear inequality by the trivial count for all remaining prime fields admitting the grid. It uses no surface geometry.

For short lengths use the second primary alone with [the shortened Taylor count, §§2–4](sponsor-mca-interpolation-progress.md). Embed by monomials of scalar degree at most 200, jet degree at most 30 and derivative degree at most eight. Products lie in the corresponding dilates, hence the embedding degree is at most six times the volume, $d_*=3\cdot200\cdot8(60-8)=249600$. For the squarefree product of positive-order factors the separant, its product with $V$, and $\partial_X G+V\partial_Y G$ fit this embedding because the original derivative cap is seven. Downward closure permits the same recurrence for all higher derivatives. With $\theta=2kn/A$ and $T_*=\max(n-A+1,\theta)$, both are at most $3n/2$. The regular surface costs at most $9d_* n^2/4$. The proper separant cut has dimension at most one and degree at most $d_*$. At most 30 subsequent regular stages there cost $2nd_*$ each. The order-zero part costs at most $2nd_*$ on the regular locus and at most $30d_*$ on its singular part. Allow 600 labels for pure scalar and terminal equations. This gives the second term in (1).

For $n\le40000$ use the quadratic bound, and for greater lengths use the affine bound. Both give $M<2^{35}n$ in their respective ranges. At smaller prime fields $p\le2^{34}n$ the trivial count $M\le p$ suffices.

## 7. Reproduction

~~~sh
python3 -B scripts/probes/probe_mca_residual_quotient.py
python3 -B scripts/probes/probe_mca_residual_checks.py
./scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaResidualQuotient.lean
~~~

The [first computation](../../../scripts/probes/probe_mca_residual_quotient.py) uses Newton summation of the local count and first moment. The [second](../../../scripts/probes/probe_mca_residual_checks.py) replays each comparison with direct sums over homogeneous layers and tests local intersection lengths by exact elimination. It also checks every half-step in (6). [Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaResidualQuotient.lean) proves the per-row summation, the combination of the two degree-six inequalities, and the budget implications. The polynomial and geometric arguments and the full interval verification remain outside Lean.
