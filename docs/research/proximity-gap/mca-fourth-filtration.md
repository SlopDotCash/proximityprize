# A filtration of the cleared jet equations at quarter rate

At $n=2^{30}$, $k=2^{28}$, every injective grid over a prime
$p\ge P_{\rm BLS}$ and every positive interleaving width, the Grand
MCA test at tolerance $2^{-128}$ is safe through **587,796,824 errors**.
Thus any first failure is at least **587,796,825**, up **410,700**
from the [earlier quarter-rate bound](mca-quarter-minor.md).
This is a written proof with an exact arithmetic verifier.

## Why look at the fourth derivative?

At $A=485945000$ agreements, the difficult factor can be linear in
the third jet. Clearing its denominator makes the fourth derivative
a polynomial in just four coordinates. The usual estimate tracks how
much the degrees grow under further differentiation. That estimate
alone charges $35714(k+4)^4$ for one of the cases here, exceeding
the entire budget. But the fourth derivative is a sum of products
of a few specific polynomials. Assigning them weights $3,2,1,1$
gives restrictions which persist at every order.

We use these restrictions on products of terminal equations. The
actual four polynomials can be algebraically dependent. To bound the
dimension of the product space from above, we may vary their
coefficients independently. We then exhibit simple common zeros
where *many* Taylor coefficients must vanish. The saving is large
enough to dispense with any assumption that a new interpolation
equation cuts the prolonged graph properly. We still pay a fourth
power of $k$. A matching attack and the exact threshold remain open.

## 1. The regular chart

Use the projection, marked hits and strict factor assignment of [third-order interpolation](mca-third-quotient.md) §§1–2 and [the earlier quarter-rate proof](mca-quarter-minor.md) §2. Choose one message per bad scalar, keep the original nonjoint set and mark $A$ of its agreements. For each label the row combinations admitting a joint explanation on its original set form a proper subspace. At most $p$ such subspaces cannot cover the space of combinations, by counting nonzero vectors. Thus one scalar received pair works for all witnesses.

Write $D=k-1$, $\gamma=A-D$, $K=\mathbb F_p(X)$, $Z$ for the scalar and $U_j$ for ordinary jets. Use the additive maxima $(h,d,w)$ of total degree in $(Z,U)$, jet degree $t$ and index $I=\sum j\deg_{U_j}$, and $\delta=\max(\deg_X+Dt)$. At a site $x$ with received line $L_x$, use divided jets $Y_j=U_j/j!$ and
$$
 X=x+T,\quad Y_0=L_x(Z)+TV_0,\quad Y_j=V_{j-1}+TV_j\quad(j\ge1).
$$
Orders add because the chart is invertible after inverting $T$. Hits lift integrally using jets of the quotient by $X-x$. An assigned factor $g$ has $\delta<\sum_{x\in I_P}g_x$ where $I_P$ is the marked set and $g_x$ the chart order. Hence it vanishes identically on the chosen witness. On the regular chart the sum is at most $\delta+\gamma$ by the order of $Tg_{Y_3}$ and the nonzero evaluated separant.

Consider the surviving irreducible third-order factor of index four. It has the form
$$
 g=S U_3+F,\qquad S=S(X,Z,U_0,U_1),\qquad F=F(X,Z,U_0,U_1,U_2).
$$
On $S\ne0$ the free coordinates are $(Z,U_0,U_1,U_2)$. Put
$$
 D_0=\partial_X+U_1\partial_0+U_2\partial_1,\qquad
 E=D_0 S,\qquad B=\partial_2 F,
$$
where $\partial_j$ differentiates in $U_j$. The next jets are
$$
 U_3=-F/S,\qquad U_4=\frac{F(E+B)-S D_0F}{S^2}.
$$
The derivation on the chart is $D_0-(F/S)\partial_2$. At the selected witnesses the terminal equations of orders $k,k+1,k+2$ have rank three in the fixed-scalar directions, by [third-order interpolation](mca-third-quotient.md) §2. The primary below has $\delta<64A<p$. As there, after adding order $k+3$, each common curve through a witness contributes at most $n-A+1$ labels by persistence of $k$ hits and the original nonjointness. A constant scalar gives at most one. In applying the rank result take generic proper linear combinations of the four equations down to curves on the retained open. No component of dimension at least two through a selected point is contained in their common zero locus. On a curve use a proper cut if possible, otherwise use persistence. This uses the rank on the ambient chart before any proper restriction.

## 2. Four generators control the terminal equations

Fix caps $h\le a+1,d\le b+1$, with $a>b\ge 4$, and put $L=(a,b,2)$. Write $C(l)$ for the $K$-space of polynomials in the four free coordinates with the indicated three caps, zero if a cap is negative. The following table gives **fixed upper caps**, including when a polynomial is zero.

| Generator $G_i$ | Caps $c_i$ | Weight $\omega_i$ |
|---|---|---:|
| $S$ | $(a,b,1)$ | 3 |
| $F$ | $(a+1,b+1,4)$ | 2 |
| $E$ | $(a,b,2)$ | 1 |
| $B$ | $(a,b,2)$ | 1 |

For any tuple $G$ fitting these caps put
$$
 V_G(l,r)=\sum_{\omega\cdot u\ge r} G^u C(l-\textstyle\sum_i u_i c_i),\qquad u\in\mathbb N^4.
$$
The residual caps are important. We work with a span of specified products, without taking an intersection of an ideal with a degree cutoff. Multiplication adds the two sets of bounds.

Write $U_{3+j}=N_j/S^{j+1}$, so that $N_0=-F$, $N_1=F(E+B)-S D_0F$ and
$$
 N_{j+1}=(S D_0-F\partial_2)N_j-(j+1)E N_j .
$$
Then
$$
 N_j\in V_G(c_F+jL,2+j).
$$
Indeed $D_0$ on a residual coefficient increases its index by at most one while $\partial_2$ reduces its caps by $(1,1,2)$ on every nonzero term. Multiplying respectively by $S$ or $F$ therefore costs at most $L$. On a generator, $D_0 S=E$ loses two weight units, and $D_0$ on any other generator can forget its weight entirely, losing at most two. The extra $S$ gives three. For the second part, $\partial_2 S=0$, $\partial_2 F=B$ loses one and on $E,B$ we can forget the weight, again losing one. The extra $F$ gives two. When keeping $E$ or $B$ in these substitutions, its declared caps fit exactly the differentiated bounds. Multiplication by $E$ raises weight by one. The claim follows term by term, including differentiation of the $X$ coefficients.

In particular all four terminal numerators lie in
$$
 V=V_G((k+4)L,k-1)
$$
since $k-3\le j\le k$. This space gives a projective embedding on $S\ne0$ in the sense of an isomorphism onto a locally closed image. It contains $S^q$ times the constant and the four coordinates for $q=\lceil(k-1)/3\rceil$, so ratios recover all coordinates. It also contains $S^q Z^i$ through $i=(k+4-q)a\ge n-A+1$ at our profiles. A varying-scalar curve therefore has degree at least $n-A+1$ by projection to the rational normal curve. Consequently the degree of the image closure alone pays for the terminal count of §1, including common curves. We take closures over $K$, using generic choices there.

## 3. A uniform degree discount by varying the generators

Write $P(a,b,c)=3c^2(2ab-b^2-ac)+7c^4/8$, the normalized volume for four free coordinates (mca-hilbert-cuts.md §2). Suppose some tuple of four polynomials within the table has $z$ distinct transverse common zeros over an algebraic closure. Then **for the actual tuple** the cost is at most
$$
 \boxed{P(L)(k+4)^4-\frac z6(k-1)^4.} \tag{1}
$$

Here is the proof. The degree-$m$ Hilbert function of the image closure equals the dimension of the span of products of $m$ members of $V$. Evaluation on the dense open gives the same polynomial identities. The span is contained in $V_G(m(k+4)L,m(k-1))$. For each $m$ the dimension of this last space is the rank of a matrix with polynomial entries in the four sets of coefficients, by using the specified monomials of each residual space. It cannot exceed the rank for **independent generic** coefficients. We need no derivative identities on that generic tuple.

The generic tuple has at least $z$ distinct transverse common points. For example, perturb the displayed special tuple by a formal parameter times independent coefficient indeterminates. Its coefficients are algebraically independent over the original algebraically closed field. Each simple point lifts recursively over the power series ring by the invertible Jacobian, with distinct reductions. Work over a common extension field for these rank bounds. At each of these points the four generic polynomials are local parameters. All products in the generic space have zero coefficients on parameter monomials of weight $<m(k-1)$.

These conditions are independent on the full space $C(m(k+4)L)$ for large $m$. Choose fixed polynomials separating the $z$ points with evaluation vectors the standard basis. Multiply each by the generic generator monomial of exponent $u$ for every $\omega\cdot u<m(k-1)$. They fit since $c_i\le\omega_i L$ and even $5mL$ eventually contains all the separating polynomials. Ordered by increasing weight their expansions on the indicated monomials have identity diagonal blocks. This only requires the constant terms of the separators. Hence we subtract at least $z$ times the number of such monomials. The latter is $m^4(k-1)^4/(4!\cdot6)+O(m^3)$ by the volume of the weighted simplex. Taking leading coefficients proves (1). In particular this comparison requires no number of actual zeros of the special generators and no assumption of transverse intersection at a witness.

### A transverse configuration

Use a coefficient field with as many independent indeterminates as
needed. Take products as follows in the order $S,F,E,B$.

* Each has $a-b$ factors $Z-r$.
* Take $b-1,b-3,b-2,b-2$ factors respectively of the form
  $U_0-mZ-t$.
* For the positive-index part of $S$ take $U_1-s$. For the other
  three polynomials take $2,1,1$ factors respectively from
  $C(2,2,2)$. This last space includes $ZU_2$ and $U_0U_2$.
  Each product fits its declared caps.

All the factor coefficients are independently generic, with the
displayed monic terms fixed. In each product select one factor.
Consider all such selections with at most one $Z-r$ and at least
two positive-index factors. Write $r_+$ for the number of the
latter and $\epsilon$ for the indicator that $U_1-s$ was chosen.
Each selection gives at least
$$
 (2^{r_+-1}-1)2^{1-\epsilon}
$$
distinct simple points. The following specializations prove this.

* For $r_+=2$, the two other equations fix $Z,U_0$ by independent
  linear equations. Use $U_2=1$, and $U_1^2=1$ if the linear
  $U_1$ equation was absent.
* For $r_+=3$ the remaining linear equation can be specialized to
  set one of $Z,U_0$ equal to zero. With $x$ the other coordinate,
  use $U_2=x^2$, $xU_2=1$. Thus $x^3=1$. Use $U_1^2=1$ if needed.
* For $r_+=4$, write $x=Z$, $y=U_0$ and use
  $U_2=x^2$, $y^2=xU_2$, $yU_2=1$. This gives $x^7=1$,
  $y=x^{-2}$. The remaining equation sets $U_1=s$.

These substitutions involve only allowed monomials. Elimination
uses unit pivots at each solution, and the roots of unity are simple
in our characteristic. Choose all unselected constant terms to
avoid these finitely many points. Thus the Jacobian of the products
is invertible as well. The specializations can depend on the
selection. Indeed the same simple-point lifting argument as in §3
applied in the factor coefficients gives at least the stated number
for each selection over the algebraic closure of the **same**
generic coefficient field. Each solution still avoids every
unselected factor, so different selections give disjoint sets.
The resulting generic products now form a single exhibited tuple
for (1). In the last step of (1) we vary the full polynomials,
allowing coefficients beyond the product family.

Sum the displayed number over the selections, counting each choice
of a factor separately. For instance, the two positive factors in
$F$ give two choices whenever this generator supplies a positive
factor. Restricting to constant coefficients of $U_2$ in the
quadratics would miss the cubic and seventh-root configurations.

| $(a,b)$ | $z$ | $P(L)$ | Ceiling of (1) |
|---|---:|---:|---:|
| $(203,7)$ | 34444 | 28658 | 118993607186046333521547352477636658750 |
| $(198,8)$ | 38913 | 32510 | 135126940158088770794597219613693371563 |
| $(178,9)$ | 39639 | 33218 | 138174818642526027958449405026677925938 |
| $(191,9)$ | 42616 | 35714 | 148558547787649565403209446303651467500 |

## 4. Reaching the last factor at $A=485945000$

Use [the capped rank calculation](mca-capped-rank.md) §1 with $C=(H,V,W,L_3)$ bounding total degree including scalar, jet degree, index and third exponent. Here $N,J$ count monomials and sum their jet degrees and $R(m;C)$ is the enlarged local rank. Take $V=\lfloor(mA-1)/D\rfloor$. Uniform initial surplus is $mAN-DJ-nR$. For each strip $(x,y,z,r)$ subtract separately
$$
 \gamma\sum_{j\ge1} N\left(H-jx,\min\left(V-jy,\left\lfloor
 \frac{mA-1-jrD-(j-1)\gamma}{D}\right\rfloor\right),W-jz,L_3-j\right).
$$
Negative caps mean zero. The strip requires $(h,d,w,\delta)\ge(x,y,z,rD)$ on the current product. All strips here use the ordinary excess $\gamma$.

| Round | $m$ | $W$ | $L_3$ | $H$ | $V$ | Minimum net margin |
|---|---:|---:|---:|---:|---:|---:|
| Primary | 64 | 49 | 14 | 2180 | 115 | 219239422625368 |
| Large | 64 | 49 | 14 | 2800 | 115 | 498332814345593 |
| Huge | 64 | 49 | 14 | 2265 | 115 | 266355950604063 |
| Bridge | 70 | 54 | 14 | 2320 | 126 | 622169797776216 |
| Early | 119 | 96 | 26 | 3475 | 215 | 3036512624534632 |
| Middle | 1500 | 1170 | 345 | 140000 | 2715 | 128062201171310657749981 |
| Short | 48000 | 39296 | 10528 | 688000 | 86893 | 5609729663321260268612084170333 |
| Tall | 12000 | 9288 | 2722 | 16000000 | 21723 | 368823754290539093483926073043 |

The primary comparison produces a nonzero polynomial with contact at least $m$ at every site and $\delta<mA$. By additivity of chart orders and weighted degree, assign each witness to an irreducible factor whose contact on the marked set strictly exceeds its weighted degree. Root counting gives the identity on the witness. Retain the assignment throughout. Keep pure scalar and lower-order factors separate.

Apply [the earlier quarter-rate proof](mca-quarter-minor.md) §2 to the squarefree product of pending assigned third-order factors, or to the indicated singleton. In brief, at stage $j$ subtract $j$ times the product caps, require weighted degree below $mA-j(\delta+\gamma)$ and local orders at least $(m-jg_x)_+$ for product orders $g_x$. At regular witnesses the hit sum of $g_x$ is at most $\delta+\gamma$ by the separant, giving vanishing. If every solution is a multiple, divide by the primitive product. Orders and caps add, and tightening the new cutoff loses at most $\gamma$ per remaining monomial, giving the debit above. Eventual emptiness forces a nonmultiple. For the initial singleton and Bridge include singular assignments. At stage zero the nonmultiple already vanishes there. At positive stage multiply it by the product separant within the freed caps. Squarefreeness and degree below $p$ preserve every missed factor. If all assignments are singular, use the separant alone. Otherwise a regular strict factor gives $\delta\ge4D+3$. Remove one missed factor at a time and recompute.

* Before Bridge remove the unique factor of index $j\ge30$ if present. Its uniqueness follows from total index at most 49. Use Large at $30\le j\le39$ with $(10,10,30,10)$ and Huge above with $(14,14,40,14)$ by $h\ge d\ge\lceil j/3\rceil$.
* Bridge uses $(1791,1,3,4),(83,83,3,83),(9,9,27,9)$. The entry bound $g_0=(2180,115,49)$ drops to $g_1=(1790,82,26)$. Pay for all remaining singular assignments with the exit separant. Retain regular assignments only.
* Early uses $(706,1,3,4),(38,38,3,38),(5,5,13,5)$, giving $g_2=(705,37,12)$. Middle uses $(2,2,6,4)$, leaving index at most five, hence at most one factor. A surviving factor has third exponent one.
* Short uses $(225,9,3,9),(145,21,3,21),(225,4,4,4),(210,7,4,7),(205,8,4,8),(200,9,4,9),(193,10,4,10)$. Tall uses $(2,2,5,15/2),(10,10,4,13)$. These are alternatives on the last factor.

## 5. Signed comparisons on the last factor

Use ordinary evaluations in [the signed determinant test](mca-signed-minor.md) §§1–2 with $m=100000,H=100000000$. The following $V$ are chosen directly.

| $w$ | $d$ | $h$ | $\delta/D$ | $W$ | $L_3$ | $V$ | $i$ | $b$ |
|---:|---:|---:|---|---:|---:|---:|---:|---:|
| 4 | 10–12 | $d$–192 | $[\max(d,11),13]$ | 83500 | 23800 | 181760 | 4529 or 4400 | 6 |
| 5 | 2–7 | $d$–705 | $[\max(d,4),15/2]$ | 75000 | 22000 | 181100 | 4302 | 4 |

Use $i=4529$ for degrees ten and eleven and $i=4400$ for degree twelve. Take $\eta=\gamma$ on the first row and $\eta=\min(\gamma,(\delta-4D)/3)$ on the second by [the adaptive contact bound](mca-adaptive-contact.md) §3 for the single regular factor. With primes denoting $C-(h,d,w,1)$, hats omitting $V$, $B_0=N-N'$ and $q_g=(m+i(b-g))_+$, the tested expression is
$$
 B_0[(m+ib)A-i(\delta+\eta)]+N'\delta-D(J-J')
 -n\max_{g\ge0}\left[R(q_g;\widehat C)-R(q_g-g;\widehat{C'})\right].
$$
Both rows have $H-h_{\max}\ge\max(V,m+ib+W)$. At fixed $d,g$ this is separately affine in $h,\delta$ before the maximum, on each piece of the excess. Test every $d$, the two height endpoints and both degree endpoints, adding $\delta=D+3A$ when inside the second row. At its upper endpoint take the integer floor. Test $0\le g\le b+\lceil m/i\rceil$, after which both ranks vanish. The minimum margins divided by $mB_0$, rounded down, are **12785** and **87301**. Thus a proper section exists throughout. The second row ends immediately before Tall starts at $\lceil15D/2\rceil$. The first avoids relying on a degree-eleven comparison at smaller weighted degrees.

## 6. Degree accounting and coverage

Use the individual chains of [the earlier quarter-rate proof](mca-quarter-minor.md) §3. For triples before adding the two shifts set
$$
 J_*(l;g,u)=D_gD_uP_5(l+(0,0,2))/20,\quad
 216P_5(a,b,c)=360(2ab-b^2)c^3-330ac^4+85c^5 .
$$
Here $l$ bounds each factor, $g$ the sum of the actual triples and $u$ the auxiliary. The two Hilbert differences in [hilbert cuts](mca-hilbert-cuts.md) §2 take the first direction at the actual factor caps. Linearity and the three positive coefficients checked in the verifier allow summation and enlargement. The section is proper on each charged factor. The chain uses derivatives of that factor alone and its original strict assignment.

More precisely the first sections include singular assignments. On each threefold component remove the boundary of the first generically nonzero active derivative in the chain, and of one generically nonzero minimum-order jet partial of the assigned factor. On the remaining open apply [higher variations](mca-higher-variation.md) §§1–2 with one factor. The next-derivative graph costs at most four times the degree in the Segre embedding and the three remaining cuts cost $k^3$, with fixed-scalar rank taken before restriction and persistence on common curves. The two removed boundaries cost $2B_2$ times the degree by the lower-dimensional descent. Later, regular sections need only the $4k^3$ multiplier. All individual bases satisfy $7l_1<k$ and $kl_1\ge n-A+1$. Two shifts fit the indicated embedding. Products of base sections in the recurrence avoid any integer decomposition assumption on these mixed bodies.

Put $\theta=kn/A$, $B_1=2\theta+1$, $B_2=3\theta^2+B_1$. For lower orders use $(a,b,c)=(2180,115,54)$, rounding index $49+2$ up to a multiple of six for the original descent. Set $P_0=2ab-b^2$, $P_1=3c(P_0-ac)+c^3$. The lower charge is
$$
 E_0=\lceil24a+P(a,b,c)(4k^3+2B_2)+P_1B_2+P_0B_1\rceil .
$$
There are at most sixteen third-order chains by index, leaving ample room for scalar roots of lower chains and scalar factors. For $u_R=(H,V,W)$ in the table and first, early and middle degrees $F_*,E_*,M_*$ the prefix costs
$$
 E_0+\lceil(4k^3+2B_2)F_*\rceil+\lceil4k^3(E_*+M_*)\rceil .
$$

**Ordinary accounting.** Use $F_*=J_*(g_0;g_0,(2800,126,54))$, bounding both initial profiles, Bridge and the exit separant. Each factor receives at most one such first section. Use $E_*=J_*(g_1;g_1,u_{\rm Early})$, $M_*=J_*(g_2;g_2,u_{\rm Middle})$.

**Reserved accounting.** When the survivor has $(h,d,w)\ge(180,10,4)$ with $d=10,w=4$, reserve $(180,10,4)$ throughout. Put $j=0$ if there was no large singleton, otherwise $30\le j\le45$. Pay first for the exit separant, including the survivor's own singular assignments, with $J_*(e;e,e-(1,1,3))$ for $e=(1790,82,\min(26,49-j))$. If $j>0$ add $J_*(t;t,u_R)$ for $t=(2000,105,j)$ and the applicable Large or Huge row. For $j\le42$ subtract the reservation from $g_0,g_1,g_2$ and cap each remaining index by $45-j$, giving $x,y,z$. Add $J_*((x_1,x_2,\min(x_3,29));x,u_{\rm Bridge})$ to the first charge. Take $E_*=J_*(y;y,u_{\rm Early})$, $M_*=J_*(z;z,u_{\rm Middle})$. For $j>42$ omit these three terms since no further discarded order-three factor fits. This accounting follows from additivity because the survivor was present in every round. It changes no selections made earlier.

For Short and Tall use $\lceil4k^3J_*(g_2;g_2,u_R)\rceil$. For signed sections use that formula with the signed auxiliary and replace both $g_2$ by $(192,12,4)$ and $(705,8,5)$ respectively. The four charges are each below $70\cdot10^{36}$. Only one alternative is needed.

For $3\le w\le5$, $\lceil w/3\rceil\le d\le37$, $d\le h\le705$, union the applicable Short, Tall and signed intervals starting at $\max(4,d)D$ through $64A-1$. If any gap remains, charge the entire factor directly. Of 74,847 triples none at index five need this. At index four and $d=8,9,10$ use (1), respectively with $(203,7),(198,8)$ and either $(178,9)$ or $(191,9)$ according to the reservation. The heights fit by Short and the degree range by Tall and the signed tests. There are 197, 191, 170 and 13 such triples in the four groups. The remaining 12,380 direct cases use [higher variations](mca-higher-variation.md) (4), namely $P(\max(h-1,3,\lceil(n-A+1)/k\rceil),\max(d-1,2),w-2)(k+4)^4$.

| Case | Prefix | Largest final charge | Slack |
|---|---:|---:|---:|
| Ordinary | 10814421194467878444479616159335349052 | 141800986621475947193275377648956780000 | 1479779806014830791067160718609395433 |
| Reserved | 4843139376621359993414631287956065106 | 148558547787649565403209446303651467500 | 693500457687731032198076935293991879 |

The ordinary maximum occurs at $(705,8,3)$. The reserved prefix is largest at $j=0$, and the final bound covers all thirteen heights 180 through 192. The worst total is **153401687164270925396624077591607532606**, below $\lfloor P_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$. This proves the stated sufficient bound using the written inputs.

## 7. Reproduction

Run the [verifier](../../../scripts/probes/probe_mca_fourth_filtration.py)
from the repository root.

```sh
python3 -B scripts/probes/probe_mca_fourth_filtration.py
```

It checks the primary and strip inequalities, all signed orders and
corners, the positive mixed-degree coefficients, the factor selections
in §3 and the complete coverage and price comparison. It also checks
the local ranks for $m\le70$ by direct summation. The interpolation,
Hilbert degree and simple-point arguments remain written proofs.
