# Clipping the combined index of the top two jets at quarter rate

A written Grand MCA comparison on every injective grid of length $n=2^{30}$, dimension $k=2^{28}$, over a prime field of order at least the BLS scalar prime, for every positive width at tolerance $2^{-128}$, gives
$$
 A=485643202,\qquad n-A=588098622,\qquad
 \boxed{e^*_{\rm MCA}\ge588098623}.
$$
This improves the [previous quarter-rate bound](mca-quarter-cleared.md) by **10,298 errors**. The idea is to limit the combined contribution of the second and third jets. Even if each jet separately attains its largest exponent in a factor, the two extremes may come from different terms. On division we can therefore retain more multiples than separate bounds suggest. A new Taylor rank calculation is needed because the deleted columns can also change the orders of the retained ones.

The proof uses ordinary signed evaluations in the last comparisons. Only one of those comparisons needs the new cap. The same cap improves the first and third uniform tests. We work with actual derivative contact and use the [operational convention](grand-challenge-theory.md) for first failure. The arithmetic is checked by two programs. The geometry and its assembly with the arithmetic are written proofs.

## 1. Which monomials to clip

With powers $(s,i,j,\ell)$ in the divided jets, put $t=s+i+j+\ell$, $I=i+2j+3\ell$. Alongside the six caps of [mca-quarter-intervals.md](mca-quarter-intervals.md) §1 use a seventh. With scalar exponent $c_0$ the bounded quantities are
$$
 (c_0+t,t,I,\ell,j+2\ell,j+\ell,2j+3\ell)
 \le (H,V,W,L,U,K,M).
$$
In suffix coordinates $x=(i+j+\ell,j+\ell,\ell)$ the last bound is $2x_2+x_3\le M$. Equivalently this clips the index left after removing all first jets. It is a bound on the sum of two old quantities. The **maximum on the factor** must be taken on the sum itself.

Indeed for a surviving third-order factor of index four, $\ell\le1$ and a term has $\ell=1$. If $\kappa=\max(j+\ell)=1$, then $\max(2j+3\ell)=3$. For $\kappa=2$ we have a square in the second jet and the maximum is four. At index five the maximum can be three, four or five, as is seen by adjoining $U_1^5$ to $U_3$, $U_3+U_2^2$ or $U_2 U_3+1$ respectively. A product with an order-three term has maximum at least three. These statements only use support and do not assert strict assignment of the examples.

All seven quantities have additive maxima on multiplication, by multiplying top parts. Recentring the zeroth jet by the received affine line preserves the space in both directions. The cap on $2j+3\ell$ is preserved by lowering jet indices.

## 2. Exact Taylor rank

Use the weighted binomial evaluation and the two projection argument of [taylor-intervals.md](taylor-intervals.md). The local source here allows arbitrary polynomial coefficients in the site variable before taking the image modulo $T^q$ at one site. Define
$$
 e=W-I,\quad f=L-\ell,\quad a=U-j-2\ell,\quad b=K-j-\ell,
 \quad c=M-2j-3\ell,\qquad p=\min(s,e).
$$
Reject negative slacks. Set
$$
 B=\min\big(2a,a+f,j+a,2b,b+f,
 2\lfloor c/2\rfloor,\lfloor c/2\rfloor+f,
 \lfloor2(c+j)/3\rfloor,\lfloor(c+j+f)/2\rfloor\big).
$$
Use
$$
 G=\min(3p,2p+f,\lfloor(6e+3i)/4\rfloor,
 \lfloor(4e+2i+f)/3\rfloor,e+i+f,e+i+j,p+B,
 \lfloor(2e+i+B)/2\rfloor).
$$
Then the exact dimension is
$$
 R(q;C)=\sum_{s,i,j,\ell}(H+1-t)(q-s-G)_+                         \tag{1}
$$
with all displayed caps enforced, $t\le H$. For the enlarged rank omit $V$ in this formula. A redundant $K=W$ implements omission of $K$. Use zero for $q\le0$.

### Compression

Fix $t$. On the band of decreasing nonnegative suffix triples with $x_1\le t$, lower total $m_0$ and all the above positive-jet caps, compress the integer fibers to initial intervals in order $x_3,x_2,x_1$. Write $z=j+2\ell$, $g=m_0-z$. I claim that $(i,j,\ell)$ survives exactly for $g\le G$.

In the first fiber the extra upper bound on $x_3$ is $M-2x_2$. The lower endpoint is $\max(0,m_0-x_1-x_2)$. Having at least $\ell+1$ entries adds just
$$
 2x_2\le M-\ell,\qquad x_2\le M+x_1-m_0-\ell .
$$
In the second fiber test the increasing lower conditions at the upper endpoint less $j$. For $x_1=j+\ell+w$ the test point $x_2=\ell+R(w)$ now uses
$$
 R(w)=\min(w,b,a,i+e-w,\lfloor c/2\rfloor,c+j+w-g).
$$
The unchanged conditions are $w\le i+s$, $R(w)\ge0$, $w+j+a\ge g$, $w+2R(w)\ge g$, $w+R(w)+f\ge g$ and $g\le e+i+j$. These are interval conditions in $w$.

Require the whole interval $[v,v+i]$ to pass for some integer $v$. For $g\le0$ take $v=0$. For $g\ge0$ one may require $0\le v\le\min(g,p)$ as in [taylor-intervals.md](taylor-intervals.md) (3). With $h=g-v$, the last two new entries of the minimum are tested at $v$ and give exactly
$$
 h\le2\lfloor c/2\rfloor,\qquad h\le\lfloor c/2\rfloor+f,
 \qquad 3h\le2(c+j),\qquad 2h\le c+j+f.
$$
They imply $h\le c+j$, as required by nonnegativity. The old inequalities together with these become $g\le e+i+j,e+i+f$, $v\le2e+i-g$ and $h\le\min(2v,v+f,B)$. Taking the largest possible $v=\min(g,p,2e+i-g)$ now gives exactly $G$. At $g=G\ge0$ this $v$ is nonnegative by $4g\le6e+3i$.

### Integral pivots

Compression alone would not give equality of weighted evaluation ranks. Use the integer pivot table of [taylor-intervals.md](taylor-intervals.md) including its determinant $F$. Change the choice of doubles and special doubles at $g=G$ to the **largest** possible counts
$$
 d=\min(f,\lfloor h/2\rfloor),\qquad r=\min(j,d).
$$
Use $r$ special doubles, $d-r$ ordinary doubles, $h-2d$ singles and $v-h+d$ zero-unit factors. In the old construction with the $x_1+x_2$ cap absent put $P=e-v$, $R_0=(h-i)_+$. Its minimum special count is $r_0=\max(0,h-a,R_0-P)$ and its minimum double count is $d_0=\max(r_0,h-v,h-b,R_0-P)$. The old inequalities give $r_0\le j$ and $d_0\le d$, hence $r\ge r_0$. In particular $h-r\le a$, $h-d\le b$, and $d\ge h-v$. To save first exponents, use $\min(r,\lceil R_0/2\rceil)$ specials of type $(0,1)$ and take the others of type $(2,1)$. This costs one extra index per switched special. If this saves enough then the cost is at most $P$ since $R_0\le2P$. Otherwise save the remaining $R_0-2r$ individually on ordinary units at a total extra cost $R_0-r\le P$. The old table permits each such choice.

The additional cost in $2x_2+x_3$ above $2j+3\ell$ is at most two per single, three per ordinary double and two per special double. For the last assertion each special has maximum $2x_2+x_3=4$ and already supplies a $j$. Free copies of $i,j,\ell$ use only their baseline. So the total extra cost is
$$
                     2h-d-r\le c .
$$
If $r=d$, this follows from $h\le\lfloor c/2\rfloor+f$ when $d=f$ and $h\le2\lfloor c/2\rfloor$ otherwise, including odd $h$. For $r=j<d$ use $2h\le c+j+f$ when $d=f$. Otherwise $2h-d=\lceil3h/2\rceil\le c+j$. This proves feasibility in every case.

The products have the old first coefficients one and are supported on the new band. They give a square unit triangular system on the compressed set since fiber compression preserves cardinality. The weighted evaluation rank below any cutoff therefore counts the compressed exponents below it. The alternating chart basis and projection summation of [taylor-intervals.md](taylor-intervals.md) apply because lowering indices preserves the new cap. In particular the largest lower band endpoint for each triple is $z+G$, and summing these endpoints gives the sum of $I$ by cardinality for every band. The two projection calculation then gives (1) including the scalar multiplicity. This also proves exactness of the subtracted enlarged rank.

### Small failures of uncorrected clipping

Take $t=2,L=1,U=K=W,M=3$ and truncate at $q=3$ for one scalar power. At $W=4$ or $5$ the allowed suffix triples are
$$
 (0,0,0),(1,0,0),(1,1,0),(1,1,1),(2,0,0),(2,1,0),(2,1,1).
$$
The rank is eleven in both cases. Merely deleting the forbidden inputs and using the original gain gives ten and nine respectively. For a direct calculation use $Y_0=T p_0$, $Y_a=p_{a-1}+T p_a$ for $a=1,2,3$. The three products beginning with $Y_1$ have independent order-zero terms and supply nine truncated dimensions. Subtract $T Y_1Y_a$ from $Y_0Y_a$ for $a=1,2,3$. The new terms of order two have coefficients $-p_1p_{a-1}$, of which two are new modulo the three order-zero forms. The term from $Y_0^2$ lies in the old span. Thus the new gain matters even at the two small indices.

The two slacks $b=K-j-\ell$ and $f=L-\ell$ give
$b+f=K+L-j-2\ell$. The independent rank calculation previously
subtracted only one $\ell$ in this inequality. For
$(q,W,L,H,U,K,M)=(6,7,1,3,4,2,7)$ without the value cap, take
$(s,i,j,\ell)=(2,0,0,1)$. The correct $B=1$ gives $G=3$, so this
monomial contributes one. Omitting the second $\ell$ gave $G=4$ and
lost that dimension. Direct substitution has rank 204, as do both
lattice counts after the correction. The primary calculation already
used the two slacks separately.

## 3. Uniform comparisons

Use the proof in [mca-quarter-intervals.md](mca-quarter-intervals.md) §§1–3 with the following changes. Put $D=k-1$, $\gamma=A-D$. Take $V=\lfloor(mA-1)/D\rfloor$ in each uniform row. Retain all six uniform rows' $m,H,W,L,U$. Impose $M=49$ at Primary and $M=112$ at Early. Omit $K$ everywhere in the uniform tests. At Short retain $(241,9,3,9)$ and use the following four index-four corners in the order $(h_0,d_0,w_0,\delta_0/D)$,
$$
 (235,2,4,4),\quad(224,7,4,7),\quad(222,8,4,8),\quad(215,9,4,9).
$$
There is no further change in the uniform tests.

Here and below $N,J$ denote monomial population and summed jet degree. Starting with $mAN-DJ-nR(m;\widehat C)$, omit $V$ in both local mixed counts. In both cases $V\ge m+W-1$ so this changes no contributing term. For Early the step-$r$ upper count in the campaign strip loss now also enforces
$$
                2j+3\ell\le112-3r .
$$
This follows since every retained order-three product has maximum at least three, and actual caps subtract on division. It works for individual indices four and five as well as all the intermediate products. The other caps in this loss are exactly those of [mca-quarter-intervals.md](mca-quarter-intervals.md) §1, including the floor on the remaining jet degree. Each remaining monomial costs at most $\gamma$ when restoring the strict cutoff. No new cap need be imposed on Bridge. The smaller Primary fits its original entry box and the smaller Early exits under the original bounds. The product entry triples through Middle remain $(2120,121,52),(1450,80,23),(625,36,11)$.

| Stage | $V$ | Minimum net floor divided by $mN$ |
|---|---:|---:|
| Primary | 121 | 21186 |
| Bridge | 144 | 19733 |
| Early | 271 | 5535 |
| Middle | 2713 | 99530 |
| Short | 65129 | 17907 |
| Tall | 21709 | 9117 |

Primary has $(N,J,R)=(922376944,66131523584,11417114414)$ and surplus $1309321034702240$. Early has $(39457169926,6334000372364,1076492618029)$ and surplus $18170532577417947284$ before losses, the largest of which is $18137770947065463522$. The programs also check that both the Primary and the last Early comparison fail upon dropping the new cap at these parameters.

For clarity on the inherited geometry, project the received pair to scalars preserving each original nonjoint set, possible since at most $p$ proper subspaces cannot cover by counting nonzero vectors. Keep one message per bad label and any $A$ marks on its original set. Additivity of orders and weighted degree gives a strictly assigned irreducible factor per row from Primary. The weighted degree $\delta$ counts site degree plus $Dt$ and strictness means $\sum_{x\text{ marked}}g_x>\delta$ for free chart orders $g_x$. Hence the equation vanishes on the message. For the squarefree product currently used in a division, regularity gives an upper bound $\delta+\gamma$ on its order sum from the separant degree $\delta-D$ and order at least $g_x-1$ on hits. The uniform strip argument thus forces a nonmultiple after repeated division. Use the original singular first sections at Bridge, multiplying by the product separant in freed caps at positive steps, and charge its exit separant before Early. Retain regular assignments thereafter. Keep the smaller excess allowance at Middle exactly as in the campaign proof. After Middle at most one third-order factor remains since its total index is at most five.

## 4. Signed comparison on the critical factor

For IDs 0–4 and 7–9 use [mca-quarter-intervals.md](mca-quarter-intervals.md) §2 with slope 645 for ID 2 and extend every signed height upper bound of 212 to 214. Keep both interval caps on ID 7 for $\kappa=2$. Replace the **union** of IDs 5–6 for $\kappa=1$ by one ordinary signed test at
$$
 165\le h\le214,\quad d=11,\quad w=4,\quad11D\le\delta\le14D,
$$
$$
 (m,H,V,W,L,U,K,M,\iota,b_0)
 =(1000000,125000000000,1765000,853600,246000,492000,405000,831400,46230,6).
$$
Thus $M$ cuts the old box, for instance at $j=375000,\ell=30000,i=s=0$. Write primes for subtraction of the actual maxima $(h,11,4,1,2,1,3)$ and set $B_0=N-N'$. With $q_g=(m+\iota(6-g))_+$ the margin is
$$
 F_g=B_0[mA+\iota(5A+D-\delta)]+N'\delta-D(J-J')
       -n[R(q_g;\widehat C)-R(q_g-g;\widehat{C'})].
$$
Omit $V$ in both ranks. The floors of $F_g/(m B_0)$ at $\delta=11D$ are

| Height | $g=6$ | $g=7$ | Minimum over all other orders |
|---|---:|---:|---:|
| 165 | 87 | 86 | 2132385 |
| 214 | 0 | 405 | 2133040 |

The zero in this table is a floor. The exact numerator at height 214, order 6, $\delta=11D$ is **2091666366800750718135698852855310**, strictly positive. At one fewer agreement, the numerator decreases by $B_0(m+5\iota)$ to $-71905328183842979332203949996198340$. This limits the specific comparison with these parameters.

Orders zero through 28 include the first zero pair and both ranks remain zero thereafter. The expression after clearing denominators is separately affine in $h,\delta$, including after subtracting any fixed claimed margin times the denominator. Indeed $H-214\ge\max(V,m+6\iota+W)$ makes scalar multiplicities untruncated, and $N'>\iota B_0>0$ at both height endpoints gives the worst weighted endpoint used above.

The signed determinant argument of [mca-signed-minor.md](mca-signed-minor.md) §1 applies. Under full complementary evaluation rank, multiplication by the primitive factor gives the kernel, so the common complementary ratio has degree at most $D(J-J')-N'\delta$ by the leading weighted multiplication minor. Locally at actual order $g$ the factor embeds the smaller enlarged image at cutoff $q_g-g$ in the larger one at $q_g$ by additivity. All marked evaluations kill those products. Quotient there before restricting to the actual source. A site with $v$ marked rows then contributes valuation at least $v q_g$ less the rank difference, by the minor argument. The separant bound on each row gives the displayed comparison. Its strict positivity gives a nonmultiple through all selected points. In particular this proof uses the smaller rank with the correct sign and the actual cap shift on the product.

## 5. Geometric price and joint coverage

Write the last factor in ordinary jets as $S U_3+F$ with $S$ independent of $U_2$. By the original argument of [mca-quarter-cleared.md](mca-quarter-cleared.md), substitution of $-F/S$ in the proper section $Q$ and multiplication by $S^L$ gives a nonzero equation in the four free coordinates on $S\ne0$. Put $l_*=(213,10,2)$. The section after clearing has caps
$$
 u_*=(H+213L,V+10L,W+L)=(125052398000,4225000,1099600).
$$
Indeed replacing a last jet by $F$ adds at most $(213,10,1)$, as does adding a spare $S$. The terminal equations of orders $k$ through $k+3$ fit $(k+4)l_*$ by the recurrence of that proof. With $P_4(a,b,c)=3c^2(2ab-b^2-ac)+7c^4/8$, the first Hilbert difference price is
$$
 (k+4)^3\left\lceil D_{u_*}P_4(l_*)/4\right\rceil
 =6769598314000(k+4)^3
 =130943080897039881199469669423504000000.
$$
Use fixed-scalar rank three on the ambient graph, two proper generic cuts through the selected points down to curves and a final proper cut unless all terminals vanish. In that case use persistence on the original nonjoint sets, with $213(k+4)\ge n-A+1$ scalar powers available on a varying-scalar curve. Constant scalar costs one. All other auxiliary prices use the original larger embeddings after dropping extra caps, with the updated heights. The normalized floors for the other signed IDs $0,1,2,3,4,7,8,9$ are respectively
$$
 27445,\ 34101,\ 7138,\ 79797,\ 177517,\ 36708,\ 309710,\ 1058772.
$$
These include the excess bend $D+3A$ when interior.

For $3\le w\le5,\lceil w/3\rceil\le d\le36,d\le h\le625$ take the union of applicable intervals over $[\max(4,d)D,67A-1]$. A gap for either $\kappa$ requires direct payment. The 64,360 triples leave 6,800 direct cases at index three, 1,372 plain at index four and 214, 173, 172, 154 filtered at degrees eight through eleven. No direct cases remain at five. For degree eight take the enlarged direct box $(220,7,2)$ of [mca-quarter-slopes.md](mca-quarter-slopes.md) §§1–2, costing $129159259847791899890305208760522424063$. The other filtered boxes remain unchanged. The plain maximum at index four occurs at height 223 and degree seven. Among all direct cases the old degree-eleven maximum remains the largest.

| Item | Bound |
|---|---:|
| Common charges through Middle | 11912322335038617115646901399198612980 |
| Largest final auxiliary | 130943080897039881199469669423504000000 |
| Largest direct count | 141602600211923288538579279344567984375 |
| Common plus maximum | 153514922546961905654226180743766597355 |
| Slack under the BLS budget | 580265074996750774595973783134927130 |

Only one final factor can survive. Thus the common charges and the maximum suffice at every prime in the statement. The projection argument gives all widths. Monotonicity gives the stated first-failure lower bound.

## 6. Replaying the calculation

Run from the repository root with assertions enabled.

~~~sh
python3 -B scripts/probes/probe_mca_quarter_mixed.py
python3 -B scripts/probes/probe_mca_quarter_mixed_checks.py
~~~

The [main calculation](../../../scripts/probes/probe_mca_quarter_mixed.py) splits $\ell$ by parity to make $\lfloor c/2\rfloor$ affine. It counts $1\le r\le q-s$ and subtracts the part with $r\le G$. For example the term $\lfloor2(c+j)/3\rfloor$ of $B$ adds both $3(r-p)\le2(c+j)$ and $3(2r-2e-i)\le2(c+j)$. The population comes from differencing the sums of widths $V+1-t$ and $V+2-t$ on the same support. The strip counts also use ordinary sums over $j,\ell$. The two row IDs 5 and 6 represent one common comparison. They are duplicated only in the interval traversal and maximum.

The [second calculation](../../../scripts/probes/probe_mca_quarter_mixed_checks.py) replays the critical row in coordinates $(e,\lfloor\ell/2\rfloor,j,s,c_0,r)$ instead of $(i,j,\lfloor\ell/2\rfloor,s,r,c_0)$, with a different specialization of the same Brion routine and a marked jet for $J$. It checks the cleared price by third differences of monomial counts. It also compares (1) with 7,650 compressed bands, 1,020 direct substitution matrices over the BLS field and 24 small boxes with and without the jet degree cap in the local rank.

The matching failure construction and an end-to-end Lean proof remain open.
