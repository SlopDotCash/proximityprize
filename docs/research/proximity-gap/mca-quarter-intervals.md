# Quarter-rate Grand MCA with two interval caps

For $n=2^{30}$ and $k=2^{28}$, take $A=485657000$. On any injective grid over a prime field of order $p\ge P_{\rm BLS}$, every positive interleaving width has MCA safety through **588,084,824 errors** at tolerance $2^{-128}$. Thus **any first failure is at least 588,084,825**, gaining 143,000 over the 485,800,000-agreement profile in [the separate slope calculation](mca-quarter-slopes.md). This is a written sufficient bound with exact integer and rational checks.

The limiting case moved from jet degree ten to eleven. At index four the maximum of $j+2\ell$ is forced to equal two, but the maximum of $j+\ell$ can be one or two. We choose the signed comparison separately in those two cases. Both maxima must be subtracted in the smaller local space. Section 4 gives obstructions valid for every nonnegative integer slope at fixed choices of the other parameters.

## 1. Uniform interpolation

Use the sponsor budget of [grand challenge theory](grand-challenge-theory.md) §1. Put $D=k-1$, $\gamma=A-D=217221545$. Project the received pair to scalars as in [third quotient](mca-third-quotient.md) §§1–2. Choose one witness and an original nonjoint set for each bad label. A projection spoiling nonjointness on one such set lies in a proper linear subspace. Even $p$ such subspaces cannot cover the space, by counting nonzero vectors. Keep the original sets for badness and mark only $A$ hits in each.

Over $\mathbb F_p(X)$ write jet powers $(s,i,j,\ell)$ in the divided jets, scalar exponent $c$, and $t=s+i+j+\ell$. The caps $C=(H,V,W,L,U,K)$ bound
$$
 c+t,\quad t,\quad i+2j+3\ell,\quad\ell,\quad j+2\ell,\quad j+\ell .
$$
Write $N,J$ for population and sum of $t$. Use $(h,d,w,a,z,\kappa)$ for the actual maxima on a polynomial and $\delta$ for the largest site degree plus $Dt$ in its primitive representative. All add under multiplication by the highest-part argument. Recentring the zeroth jet on the received line preserves every cap in both directions. The substitution of a scalar term for that jet reduces $t$ and leaves the later four weights unchanged.

Use [taylor intervals](taylor-intervals.md) (2) with the $x_1+x_2$ cap omitted. For $e=W-i-2j-3\ell$, $f=L-\ell$, $u=U-j-2\ell$, $v=K-j-\ell$, put
$$
 T=\min(s,e),\qquad B_*=\min(2u,u+f,j+u,2v,v+f),
$$
$$
 G=\min(3T,2T+f,\lfloor(6e+3i)/4\rfloor,\lfloor(4e+2i+f)/3\rfloor,
 e+i+f,e+i+j,T+B_*,\lfloor(2e+i+B_*)/2\rfloor).
$$
The enlarged rank $R(q;\widehat C)$ is the sum of $(q-s-G)_+$ over the allowed monomials with $V$ omitted, by the band projection sum of [capped rank](mca-capped-rank.md) §1. Use zero at nonpositive $q$. Omit $K$ in all uniform rows. With $V=\lfloor(mA-1)/D\rfloor$, use
$$
 \Sigma=mAN-DJ-nR(m;\widehat C).
$$
Even on Short, where $V<m+W-1$, we charge the full enlarged rank. This only raises the condition count. On all other rows this enlargement leaves the rank unchanged since $s<m$ for contributing terms.

For a corner $(x,y,r,t_0)$ require $h\ge x,d\ge y,w\ge r,\delta\ge t_0D$. Take $\eta=\gamma$ except where indicated and subtract the following bill separately for each applicable test, as in [sixteenth interval](mca-sixteenth-interval.md) (1),
$$
 \eta\sum_{b\ge1}N\left(H-bx,\min\left(V-by,\left\lfloor
 \frac{mA-1-b\lceil t_0D\rceil-(b-1)\eta}{D}\right\rfloor\right),
 W-br,L-b,U-2b\right).
$$
A negative cap gives zero. The table gives the minimum floor of the net margin divided by $mN$.

| Round | $m$ | $H$ | $V$ | $W$ | $L$ | $U$ | Floor |
|---|---:|---:|---:|---:|---:|---:|---:|
| Primary | 67 | 2120 | 121 | 52 | 14 | 28 | 11481 |
| Bridge | 80 | 2300 | 144 | 62 | 16 | 34 | 33480 |
| Early | 150 | 4000 | 271 | 117 | 33 | 63 | 10569 |
| Middle | 1500 | 180000 | 2713 | 1170 | 345 | 690 | 112753 |
| Short | 36000 | 516000 | 65131 | 29472 | 7896 | 15900 | 2796 |
| Tall | 12000 | 29000000 | 21710 | 9288 | 2722 | 5400 | 22175 |

The primary surplus is 712751548110356. It gives a nonzero interpolant of local order at least 67 at every site and weighted degree below $67A$. Orders add. Permanently assign each witness to an irreducible factor whose sum of orders on the marked sites strictly exceeds its weighted degree. This forces identical vanishing on the witness by root counting. Set aside scalar and lower-order assignments, retaining the squarefree product of assigned third-order factors. At a regular assignment the product separant evaluates nontrivially. The contact sum of the product on that mark set is at most $\delta+\gamma$ by [adaptive contact](mca-adaptive-contact.md) §1. Each strictly assigned regular factor costs at least $4D+3$ by the triple commutator there in §3.

For clarity the uniform removal uses the current product, with orders $g_x$ at sites. After $b$ divisions subtract $b$ times its actual caps, require orders $(m-bg_x)_+$ and strict weighted cutoff $mA-b(\delta+\eta)$. Every solution vanishes at regular assignments by the contact bound and root counting. If all solutions are multiples, divide by primitivity and restore this stricter cutoff at the next step. This loses at most $\eta$ per remaining monomial. Every product here has $a\ge1,z\ge2$, giving the displayed upper count. Positive net surplus contradicts eventual emptiness, hence at some step a nonmultiple exists. Delete one missed factor, then recompute.

Bridge includes singular assignments exactly as in [quarter minor](mca-quarter-minor.md) §2. At step zero the auxiliary covers them already. At a positive step multiply by the product separant in freed caps. This remains proper on the missed factor by squarefreeness and last degree below $p$. For an all-singular product cut by its separant and stop. At the target pay the exit separant on the retained factors for their singular assignments. Its section fits the Bridge caps. Discard factors without remaining assignments. Regularity persists for the rest.

* Bridge uses $(1451,1,3,4),(81,81,3,81),(8,8,24,8)$. Early uses $(626,1,3,4),(37,37,3,37),(4,4,12,4)$. Since $h\ge d\ge\lceil w/3\rceil$ and $\delta\ge dD$, the entry triples for Bridge, Early and Middle are bounded respectively by $g_0=(2120,121,52),g_1=(1450,80,23),g_2=(625,36,11)$.
* Middle uses $(2,2,6,31/5)$ and below $31D/5$ uses $(2,2,6,4)$ with $\eta=\lfloor11D/15\rfloor$. The latter applies to a singleton since two regular factors cost at least $8D+6$. The single-factor excess is at most $(\delta-4D)/3$ by [adaptive contact](mca-adaptive-contact.md) §3. On exit the total index is at most five, so at most one factor remains, linear in the last jet.
* Short uses $(241,9,3,9),(232,2,4,4),(221,7,4,7),(217,8,4,8),(213,9,4,9)$. Tall uses $(2,2,5,9),(2,2,4,14),(2,2,3,17)$. These, the signed sections below and the direct counts are alternatives for that last factor.

## 2. Signed cuts

Use ordinary evaluations in [signed minor](mca-signed-minor.md) §1. For $m=100000$, slope $\iota$ and offset $b$, set $q_g=(m+\iota(b-g))_+$ and $\eta=\min(\gamma,(\delta-4D)/3)$. Subtract the actual maxima $(h,d,w,1,z,\kappa)$ to get $C'$ and use primes for its counts. With $B_0=N-N'$ test
$$
 F_g=B_0[(m+b\iota)A-\iota(\delta+\eta)]+N'\delta-D(J-J')
 -n[R(q_g;\widehat C)-R(q_g-g;\widehat {C'})]>0.
$$
This supplies a proper section through all remaining witnesses. Indeed multiplication by the factor gives all multiples globally by additivity. If the evaluations have full complementary rank, primitivity and leading weighted multiplication bound the common complementary determinant degree by $D(J-J')-N'\delta$. Locally multiplication embeds the smaller image at order $q_g-g$ in the larger at $q_g$ when the actual order is $g$. Marked evaluations kill this image. Thus $v$ marked rows contribute at least $vq_g$ less the rank difference to the order of the determinant. Summing and applying the excess inequality contradicts the degree bound. This works with both extra caps since they are additive on products and preserved under recentering. At $w=4$ we have $2\le z\le\lfloor(w+1)/2\rfloor=2$ and $1\le\kappa\le\lfloor w/2\rfloor=2$. At $w=5$ we omit both extra caps. A redundant $U=W$ is implemented there by $U'=W-2\ge W-w$, still redundant. The chart rank for $C'$ is exact in its enlarged source.

All height and weighted intervals are intersected with $h\ge d,\delta\ge dD$. A dash omits the cap. In the three rows using $K$, apply the row only when $\kappa$ has the displayed value.

| ID | $w$ | $d$ | $h$ | $\delta/D$ | $H$ | $W$ | $L$ | $U$ | $K$ | $\kappa$ | $V$ | $\iota$ | $b$ | Floor |
|---|---:|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 5 | 2–7 | 2–625 | 4–9 | 100000000 | 70000 | 21000 | – | – | – | 181100 | 4020 | 4 | 42907 |
| 1 | 5 | 8 | 8–625 | 8–9 | 100000000 | 70000 | 21000 | – | – | – | 175000 | 3950 | 4 | 49534 |
| 2 | 4 | 9–10 | 182–190 | 9–11 | 210000 | 85500 | 23355 | 46500 | – | – | 181340 | 646 | 6 | 2869 |
| 3 | 4 | 9–10 | 191–212 | 9–11 | 210000 | 85500 | 23355 | 46500 | – | – | 181340 | 600 | 6 | 94009 |
| 4 | 4 | 9–10 | 182–212 | 11–14 | 100000000 | 83500 | 23800 | – | – | – | 181760 | 4500 | 6 | 194866 |
| 5 | 4 | 11 | 165–180 | 11–14 | 1200000000 | 85500 | 25100 | 49100 | 40200 | 1 | 176500 | 4615 | 6 | 482 |
| 6 | 4 | 11 | 181–212 | 11–14 | 1400000000 | 85500 | 25100 | 49100 | 40200 | 1 | 176500 | 4615 | 6 | 693 |
| 7 | 4 | 11 | 165–212 | 11–14 | 100000000 | 85500 | 25100 | 48500 | 35500 | 2 | 176500 | 4535 | 6 | 54058 |
| 8 | 4 | 12 | 12–212 | 12–14 | 100000000 | 83500 | 23800 | – | – | – | 172000 | 4200 | 6 | 326406 |
| 9 | 4 | 13 | 13–212 | 13–14 | 100000000 | 83500 | 23800 | – | – | – | 168000 | 4050 | 6 | 1075365 |

Floor denotes the minimum of $\lfloor F_g/(mB_0)\rfloor$. For each integer $d$ test both height endpoints and both weighted endpoints, including the bend $D+3A$ whenever interior. At fixed $d,g$ the numerator is separately affine on each piece because $H-h_{\max}\ge\max(V,m+\iota b+W)$ keeps every contributing scalar multiplicity affine. This also proves any claimed common floor by subtracting the stated multiple of $mB_0$. Test all $0\le g\le b+\lceil m/\iota\rceil$, 578 orders summed across rows. Beyond these both ranks vanish.

## 3. Geometric accounting

Use the individual chains of [quarter minor](mca-quarter-minor.md) §3 with [hilbert cuts](mca-hilbert-cuts.md) §§2–3 and [higher variation](mca-higher-variation.md) §§1–2. Put
$$
 P(a,b,c)=3c^2(2ab-b^2-ac)+7c^4/8,\qquad
 216P_5(a,b,c)=360(2ab-b^2)c^3-330ac^4+85c^5 ,
$$
$$
 J_*(l;g,u)=D_gD_u P_5(l+(0,0,2))/20 .
$$
Here $l$ bounds each factor, $g$ bounds their sum and $u$ bounds each auxiliary in just the first three coordinates. The unshifted individual triple is used as first direction for each factor in the Hilbert difference. Coprimality accounts for the common multiples. After summation, positive coefficients in this direction permit enlargement. The verifier checks these coefficients, $7l_1<k$ and $kl_1\ge n-A+1$. For the first sections include both derivative boundaries of each individual chain, using the first generically nonzero active derivative and one generically nonzero minimum-order jet partial. On the complement use radical rank at the generic multiplicity, retaining the higher jets with compatibility when order drops. The Segre graph of the next derivative costs at most four times the base degree. Rank before restriction and persistence on common curves permit three further cuts at cost $k^3$. No derivative of a large auxiliary is used. These are the written geometric inputs to the bill.

Set $\theta=kn/A,B_1=2\theta+1,B_2=3\theta^2+B_1$. At $(a,b,c)=(2120,121,54)$ let $P_0=2ab-b^2$, $P_1=3c(P_0-ac)+c^3$. There are at most 17 third-order chains, leaving room for the three lower chains and pure scalar charge in $24a$. Use
$$
 E_0=\lceil24a+P(a,b,c)(4k^3+2B_2)+P_1B_2+P_0B_1\rceil .
$$
For $u_R=(H,V,W)$ of each row put $F=J_*(g_0;g_0,u_{\rm Bridge})$, $E=J_*(g_1;g_1,u_{\rm Early})$, $M=J_*(g_2;g_2,u_{\rm Middle})$. Each factor has at most one first section, including a possible exit separant. The common bill is
$$
 E_0+\lceil(4k^3+2B_2)F\rceil+\lceil4k^3(E+M)\rceil
 =11912322335024270152776862392811412696 .
$$
For any last auxiliary add $\lceil4k^3 J_*(g;g,u_R)\rceil$, taking $g=g_2$ for Short or Tall and $g=(h_{\max},\max(d_{\max},w+3),w)$ for a signed section. The largest is 101010056314205105447908027511341056000.

For direct counts use [the fourth-order filtration](mca-fourth-filtration.md) §§1–3 and [the transverse count](mca-quarter-slopes.md) §1. On the regular chart with ordinary jets write $f=S U_3+F_0$. At index four $S$ is independent of $U_2$. With $a\ge h-1,b\ge d-1$ write $D_0=\partial_X+U_1\partial_0+U_2\partial_1$. The generator tuple $S,F_0,D_0 S,\partial_2F_0$ has weights $(3,2,1,1)$ and caps $(a,b,1),(a+1,b+1,4),(a,b,2),(a,b,2)$. The cleared numerator recurrence
$$
 N_0=-F_0,\qquad N_{j+1}=S D_0 N_j-F_0\partial_2N_j-(j+1)(D_0S)N_j
$$
gains one weight per step with increment $(a,b,2)$. In particular the four terminal sections fit $(k+4)(a,b,2)$ with weight at least $k-1$. The generic independent tuple bounds the product-space dimension from above by matrix specialization. The transverse-zero construction of that note gives $z_*=(28b-23)a-14b^2+11$ independent sets of local weighted vanishing conditions. The discount uses the simplex denominator $3\cdot2\cdot1\cdot1$. Thus the direct cost is
$$
 \left\lceil P(a,b,2)(k+4)^4-z_*(k-1)^4/6\right\rceil.
$$
Use the full unfiltered $P(a,b,w-2)(k+4)^4$ rounded up elsewhere, at $a=\max(3,h-1,\lceil(n-A+1)/k\rceil)$, $b=\max(2,d-1)$. The fixed-scalar terminal rank is used on the ambient chart. Common curves cost at most $n-A+1$ labels by persistence using the full nonjoint supports, covered by scalar powers up to a common unit on the chart for varying scalar. In the filtered boxes the verifier checks $(k+4-\lceil(k-1)/3\rceil)a\ge n-A+1$. A constant scalar costs at most one label.

The coverage check unions every applicable interval over $[\max(4,d)D,67A-1]$ for each $3\le w\le5,\lceil w/3\rceil\le d\le36,d\le h\le625$. Both $\kappa$ cases are required where used. A gap costs the entire direct bill. Of the 64,360 triples, none require a direct count at five. At three either $d\le8$ or $d\le16,h\le240$. At four with $d\le7$, heights are at most 231 and at most 220 for degree seven. The unfiltered maxima occur at $(625,8,3)$ and $(220,7,4)$, both below $135\cdot10^{36}$. The other direct cases at four are as follows.

| $d$ | $h_{\max}$ | $(a,b)$ | $z_*$ | Charge |
|---:|---:|---|---:|---:|
| 8 | 216 | (215,7) | 36520 | 126169362006102027428905839265556022500 |
| 9 | 181 | (181,8) | 35496 | 123254752463096751588644418329613942500 |
| 10 | 181 | (181,9) | 40326 | 140571063829862228907240183782902589375 |
| 11 | 164 | (163,10) | 40502 | 141602600211923288538579279344567984375 |

The maximum total is **153514922546947558691356141737379397071**, leaving **580265075011097737466012789522127414** labels below $\lfloor P_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$. This proves the stated safety bound.

## 4. An obstruction for every jet-degree cap and slope, also varying height

Fix the numerical corner $h=165,d=11,w=4,\delta=11D,z=2,\kappa=1$ and $m=100000,b=6,W=85500,L=25100$. Consider exactly the signed test above, with the enlarged local spaces and ordinary evaluations. For each of the following rows **no nonnegative integers $V,\iota$** and no integer $H$ in the indicated range make the test positive for every order.

| $A$ | $U$ | $K$ | $H$ | Intervals checked below 4700 |
|---:|---:|---:|---:|---:|
|485655000|49100|40200|$\ge185665$|104|
|485665000|49000|omitted|$\ge185665$|91|
|485660000|49100|40200|$100000000$|22|

The first obstruction places the new row 5 within 2,000 agreements of a failure of this particular comparison even allowing three parameters to vary.

**Optimize $V$ exactly.** Put $M=mA-\iota(10D-5A)$, and call the global part $C_H(V,\iota)=(N-N')M+11DN'-D(J-J')$. The coefficient $10D-5A$ is positive. At layer $t$ let $a_t$ be its population without the jet-degree cutoff, and $a'_{t-11}$ the corresponding reduced population, zero at negative indices. Then
$$
 C_H(V,\iota)=\sum_{t=0}^V(a_t-a'_{t-11})(M-Dt).
$$
Multiplication by $Y_0^{11}$ injects the smaller layer into the larger, since $h\ge11$ and the remaining index weights are unchanged. This injection compares populations only and needs no such term in the equation. All coefficients of the widths are therefore nonnegative. When $M\ge0$ the maximum is attained at $V=\lfloor M/D\rfloor$. Moreover $C_H(V,\iota)$ is nonincreasing in $\iota$ for every fixed $H,V$. The local ranks ignore $V$ entirely. The layer argument uses $\delta=dD$ essentially.

**Control orders six and seven.** Write $D_g(q)=R(q;\widehat C)-R(q-g;\widehat{C'})$. For the inequality at six $q=m$ is fixed. At seven $q=(m-\iota)_+$ decreases. $D_7$ is nondecreasing in $q$. Indeed a rank increment from $q$ to $q+1$ counts monomials with $s+G\le q$. Inject reduced increment monomials into the full increment by increasing $i,\ell$ once each. This consumes two height, four index, one last exponent, two $U$ and one $K$, leaving the corresponding index and interval slacks unchanged. The increment in the gain is at most one by the coefficients of $i$ in the minimum, and the smaller cutoff was $q-7$. This proof also works with $K$ omitted, implemented by $K=W$ and redundant $K'=W-1$.

For $0\le l\le r\le4699$ set $C^*_H(l)=C_H(\lfloor M(l)/D\rfloor,l)$. Necessary conditions for success anywhere on this slope interval are
$$
 C^*_H(l)-nD_6(m)>0,\qquad C^*_H(l)-nD_7(m-r)>0 .
$$
Both left sides are affine in $H$ throughout $H\ge H_0=m+W+h=185665$. Indeed $\lfloor M(l)/D\rfloor\le m+W$, and $s<q\le m$ in either contributing local sum. Thus evaluation at $H_0,H_0+1$ suffices. For $a+b(H-H_0)>0$ impose $H-H_0\le\lfloor(a-1)/(-b)\rfloor$ for $b<0$, or $H-H_0\ge\lfloor-a/b\rfloor+1$ for $b>0$, and require $a>0$ if $b=0$. Intersect these bounds with the specified height range. Recursively bisect the slope interval until the intersection is empty. The exact interval covers from the cross-check in §5 reach every integer 0–4699. At 4700 the optimized order-six inequality has negative intercept and slope in $H-H_0$ in all three cases. Monotonicity of the global part at **each** fixed $V$ rules out all higher slopes, even if $M$ becomes negative.

These are obstructions to a numerical certificate at one corner. No existence of that corner as a factor or as a witness is asserted. Different $W,L,U,K,m,b$, smaller $H$, or other local and geometric arguments can escape this obstruction.

## 5. Reproduction

Run the [main calculation](../../../scripts/probes/probe_mca_quarter_intervals.py) and [cross-check](../../../scripts/probes/probe_mca_quarter_interval_checks.py) with assertions enabled.

```sh
python3 -B scripts/probes/probe_mca_quarter_intervals.py
python3 -B scripts/probes/probe_mca_quarter_interval_checks.py
```

The first script checks the six uniform rounds, including a second sum for every nonempty strip population. The signed calculation uses $h=\max(h_{\min},d)$ and $h=h_{\max}$. For a lower endpoint inside the table range, it recovers the rank at that height by affine interpolation, checking divisibility before integer division. The new joint ranks use the exact lattice count of [the capped-rank calculation](mca-capped-rank.md) on $(i,j,\ell,s,r,c)$. Subtract the points with $r\le G$ from those with $1\le r\le q-s$, expanding the minimum into simultaneous constraints. The bound $i+2j+2\ell\le W$ is redundant. Summing positive widths $M-2t$ at $M=2V+1,2V+2$ and taking the difference gives $N$, hence also $J$.

The second script uses coordinates $(e,\ell,j,s,c,r)$, a different specialization of the same lattice routine, and a marked jet for the moment. It recalculates every uniform rank and population and the three joint comparisons, including all orders and endpoints. It tests both encodings at 24 small sets of caps by explicit summation and maximization over the feasible integers in [the interval calculation](taylor-intervals.md). It also covers all slopes in the three obstructions of §4. These are arithmetic checks. The algebraic and geometric ingredients and their assembly remain outside Lean, and the matching first-failure construction remains open.
