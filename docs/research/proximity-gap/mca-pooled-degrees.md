# Charging the actual degrees of the discarded MCA factors

Let $n=2^{30}$, $k=2^{29}$, $D=k-1$. On every injective evaluation grid in a prime field of size at least the BLS12-381 scalar prime, for every positive interleaving width, **342,275,865 errors are safe** for Grand MCA at tolerance $2^{-128}$. Thus the first failure is at least **342,275,866**, an increase of **4,041** over [the previous half-rate result](mca-small-surfaces.md). This is a written proof with exact numerical comparisons and selected Lean lemmas. The threshold itself remains open.

## 1. Where degree is spent

Take $A=731465959$, $\gamma=A-D$. The hard case is a third-order equation of index three and jet degree seven left over after division. There are two ways to waste degree in this case. First, solving for the third derivative makes the second derivative expensive at every subsequent step. The coefficient of the third derivative supplies a change of coordinates that lowers this cost. Second, different stages may each have a large upper bound on the degrees they discard. Since every discarded factor comes from one original polynomial, they cannot all use their upper bounds simultaneously. We retain the three actual degrees of each factor until the last addition. The bound then varies affinely with the height of the remaining factor.

We start with [strict assignment](mca-two-stage.md), [the mixed index rank](mca-quarter-mixed.md), [signed minors](mca-signed-minor.md) and [individual chains](mca-quarter-minor.md#3-degree-accounting-by-individual-chains). Below we detail the changes needed for this comparison, including the treatment of singular rows. Let $M$ count distinct [bad labels](grand-challenge-theory.md) on a fixed received pair. Choose one witness for each label, retaining its entire original nonjoint set and marking $A$ hits in that set. Simultaneously project the coordinates as in [the mixed-order proof](mca-mixed-orders.md). Each original set excludes a proper subspace of projections, and even $p$ such subspaces miss a nonzero vector by counting nonzero vectors. The marked subset by itself may have a joint explanation. Use the original sets when counting affine families.

## 2. The primary equation and successive divisions

Work over $\mathbb F_p(X)$ with label variable $Z$ and ordinary jets $U_0,\ldots,U_3$. For a site $y$ with received line $L_y$, take $T=X-y$ and the backwards Taylor chart
$$
 U_0=L_y(Z)+TP-T^2B+T^3C-T^4E,\qquad U_1=P,\quad U_2=2B,\quad U_3=6C.
$$
Write $\nu_y$ for $T$-order with chart variables independent. Take primitive polynomial representatives. On monomials with exponents $(c,s,i,j,\ell)$ in $(Z,U_0,U_1,U_2,U_3)$ put $x=i+j+\ell$, $t=x+s$ and $I=i+2j+3\ell$. Use upper caps
$$
 (c+t,t,I,\ell,j+2\ell,j+\ell,2j+3\ell,t+x)
       \le (H,V,W,L,U,K_0,M_0,F).
$$
Omitted caps impose no condition. Write $(h,d,w)$ for the actual maxima of the first three coordinates, and $\Delta$ for maximum site degree plus $Dt$ taken termwise. These maxima add under products by taking top parts. The chart orders add as well.

Let $N$ count the allowed monomials and $J$ sum $t$ over them. With arbitrary polynomial coefficients in $X$, let $R(q)$ be their local image dimension modulo $T^q$, zero for $q\le0$. For clarity, the rank formula from [mixed index §2](mca-quarter-mixed.md#2-exact-taylor-rank) takes the following form. Put
$$
 e=W-I,\quad f=L-\ell,\quad a=U-j-2\ell,\quad b=K_0-j-\ell,\quad
 c'=M_0-2j-3\ell,\qquad p_0=\min(s,e,F-t-x),
$$
$$
 B'=\min(2a,a+f,j+a,2b,b+f,2\lfloor c'/2\rfloor,\lfloor c'/2\rfloor+f,
 \lfloor2(c'+j)/3\rfloor,\lfloor(c'+j+f)/2\rfloor).
$$
Delete terms involving missing caps, using infinity for an empty minimum. Then
$$
 G=\min(3p_0,2p_0+f,\lfloor(6e+3i)/4\rfloor,\lfloor(4e+2i+f)/3\rfloor,
 e+i+f,e+i+j,p_0+B',\lfloor(2e+i+B')/2\rfloor).
$$
Sum $(H+1-t)(q-s-G)_+$ over the allowed jet exponents. To justify the additional $F$ bound, first translate $U_0$ by the received line. This preserves the support in both directions. At fixed $t$ remove the common power $\max(0,2t-F)$ of the translated $U_0$. Its initial form is a nonzero power of $TP$, so its order simply shifts the cutoff. This reduces $s$ in the gain to $\min(s,F-t-x)$ and leaves the outer $q-s$ unchanged. The homogeneous chart blocks remain independent. Exactness is important when subtracting a smaller rank.

For ordinary rounds put $V=\lfloor(mA-1)/D\rfloor$. The dimension with $\Delta<mA$ and $\nu_y\ge m$ everywhere is at least $mAN-DJ-nR(m)$. The table gives the remaining dimension after the division costs below. A corner is a componentwise lower bound on the triple of the current product. Each applicable corner can be used separately.

| Round | $(m,H,V,W,L)$ | $(U,K_0,M_0,F)$ | Corners | Minimum net dimension |
|---|---|---|---|---:|
| Primary | $(68,1826,92,38,10)$ | $(21,18,35,116)$ | none | 20699137234018 |
| Bridge | $(84,2250,114,46,12)$ | $(26,22,43,143)$ | $(1155,1,3),(52,52,3),(6,6,16)$ | 24363549204476 |
| Early | $(170,5000,231,94,23)$ | | $(632,1,3),(26,26,3),(3,3,9)$ | 13032426696427990 |
| Middle | $(1400,154000,1907,784,196)$ | | $(2,2,5),(14,14,3)$ | 91513642119826248983746 |
| Last | $(6000,12000000,8174,3360,840)$ | | $(7,7,4),(12,12,3)$ | 8346028989624218200391160780 |
| Replacement | $(68,1950,92,38,10)$ | $(21,18,35,116)$ | $(10,10,30)$ | 11602344548298 |

The primary gives each witness a permanent irreducible factor $f$ with $\delta=\Delta(f)<\sum_{\rm marks}\nu_y(f)$ by additivity. Such a factor vanishes identically on the witness by degree. A factor in $X$ alone cannot be strict. Distinct assigned factors together fit $(1826,92,38)$. Set aside scalar and lower-order factors. For the current squarefree product $G_0$ of assigned order-three factors call an assignment regular if the evaluated separant $S_0=\partial_{U_3}G_0$ is nonzero in the function field. Then
$$
 \sum_{\rm marks}\nu_y(G_0)\le\Delta(G_0)+\gamma
$$
by the chart separant inequality and the degree bound $\Delta(G_0)-D$. Its strict constituent is also regular. The [triple commutator estimate](mca-two-stage.md) implies $3(\delta+1)\le4(\delta-D)$ for this constituent. Thus $\Delta(G_0)\ge4D$ whenever there is a regular assignment.

At a corner $(h_0,d_0,w_0)$ subtract from the dimension bound $\gamma$ times the sum of monomial populations at the following caps for integers $r\ge1$,
$$
 \left(H-rh_0,\left\lfloor\frac{mA-1-rDd_*-(r-1)\gamma}{D}\right\rfloor,
 W-rw_0,L-r,U-2r,K_0-r,M_0-3r,F-rd_0\right).
$$
Negative caps give zero. Take $d_*=\max(4,d_0)$ at Bridge and $d_*=d_0$ elsewhere. The last four deductions use the presence of a third jet and the bound $t+x\ge t$.

Indeed if all solutions are multiples of the primitive product, divide by it, then lower the new weight cutoff by an additional $\gamma$. This tightening costs at most $\gamma$ dimensions per remaining monomial. After $r$ divisions retain local orders $(m-r\nu_y(G_0))_+$ and strict weight below $mA-r(\Delta(G_0)+\gamma)$. The preceding contact bound guarantees vanishing on every regular assignment. The last-jet cap eventually becomes negative. Positivity therefore forces a nonmultiple at some stage.

At step zero all assignments are covered. At a positive step of Bridge multiply the nonmultiple by $S_0$ inside the freed caps to include singular assignments. This separant is coprime to every factor by squarefreeness and small last degree. If there are no regular assignments use $S_0$ alone. Remove a factor missed by the resulting section and recompute the product. When Bridge ends, use the separant of the **current exit product** to charge singular assignments on every retained factor, including points shared between factors. Only then drop factors without regular assignments. Regular assignments stay regular on subproducts. Subsequent rounds require only such assignments.

Since $h\ge d\ge w/3$, failure of all applicable corners leaves successive caps
$$
 g=(1154,51,15),\qquad v=(631,25,8),\qquad y=(631,13,4).
$$
At most one factor reaches Last because every third-order factor has index at least three. Any survivor has $w=4,d\le6$ or $w=3,d\le11$. Replacement is available on each Bridge discard of index at least 30, applied individually after determining this partition. Such a factor has $d\ge10$. After one division the remaining index is at most eight, so no second division is possible. Its own separant covers singular assignments as above.

## 3. A proper section for the last factor

For $w=4$ or $w=3,d\ge8$, use the following signed comparisons. The third exponent of the factor is exactly one. Its actual $j+2\ell$ maximum is two whenever that cap is used. Take $H=10^9,m=20000$. Use consecutive choices of offset $b_0$ and slope $\iota$ as indicated.

| Case | $(V,W,L,U,F)$ | $b_0$ | $\iota$ |
|---|---|---|---|
| $w=4,d=2,\ldots,6$ | $(27250,9700,2100,-,-)$ | $3,3,3,4,5$ | $778,758,737,715,695$ |
| $w=3,d=9,10,11$ | $(27250,12000,2300,4800,-)$ | $7,8,8$ | $765,740,715$ |
| $w=3,d=8$ | $(27111,11709,1840,4929,F)$ | $6$ | $749,748,746,742$ |

For the last row use $F=35200,35000,34250,33600$ respectively when the actual maximum of $t+x$ is $8+r$ with $r=0,1,2,3$. This exhausts the range because $x\le I\le3$. Use primes for the smaller space after subtracting the **actual** maxima. Set $B_0=N-N'$ and $q_z=(m+\iota(b_0-z))_+$. The sufficient test, for every possible site order $z$, is
$$
 B_0[(m+b_0\iota)A-\iota(\delta+\gamma)]+N'\delta-D(J-J')
      -n[R(q_z)-R'(q_z-z)]>0 .                                    \tag{1}
$$

Indeed, in the absence of a proper section vanishing on these witnesses the evaluation kernel over the function field consists exactly of the multiples. Take $B_0$ independent evaluation rows. Their maximal minors are a common rational function times complementary multiplication minors up to signs. Primitivity gives injectivity of multiplication modulo every finite prime, so the ratio is polynomial. Taking a minor of full rank on the top weighted multiplication gives ratio degree at most $D(J-J')-N'\delta$, as in [the determinant comparison](mca-signed-minor.md). At a site of order $z$, multiplication embeds the smaller chart image with cutoff $(q_z-z)_+$ into the ordinary image. The marked evaluation rows annihilate these multiples. A unit complementary minor and Smith reduction give order at least $q_z$ times the number of marked rows at that site less the difference of ranks. Sum over sites using $\sum_{\rm marks}\nu_y(f)\le\delta+\gamma$ to obtain the contradiction in (1).

Both endpoints $h=d,631$ give $B_0>0$ and $N'\ge\iota B_0$. Use $\delta=\max(4,d)D$ as lower bound. All scalar multiplicities are affine in $h$ since even $H-631$ exceeds the total jet cap. Check the endpoints at every integer order through the first $q_z=0$, after which both ranks are zero. The least floor after dividing (1) by $mB_0$ is 29662.

For $w=3,d\le7$ use instead [the independent order-two equation](mca-mixed-orders.md) at
$$
 (m,W,L,H,V)=(1186000,542203,256140,134954000000,1615879).
$$
For $j$ the second exponent, put $x=i+j$ and
$$
 M_j=\min(t,\lfloor(3V-2m-t)/2\rfloor,W-j,3L-2j),\qquad q=M_j-x.
$$
Use $0\le t\le V,\ 0\le j\le L,\ j\le x\le M_j$. The extra gain is
$\min(q,L-j,W-2j-q,\lfloor(3L-3j-q)/2\rfloor)$, denoted $a$ here. The two independent sums for
$$
 \sum (H+1-t)\big[mA-Dt-n(m-t+x-q-a)_+\big]
$$
both give $27859117948862222682885856409760>0$. One sums the piecewise polynomials as in the cited proof. For the other, count all feasible $q\ge0$ with $1\le r\le m-t+x-q$ and $r>a$, then subtract those with $q+1$ still feasible, leaving $r,a$ tested at $q$. This enforces the maximal $q$ exactly. The resulting section vanishes on the witnesses by degree and contact, and is proper since it does not use the third derivative.

## 4. The cost of the last section

Use the free coordinates on the open graph of $f=S U_3+R_0$ with $S\ne0$. For a signed section substitute $-R_0/S$ for $U_3$ and clear $S^L$. This is nonzero by irreducibility and nondivisibility, with caps at most
$$
 (H+630L,\ V+(d-1)L,\ W+(w-3)L).
$$
For index four and three respectively the upper triples are $P_4^*=(1001323000,37750,11800)$ and $P_3^*=(1001449000,50250,12000)$.

For reference write the [normalized volumes](mca-hilbert-cuts.md#2-hilbert-differences) as
$$
 P_4(a,b,c)=3c^2(2ab-b^2-ac)+7c^4/8,\quad
 P_5(a,b,c)=\big[360(2ab-b^2)c^3-330ac^4+85c^5\big]/216.
$$
For the signed sections use $Y=(630,5,2)$ and $(630,10,1)$ respectively. With $D_0=\partial_X+U_1\partial_{U_0}+U_2\partial_{U_1}$ the numerators of $U_{3+i}=N_i/S^{i+1}$ satisfy
$$
 N_0=-R_0,\qquad N_{i+1}=(S D_0-R_0\partial_{U_2})N_i-(i+1)(D_0 S)N_i .
$$
Here $S$ is independent of $U_2$. Each step adds at most $Y$ since $D_0$ raises index by at most one and $\partial_{U_2}$ saves $(1,1,2)$. Clear the four terminal tests at $k,\ldots,k+3$. They fit $(k+4)Y$. Embed at $Y$ when its index is two and at $2Y$ when its index is one. The first Hilbert difference and the terminal argument below give price
$$
                   \left\lceil (k+4)^3 D_{P_w^*}P_4(Y)/4\right\rceil ,
$$
where $D_u$ denotes directional differentiation. The cubic scaling from doubling the embedding cancels the corresponding halving of the test degree.

### Changing the second coordinate

For $w=3$ write $f=S U_3+B U_2+C$. Here $S$ depends only on $Z,u=U_0$ over the function field, and $B,C$ only on $Z,u,v=U_1$. Choose $a\ge h-1,b\ge d-1,a>b\ge2$. Take
$$
 z=S U_2,\qquad Y=(a,b,1),
$$
keeping ordinary degrees for $Z,u,v$ and assigning $z$ the triple $(a+1,b+1,2)$. This is an invertible change on $S\ne0$. With $D_*=\partial_X+v\partial_u$ and $E=D_*S$, the graph derivation multiplied by $S$ becomes
$$
 \mathcal T=S D_*+z\partial_v+\big((E-B)z-S C\big)\partial_z .
$$
Indeed $z'=EU_2+S U_3$. Each term of $\mathcal T$ adds at most $Y$. In particular $E,B$ fit $Y$ and $S C$ fits $(2a+1,2b+1,3)$. Starting with $P_1=v$ we have
$$
 U_r=P_r/S^{r-1},\qquad P_{r+1}=\mathcal T P_r-(r-1)E P_r .
$$
Thus $P_r$ fits $rY$. The independent section of §3, cleared by $S^L$, remains nonzero and has caps $p_*=(H+aL,V+bL,W)$. A term of second exponent $j$ pays $j(a,b,0)$ for the change and $(L-j)(a,b,0)$ for clearing.

Use the embedding by monomials of caps $2Y$. Products give every dilation. Distribute $z$ letters first, at most one per box, then $v$ letters up to index two, then $u$, then $Z$. Each distribution meeting the index bound fits the jet bound before the $u$ letters. Total capacity left in each box dominates remaining jet capacity since a $z$ uses an extra $a-b$ of total degree. For variable caps $(h',d',w')$ near $Y$ keep the weights fixed. With exponents $i,j$ of $v,z$ put $x_0=h'-i-(a+1)j$ and $y_0=d'-i-(b+1)j$. The normalized volume is
$$
 P(h',d',w')=24\int_{i,j\ge0,\ i+2j\le w'} y_0(x_0-y_0/2)\,di\,dj .
$$
Here $x_0>y_0>0$ on the simplex at $Y$ by checking the three vertices. The exact inner lattice count is $(y_0+1)(2x_0+2-y_0)/2$. For the first Hilbert difference, the generating function of the sum of $i^r j^s$ over $i+2j\le w'$ has factors $(1-t)^{-1},\sum i^r t^i,\sum j^s t^{2j}$. The pole at $-1$ has order at most $s+1$. Including the coefficient of degree at most $2-r-s$, its contribution grows at most quadratically. Thus the cubic term in the difference for a fixed cap shift comes from the derivative of $P/24$. Injective multiplication by the section from caps $2mY-p_*$ removes that many monomials from the restriction to its hypersurface. The degree after closure is at most $D_{p_*}P(2Y)/4$.

The first two gradient entries integrate $24y_0$ and $24(x_0-y_0)$ on the triangle of area $1/4$. On $i=1-2j$, the lengths are $(a-1)(1-j)$ and $(b-1)(1-j)$, giving
$$
 \nabla P(Y)=\left(5b-3,\ 5(a-b),\ \tfrac72(b-1)(2a-b-1)\right).
$$
The terminal degree is $(k+4)/2$. The resulting price is
$$
 C_*(a,b)=\left\lceil (k+4)^3\,\nabla P(Y)\cdot p_*/4\right\rceil .         \tag{2}
$$
At $b=6$ the scalar coefficient in this gradient falls from 33 to 27, with the clearing cost included in $p_*$.

### Why three terminal cuts suffice

Use [fixed-scalar rank and persistence](mca-third-quotient.md#rank-three-and-the-last-curve) as in [Hilbert cuts §3](mca-hilbert-cuts.md). At a regular strictly assigned witness the first three terminal tests have rank three with scalar fixed on the ambient graph. The change of coordinates and multiplication by units preserve this. No surface through a retained point can be common to all tests. Cut generically and properly on retained components down to curves. A common curve through a witness agrees locally with the smooth curve of the first three tests. The fourth ensures persistence and hence at least $k$ common agreements. The original nonjoint sets then bound the number of labels by $n-A+1$. In the rescaled embedding a varying scalar gives degree at least $2a$ from scalar powers, enough with one remaining cut since $a(k+4)\ge n-A+1$. The ordinary embeddings have at least the same required degree. A constant scalar costs one label. Other curves take a proper cut. This uses regularity of the assigned factor alone.

## 5. All discarded factors share one degree allowance

Put $\theta=kn/A,\ B_1=2\theta+1,\ B_2=3\theta^2+B_1,\ C=4k^3+2B_2$. For a factor with actual triple $r$ fitting the body $l$ and proper section of upper caps $u$, use the row vector
$$
            J(l,u)\cdot r=C\,D_rD_u P_5(l+(0,0,2))/20 .
$$
This is the two-difference bound of [Hilbert cuts §2](mca-hilbert-cuts.md#2-hilbert-differences), followed by [the individual chain estimate](mca-quarter-minor.md#3-degree-accounting-by-individual-chains). The first direction must be the actual triple. A section produced from a larger product need only fit $u$. Only the assigned irreducible factor and its chain must fit the body with two additional index units.

In detail, apply [higher variations §§1–2](mca-higher-variation.md) on each component of the intersection. Keep the strict factor for that assignment. Remove the proper boundaries of the active separant in its jet derivative chain and of a minimum-order generically nonzero jet partial of the strict factor. Each is a hyperplane section in the base embedding. The lower-dimensional descent bounds each boundary by $B_2$ times the base degree. On the remaining open the graph has degree at most four times that degree. The compatibility and lower-partial tests fit because $7l_1<k$. Fixed-scalar rank and persistence give three degree-$k$ cuts, with $kl_1\ge n-A+1$ paying for common curves. This accounts for $C$. In all bodies used here $l_1>l_2>l_3+2\ge3$. The same estimate is conservative on regular removals.

For order at most two let $(a,b,c)=(1826,92,40)$ and write
$$
 Q_0=2ab-b^2,\quad Q_1=3c(Q_0-ac)+c^3,\quad
 R_0=24a+Q_0B_1+Q_1B_2 .
$$
Order zero and one use the two respective lower-dimensional bounds on the components of their squarefree products. The scalar roots of the chain ends and the pure scalar factors fit in $24a$ since there are at most ten individual third-order chains, three lower orders and the scalar product. For order two one may charge $C P_4(a,b,c)$, since its squarefree product fits one hyperplane. Alternatively charge the individual first differences $C D_rP_4(a,b,c)/4$ on its irreducible factors. They add by linearity, and all individual chains fit this same embedding. This alternative will let us share the original degree allowance.

### Ordinary branches

Write $\mathcal L(l,u)=\lceil J(l,u)\cdot l\rceil$. Use the whole entry triple in each round for now. With $v_0=(1826,92,38)$ a common upper bound through Middle is
$$
 \lceil R_0+C P_4(a,b,c)\rceil
 +\mathcal L(v_0,(2250,114,46))+\mathcal L(g,g)
 +\mathcal L(g,(5000,231,94))+\mathcal L(v,(154000,1907,784)).
$$
All vector entries are positive. The second $\mathcal L$ term pays the Bridge exit separately. Adding just the applicable final price gives these totals.

| Outcome | Final payment | Total |
|---|---|---:|
| Last removes the factor | $\mathcal L(y,(12000000,8174,3360))$ | 35542734182535106104294303298452423670 |
| Index four | signed, $P_4^*$ | 29748277782355799466307979454234175145 |
| Index three, $d=8,\ldots,11$ | signed, $P_3^*$ | 28231299084107033573681758020308949545 |
| Index three, $d\le6$ | $C_*(630,5)$ | 141696525775949400492571887192126348377 |

An empty stage needs no payment. In particular an empty final stage is covered by these totals.

### Degree seven and index three

Let the survivor have triple $(h,7,3)$, $7\le h\le631$. It was present through every removal. All other factors together have actual triples summing to at most $(1826-h,85,35)$. This includes the lower-order factors. The following are upper vectors in units of $10^{30}$, rounding **each summand** up. Use $Z_*=J(g,g)$ for singular assignments at the exit.

| Charge | Height | Jet degree | Index |
|---|---:|---:|---:|
| $J((1819,85,35),(1950,92,38))$ for Replacement | 1486 | 37627 | 197326 |
| $J((1819,85,29),(2250,114,46))$ for remaining Bridge removals | 1255 | 30288 | 190988 |
| $Z_*$ | 81 | 2039 | 15487 |
| $J((1147,44,12),(5000,231,94))+Z_*$ for Early | 349 | 9679 | 70087 |
| $J((624,18,5),(154000,1907,784))+Z_*$ for Middle | 312 | 14626 | 89127 |
| $C\nabla P_4(1826,92,40)/4$ for order two | 107 | 2576 | 8130 |

The bodies for Early and Middle subtract the minimum survivor triple $(7,7,3)$ from the respective entry bounds. Bridge factors of index at least 30 use Replacement. Every other nonsurvivor price, including the possible singular exit cost for a later removal, is dominated coordinate by coordinate by the first vector. A factor left at exit with no regular assignments uses only $Z_*$. There cannot be another Last factor. The survivor itself pays its own exit cost and (2) with $a=h,b=6$ for regular witnesses. Since $R_0<10^{30}$ we obtain
$$
 M\le10^{30}\big[1+(1486,37627,197326)\cdot(1826-h,85,35)
                      +(81,2039,15487)\cdot(h,7,3)\big]+C_*(h,6).
$$
This is affine in $h$ since $(k+4)^3$ is divisible by eight. At the two endpoints the bounds are respectively
$$
 153835156310587186894618816741069209640,\qquad
 153964016710573627835468636394355630120 .
$$
Both and all ordinary totals are below the minimum budget
$154095187621958656428822154526901524485$.
This proves the claimed safety result.

## 6. Verification boundary

~~~sh
python3 -B scripts/probes/probe_mca_pooled_degrees.py
./scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaPooledDegrees.lean
~~~

The [arithmetic verifier](../../../scripts/probes/probe_mca_pooled_degrees.py) uses direct sums on the mixed profiles, exact lattice counts for the other ranks, and a second calculation of the order-two surplus. It tests every signed case, all division losses and the full price comparison. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaPooledDegrees.lean) checks the coordinate identity, gradient arithmetic, signed slope, degree aggregation, order-two surplus given the lattice sums and the final numerical implication. The interpolation, geometry, lattice-count inputs and their assembly into the statement about all grids remain written arguments.
