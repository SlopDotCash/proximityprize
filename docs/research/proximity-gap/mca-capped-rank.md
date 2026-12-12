# A cap on the third derivative in Grand MCA

At length $n=2^{30}$, on every injective grid over any prime field at least as large as the BLS12-381 scalar field, at every positive width and tolerance $2^{-128}$, the following are computer-assisted written bounds.

| Rate | Sufficient agreements $A$ | Safe through $n-A$ | First failure at least | Gain |
|---|---:|---:|---:|---:|
| 1/4 | 486,422,224 | 587,319,600 | **587,319,601** | 8,839 |
| 1/8 | 322,336,000 | 751,405,824 | **751,405,825** | 147,511 |
| 1/16 | 214,390,000 | 859,351,824 | **859,351,825** | 210,000 |

The comparisons are with [the two Hilbert differences](mca-hilbert-cuts.md) at quarter rate and [the separant calculation](mca-separant.md) at the two lower rates.

## Why cap the last jet?

A polynomial with large powers of the third derivative is expensive twice. Its local Taylor expansion contributes conditions near the top of the index range. If the surviving factor is linear in that derivative, substituting its rational value can introduce a large denominator. Restricting the exponent changes both costs. There is also a loss of global dimension, so the sign of the improvement needs a calculation.

A tempting shortcut is to drop the unwanted monomials from the earlier histogram. That would retain some cancellations whose partner monomials have just been deleted. Instead we compute the band endpoint under the extra cap. We also distinguish how rapidly the last exponent falls when dividing by a linear or quadratic factor, and carry the same cap into two terminal degree estimates. The three rates use different parts of this argument.

Work over $K=\mathbb F_p(X)$ in $Z,U_0,\ldots,U_3$. As in [the third-order argument](mca-third-quotient.md), project to scalar witnesses, keep the full nonjoint support for badness and select $A$ hits for contact. Use the strict assignment, exceptional estimate (1) of [higher variations](mca-higher-variation.md) and regular-factor deletion procedure of mca-adaptive-contact.md. Write $k=n/r$ for rate $1/r$, $D=k-1$, $\gamma=A-D$. The actual maxima of total scalar-plus-jet degree, jet degree, index and exponent of $U_3$ on a retained factor are $h,d,w,a$. The index weights on jets are $0,1,2,3$. The fourth cap $a$ is crucial on **both sides** of a quotient comparison. Write $\delta$ for the maximum of site degree plus $D$ times jet degree. These five maxima are individually additive on products by multiplying highest parts. Regular factors have $a\ge1$, $w\ge3a$, $h\ge d\ge\lceil w/3\rceil$ and $\delta\ge dD$.

## 1. Local rank with four caps

Write the exponents in $Z,U_0,U_1,U_2,U_3$ as $c,s,i,j,l$. Set
$$
 x=i+j+l,\quad t=s+x,\quad I=i+2j+3l,\quad z=j+2l.
$$
Under $C=(H,V,W,L)$ allow $c+t\le H,t\le V,I\le W,l\le L$.

For a site $y_0$, using $C_3$ for one of the free local coordinates, set $X=y_0+T$ and
$$
 U_0=L_{y_0}(Z)+TP-T^2B+T^3C_3-T^4E,\qquad U_1=P,\quad U_2=2B,\quad U_3=6C_3
$$
where $L_{y_0}$ is the received affine line. Allow arbitrary nonnegative powers of $X$ in the local source. Translation of $X$ and recentering $U_0$ by the line preserve this source in both directions since losing a zeroth jet allows one extra scalar power, while $x,I,l$ stay fixed.

**Formula.** With $u=s$, $e=W-I$, $f=L-l$, put
$$
 G=\min\left(3u,2u+f,3e,2e+f,e+i+j,e+i+f,
 \left\lfloor\frac{6e+3i}{4}\right\rfloor,
 \left\lfloor\frac{4e+2i+f}{3}\right\rfloor\right).
$$
Summing over the allowed jet quadruples, the image dimension modulo $T^m$ is exactly
$$
 R(m;C)=\sum (H+1-t)(m-s-G)_+. \tag{1}
$$
For the global source of strict weighted degree $b+Dt<M$, with $b$ the exponent of $X$, its dimension is
$$
 S(M;C)=\sum(H+1-t)(M-Dt)_+.
$$
Equation (1) bounds a restricted local image from above. The exactness used for local subtraction below concerns the enlarged images.

### Proof of (1)

After recentering by the line, distinct $t,c$ are independent. Apply the [band theorem](all-order-taylor.md) with three indices, last index cap $L$, and total degree $t$. The rank identity for the two projections below is proved in [TaylorHilbert.swap_rank](../../../ArkLib/Research/ProximityGap/Frontier/TaylorHilbert.lean).

Here are the band details, including the effect of the extra cap. In this degree, rescale by $T^a/a!$ on jet $a$, with $a=0,1,2,3$. The four inputs become $H_0,H_1,H_2,H_3$ whose images after extracting $T$ are
$$
 P-TB+T^2C_3-T^3E,\quad P,\quad TB,\quad T^2C_3.
$$
The partial alternating sums $V_a=\sum_{j'=0}^a(-1)^{j'}H_{j'}$ have respective lowest terms $P,-TB,T^2C_3,-T^3E$. The change of basis preserves $I\le W,l\le L$ in both directions, as it only lowers jet indices. In the output, the lowest forms of different $V$-monomials are independent. In a block $y=I-b$ the input projection discards weights below $y$ in $H$ and the surviving output consists of weights below $M'=m+y-t$ in $V$. Distinct blocks have disjoint outputs by the power of $T$ minus the output index.

Write $A_y,B_{M'}$ for the two low-weight projections on the full capped homogeneous space. Rank on $\ker A_y$ is
$$
 \operatorname{rank}B_{M'}-\operatorname{rank}A_y+
 \operatorname{rank}(A_y|_{\ker B_{M'}}).
$$
The last term is the weighted evaluation rank on the band
$$
 t\ge x_1\ge x_2\ge x_3\ge0,\quad x_3\le L,\quad M'\le x_1+x_2+x_3\le W
$$
in integers. Indeed, dehomogenize at $H_0=1$ and use $V_a/V_{a-1}-1$ as weighted coordinates near the origin. Their first terms are $(-1)^a H_a$, and a $V$-monomial gives a product of binomial expansions with exponents the suffix sums $x_a$. The change preserves the minimum weight filtration. Projection into the unrestricted low-weight coefficient space has the same rank because the $H$ expansion already satisfies the caps. The weighted evaluation theorem of `all-order-taylor.md` counts the compressed points $(i,j,l)$ of weight $I<y$. For $M'\le0$ take the full compressed set and for $M'>W$ the empty set.

To see the maximum band endpoint explicitly, take a triple with $x\le t,I\le W,l\le L$. Write $M'=z+g$. In the recursion of §2 of the band theorem, the second auxiliary integer is $a_2=(g-e-i)_+$ and we require $a_2\le f$ and $M'\le W-l$. The first auxiliary integer can be at most $v=\min(u,e-a_2)$. Its feasibility is exactly
$$
 v\ge a_2,\quad v+\min(v,f)\ge g-e+a_2,\quad 2v+\min(v,f)\ge g .
$$
The middle inequality follows from the last since $v\le e-a_2$. Expanding the last gives $g\le 3u,2u+f,3e,2e+f$ and $4g\le6e+3i,\ 3g\le4e+2i+f$. These imply $a_2\le v$ because $g-e-i\le g/3$ for $g\ge0$, while $g<0$ gives $a_2=0$. The two preliminary tests give $g\le e+i+f,e+i+j$. Thus the full compressed set at zero consists of exactly the allowed triples and membership persists up to $M_*=z+G$ inclusive. These conclusions also follow for negative $g$ directly.

Compression preserves cardinality at each positive band endpoint. Summing over all such endpoints yields $\sum M_*=\sum I$ within the layer. Summing the projection formula over all integer shifts $y$ gives, per triple, $m-t+(M_*-I-m+t)_+$ before summing over triples. This follows by differencing the two half-lines $I<m+y-t$ and $I<y$, then counting $I<y\le M_*-m+t$. By equality of the sums we can replace this expression in the total by $(m-t+I-M_*)_+=(m-s-G)_+$. This proves (1). Dropping the last cap and tilt recovers `mca-third-flags.md` §1.

For computation introduce an integer $1\le r\le m-s$. Count all six coordinates $(i,j,l,s,r,c)$ under the caps and subtract the count also obeying $r\le G$. The eight tests in the minimum are linear after clearing denominators. The [Brion calculation](brion-bands.md) with the same perturbation and a common specialization on all cones gives the difference exactly. This handles an active $V$ bound, which matters on the quarter-rate Short row.

## 2. Contact tests

For the pending primitive squarefree product let $g_y$ be its contact at a site and $J_0$ the $A$ selected sites of a pending witness. The evaluated separant and single-factor triple commutator of [the contact proof](mca-adaptive-contact.md) §§1,3 give $\delta\ge4D$ and
$$
 \sum_{J_0}g_y\le\delta+\eta,\qquad \eta=\gamma
 \quad\text{or, for one factor, }\eta=\lfloor(\delta-4D)/3\rfloor .
$$

**Uniform rows.** Set $V=\lfloor(mA-1)/D\rfloor$ and $\Sigma=S(mA;C)-nR(m;C)>0$. Each corner $(x,y,z,r_0,a_0,\eta)$ means lower bounds $h\ge x,d\ge y,w\ge z,\delta\ge T=\lfloor r_0D\rfloor,a\ge a_0$, and a valid contact excess $\eta$. Require
$$
 \Sigma > \eta\sum_{j\ge1} N(H-jx,\min(V-jy,\lfloor(mA-1-jT-(j-1)\eta)/D\rfloor),W-jz,L-ja_0).
$$
Here $N$ counts the monomials excluding site powers. Negative caps give zero. For $N$ and $S$ subtract the ordinary count shifted by extracting $U_3^{L+1}$, including the cutoff shift $D(L+1)$ for $S$. The standard division telescope subtracts actual caps at each step and uses contact $(m-jg_y)_+$. If all solutions are multiples, divide by the product using primitivity and restore the stricter cutoff $mA-j(\delta+\eta)$ at a loss bounded by the indicated term. Termination follows from positive index, forcing a proper cut on some factor. Recompute on the reduced product. This proves the test also for $a_0=2$.

**Adaptive rows.** In the next formulas $i$ denotes a slope. Set $r_g=(m+i(b-g))_+$, $M=(m+ib)A-i(\delta+\eta)$ and $C'=C-(h,d,w,a)$. Use the actual exponent $a$ throughout, including $a=2$ at sixteenth rate. Test
$$
 S(M;C)-S(M-\delta;C') >
 n\max_{g\ge0}\big(R(r_g;C)-R(r_g-g;C')\big).
$$
Multiplication by the factor embeds the reduced local image by contact additivity. Imposing membership in that subspace costs at most the right side. The subtracted source counts all forbidden multiples by primitivity and exact additivity. At a witness the local multiples vanish and the contact orders sum to at least $M$, forcing identical vanishing by the strict cutoff. This gives the required proper auxiliary.

For the first adaptive eighth-rate row use $\eta=(\delta-4D)/3$ without flooring, with $3\mid i$. Otherwise use $\gamma$. On $[u,v]$ the cap $V=\max(m+ib+W+d_0,\lfloor(M(u)-1)/D\rfloor)$ suffices since $\delta\ge dD$ and any positive local contribution has $s<r_g$. Check $H-h_1\ge V$ and $M(v)-v>DW$. Only $0\le g\le\lfloor(m+ib-1)/i\rfloor$ matter. At each fixed $g,\delta$ the comparison is affine in $h$, so use both endpoints.

For the continuum check, sum the source through $t=W$ exactly. For $X=M/D-W$, $C_0=H+1-W$ and $N_0$ allowed positive-jet triples, the remaining sum equals
$$
 DN_0 X(X-1)(3C_0-X-1)/6+
 DN_0\theta(1-\theta)((C_0-X)/2+(2\theta-1)/6),
 \qquad\theta=X-\lfloor X\rfloor .
$$
This follows by summing $(X-j)(C_0-j)$ through $\lfloor X\rfloor$. The second term is in $[0,DN_0(C_0+1)/8]$ since $0\le X\le C_0-1$. Drop it in the first source and use its own upper bound in the second. The result is cubic in $\delta$. Its four Bernstein coefficients on the interval are all strictly above the local bill. The verifier reconstructs them from the values at $0,1/3,2/3,1$ in the rescaled interval. The degree-nine quarter auxiliary retains the exact comparisons at the changes of the floor function.

## 3. Degree costs

### Linear equation and a proper auxiliary

Suppose $a=1$ and $w=5$ or $6$. Let $f=S U_3+F$ be the assigned irreducible factor, $S,F$ independent of $U_3$, with $S\ne0$ at each selected point. Let $Q$ be a proper auxiliary on it, with upper caps $u=(H,V,W)$. Take $g_*=(h_1,d_0,w)$ bounding the actual three caps, and $\ell=(h_1-1,d_0-1,w-2)$. The charge used here is

$$
 \boxed{\left\lceil (k+2)^3 J_5(\ell;g_*,u)\right\rceil},
 \qquad J_5(\ell;g,u)=D_gD_uP_5(\ell)/20 ,
$$

where $216P_5(b,v,c)=360(2bv-v^2)c^3-330bc^4+85c^5$. This combines the linear recurrence of mca-hilbert-cuts.md §3, extended to linear index six by the calculation below, with the **two** Hilbert differences of mca-hilbert-cuts.md §2.

Indeed put $D_0=\partial_X+\sum_{j=0}^2 U_{j+1}\partial_{U_j}$ and $J=D_0 f$. On the open $S\ne0$ the fourth jet is $-J/S$ and the ambient total derivative is $D_0-(J/S)\partial_{U_3}$. This is the usual regular graph in a chart isomorphic to the hypersurface. For $Y_{3+i}=N_i/S^i$ we have
$$
 N_0=U_3,\qquad N_{i+1}=S D_0N_i-J\partial_{U_3}N_i-i(D_0S)N_i.
$$
Here $D_0$ raises index by at most one and preserves the other two caps as upper bounds. The partial in $U_3$ saves $(1,1,3)$ and $S$ has the same saving relative to $f$. Each step therefore adds at most $\ell$. Since $(1,1,3)\le 2\ell$, all four terminal numerators $Y_k$ through $Y_{k+3}$ after clearing denominators fit $(k+2)\ell$. This argument would miss a derivative of $S$ if $f$ were quadratic in $U_3$.

Embed once by **all** monomials under $(k+2)\ell$. At a large multiple of this cap the kernel on $f=Q=0$ contains both multiple spaces. In their overlap $fB=QC$ implies $C=fT$ by coprimality. The cap bound on $C$ and the actual caps $g$ of $f$ then bound $T$ by the cap with $u+g$ subtracted. This gives the second difference with actual $g$ and upper $u$. The Hilbert leading term calculation in mca-hilbert-cuts.md §2 gives degree at most $J_5((k+2)\ell;g,u)$ for the closures of the affine components. All rows lie in the strict chamber $\ell_1>\ell_2>\ell_3\ge3$. The verifier tests positivity on the three unit vectors in the $g$ argument before enlarging it to $g_*$. Homogeneity now gives the displayed price. No decomposition of lattice points into slots is required.

The intersection on this open has dimension three when nonempty. Use the fixed-scalar rank and persistence argument of mca-third-quotient.md and mca-hilbert-cuts.md §3 in the ambient regular chart. A component of dimension at least two through a selected point cannot lie in all four terminal equations since the first three cut a smooth local curve. Generic combinations over infinite $K$ thus give proper cuts on retained components, also for singular auxiliary sections. A final curve either admits another proper cut or agrees locally with that curve and gives at most $n-A+1$ bad labels by persistence. Its degree covers these labels if scalar varies by the scalar powers through $(k+2)(h_1-1)\ge n-A+1$. Constant scalar costs one label. These are hyperplane cuts, so no additional degree factors occur.

For general removals with summed caps $g_*=(x,y,z)$ use the Segre estimate from mca-hilbert-cuts.md §3,
$$
 \left\lceil4k^3J_5((x,y,z+2);g_*,u)\right\rceil .
$$
Apply the two differences to each removed factor using its own proper auxiliary. The fourth jet as a projective line increases the degree by four, the graph is a proper Segre hyperplane on the regular open, and three remaining degree-$k$ sections suffice. Positivity and linearity in actual $g$ allow summing before rounding. For comparison row four in the eighth-rate table would cost $81776119703930160934183234450653620907$ by this rule, whereas the linear formula gives $4629159898672380739667275703979346667$.

### Direct linear and quadratic equations

For a single factor with actual $g=(h,d,w)$ and $5\le w\le9$, put
$$
 e=(1,1,3),\quad s=g-e,\quad
 c=w-2,\quad b=\max(d-1,c+1,6),\quad
 \ell=(\max(h-1,b+1,\lceil(n-A+1)/k\rceil),b,c).
$$
Here $b,c,s$ are embedding parameters. If $a=2$ we only need $w=6,7$. Use the [quadratic separant](mca-separant.md) and the cost
$$
 \left\lceil(k+1)^4\left(D_g P_5(\ell)/5+D_gD_s P_5(\ell)/20\right)\right\rceil .
$$

For $a=1$ the displayed recurrence for $N_i$ above adds at most one power of $U_3$ per step. Indeed $S$ is independent of $U_3$, $D_0$ adds at most one power, $J$ has degree at most two and the partial removes one. Thus the terminal equations fit $(k+1)\ell$ with exponent at most $k+1$.

At $r=m(k+1)$ write $M(u)$ for the unrestricted five-variable population up to caps $u$. At degree $m$ of the embedding, subtract the forbidden ambient monomials divisible by $U_3^{r+1}$, then restore the forbidden multipliers of $f$ divisible by $U_3^r$. The net subtraction is exactly
$$
 M(r\ell-(r+1)e)-M(r\ell-g-re)
 =M(r(\ell-e)-e)-M(r(\ell-e)-e-s).
$$
This applies to the full filtered quotient bounding the Hilbert function, since all four degrees of a product add. For $c>3$ the smaller body stays in the strict chamber. At $c=3$ both counts are zero. The [first difference estimate](mca-hilbert-cuts.md) now gives
$$
 \left\lceil(k+1)^4\left(D_gP_5(\ell)-{\bf1}_{c>3}D_sP_5(\ell-e)\right)/5\right\rceil.
$$
The same scalar powers and terminal cuts remain available. For $w=3,4$ use [low-index elimination](mca-higher-variation.md) (4).

## 4. Quarter rate

Use $A=486422224$, $D=268435455$, $\gamma=217986769$. Keep the two cases, strip corners and ordinary degree-nine comparison of mca-hilbert-cuts.md §3–4, with the following changes. Primary uses $(m,W,H,L)=(60,46,1936,12)$ and Short uses $(12000,9870,192000,2700)$. Both omit the tilt. For Short the rank must retain $V=21744$ since $m+W-1=21869$ exceeds it. Early, Middle and Tall are unchanged at $(119,92,3500),(900,702,54000),(6000,4710,5400000)$ without extra caps.

The surviving degree-ten rows use $150\le h\le175$, $w=4$, $d_0=10$, $a=1$, and
$$
 (m,W,H,L,b)=(3500000,2915646,152500000000,823002,6).
$$
For $q=D+5A=2700546575$ the closed intervals $[10D,q]$ and $[q,11D]$ have $(i,V)=(174250,7461156)$ and $(165000,7405656)$ respectively. The minimum Bernstein margin at $h=150$ is at $q$ in both, with integer part $8741022721192668552969789785338454654$. The local maximum occurs at $g=6$.

Use the eliminated chart of mca-adaptive-contact.md §4. The separant of an index-four linear factor is independent of $U_2$. Since the auxiliary has $U_3$ exponent at most $L$, substitution $U_3=-F/S$ only needs clearing by $S^L$. Replacing one copy of $U_3$ by $F$ adds at most $(174,9,1)$, as does multiplication by one extra separant. The cleared equation is nonzero by nondivisibility. Thus use $(k+4)^3\lceil D_{u'}P_4(174,9,2)/4\rceil$ with $u'=(H+174L,V+9L,W+L)$ by the directional derivative calculation in mca-hilbert-cuts.md §3.

If the surviving factor has $w=4,d\ge10,h\ge146$, reserve $(146,10,4)$ from the actual primary caps before pricing Early and use summed caps $(640,34,10)$ for Middle. This is exactly the reservation in mca-hilbert-cuts.md. The first verification pass checks a superset of the final cases and includes the direct maximum at $(149,10,4)$. In the complement, including an empty remainder, take the ordinary charges and exclude only this reserved region. The complementary direct maximum is at $(145,10,4)$. The two degree-ten rows are absent from this pass. Both retain the degree-nine row and all 14 strip tests.

## 5. Eighth rate

Use $A=322336000$, $D=134217727$, $\gamma=188118273$. The complete uniform rows follow.

| Role | $m$ | $W$ | $H$ | $L$ | $V$ |
|---|---:|---:|---:|---:|---:|
| Primary | 67 | 64 | 3250 | 16 | 160 |
| Early | 121 | 118 | 5000 | 30 | 290 |
| Middle | 1200 | 1200 | 45000 | 300 | 2881 |
| Peel | 2200 | 2112 | 220000 | 528 | 5283 |
| Tall | 12000 | 11280 | 20000000 | 2820 | 28819 |
| Quadratic | 24000 | 21960 | 100000000 | 3800 | 57638 |
| Short | 6000 | 6060 | 112000 | 1515 | 14409 |

Unless given, $a_0=1,\eta=\gamma$. Early and Middle enter bodies $(1170,57,18)$ and $(560,32,12)$. For a body $(x,y,z)$ the actual index target is $z-2$. Use corners $(x+1,1,3,4),(y+1,y+1,3,y+1),(j,j,z-1,\max(4,j))$ where $j=\lceil(z-1)/3\rceil$. These cover every failure to enter the body. Peel uses $(3,3,8,4)$ to leave $w\le7$. The exceptional embedding is $(3250,160,66)$. The summed factor caps for Segre removals at Early, Middle, Peel are respectively $(3250,160,64),(1170,57,16),(560,32,10)$.

If the remainder contains two factors, their indices are $(3,3)$ or $(3,4)$. Use the direct low-index price (4) of mca-higher-variation.md individually. For the mixed pair the prefix maximum over height and degree left over after the index-four factor gives an upper bound by additivity. This also covers a lone index-four factor by allowing zero leftover price. Two copies of the largest index-three price cover one or two such factors. What follows concerns **one** remaining factor.

Set $P=D+3A$, $Q=D+4A$, $T=\lfloor35D/2\rfloor$. The following adaptive rows all have $a=1$. The first uses the low cutoff of §2. The first four cover $4D\le\delta<13D$ at index six. Row five suffices for index five.

| $w$ | $h$ | $d_0$ | inclusive $\delta$ | $m$ | $W$ | $L$ | $H$ | $i$ | $b$ | $V$ |
|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 6 | 2–560 | 9 | $4D,P$ | 120000 | 99700 | 27300 | 800000000 | 4893 | 4 | 315622 |
| 6 | 2–560 | 9 | $P,9D$ | 120000 | 99700 | 27300 | 800000000 | 4893 | 4 | 288190 |
| 6 | 2–560 | 11 | $9D,Q$ | 120000 | 106250 | 29360 | 3500000000 | 5085 | 5 | 296359 |
| 6 | 2–560 | 12 | $Q,13D-1$ | 120000 | 106250 | 29360 | 3500000000 | 4787 | 5 | 288190 |
| 5 | 2–301 | 17 | $15D,T$ | 120000 | 127500 | 33000 | 2100000000 | 5565 | 7 | 290469 |

The break at $Q$ matters because $(Q+\gamma)/A=5$. Both extreme heights in the third and fourth rows maximize the local bill at $g=5$. The slopes on opposite sides permit different cutoffs away from this contact.

The remaining branches are as follows.

* At seven use Tall with $(3,3,7,7)$ at or above $7D$ and $(3,3,7,4,1,D)$ below $7D$. At six use Tall with $(2,2,6,13)$ if $\delta\ge13D$. Below $13D$ one has $d\le12$. Use the first four adaptive rows for $a=1$. For $a=2$ use Quadratic with $(2,2,6,8,2,\gamma)$ at and above $8D$ and $(2,2,6,4,2,\lfloor4D/3\rfloor)$ below. The excess bounds follow from the single-factor inequality, and the two-unit drop in the cap follows from exact exponent additivity. Tall and Quadratic have respective upper caps on the removed factor $(560,32,7)$ and $(560,12,6)$.
* At five $a=1$ automatically. Use Tall at $\delta\ge T$ with $(2,2,5,35/2)$. At smaller $\delta$ use the direct index-five formula of mca-hilbert-cuts.md §3 for boxes
$$
 (301,14),(325,13),(358,12),(393,11),(450,10),(500,9),(560,8).
$$
  Each box bounds $(h,d)$ from above. For each except the last, Short uses $(x+1,y,5,y)$ for the box $(x,y)$ and the removal uses $(560,32,5)$. The direct and Short regions leave only $h\le301,d\ge15$, hence $\delta\ge15D$. The fifth adaptive row covers that whole gap.

The fixed sum, in order exceptions plus Early, Middle and Peel, is
$$
 3895716364759109944567822738397795086+
 6501634096525966946543438272198082560+
 560372960513849960238451337289793536+
 157463053934487736040480389157879808
 =11115186475733414587390192737043550990.
$$
The maximum over the last alternatives is $139336146365066651855020616386980926250$ from the first direct box. The mixed pair costs at most $126874437900016307300944448469058662912$. The largest adaptive removal is the fourth row at $4629159898672380739667275703979346667$.

## 6. Sixteenth rate

Take $A=214390000$, $D=67108863$. We give all four caps for each row. As at eighth rate, a missing last exponent and excess in a corner default to $1$ and $\gamma$.

| Role | $m$ | $W$ | $H$ | $L$ |
|---|---:|---:|---:|---:|
| Primary | 72 | 82 | 5900 | 19 |
| Early | 141 | 164 | 9000 | 38 |
| Middle | 5000 | 5750 | 440000 | 1330 |
| Peel | 12000 | 13680 | 10000000 | 3200 |
| Short | 6000 | 7140 | 192000 | 1640 |

Use the same transition corners as in §5, with successive entry bodies $(5900,230,84)$, $(2200,85,24)$ and $(1350,42,12)$. Keep that last embedding after Middle. Here we use the [common embedding bound](mca-higher-variation.md) (6) for all proper removals. An auxiliary of caps $u$ on entry body $E$ costs at most $4k^3P_5(E)\max_j\lceil u_j/E_j\rceil$ summed over the factors cut in its round. This also holds for different auxiliaries with a common dilation bound, since they cut respective components of the same entry product. Reserve the primary exception charge and Early, Middle and Peel costs. Only one extra charge is required after that.

Use $d_0=42$ in all adaptive rows. The two ends of every interval are included.

| Rate | $w,a$ | Heights | $[u,v]$ | $m,W,H$ | $i,b,L$ |
|---|---|---|---|---|---|
|1/16|8,2|3–1350|$[4D,9D]$|3600,3600,4500000|145,4,810|
|1/16|8,2|3–1350|$[9D,12D]$|3600,3600,4500000|135,5,810|
|1/16|8,2|3–1350|$[12D,15D]$|3600,3672,4500000|131,5,840|
|1/16|8,2|3–1350|$[15D,17D]$|3600,3744,4500000|128,5,880|
|1/16|7,2|340–590|$[20D,22D]$|24000,27840,400000000|915,6,5900|
|1/16|7,2|438–470|$[4D,20D]$|6000,7680,20700|29,6,1750|
|1/16|7,2|470–500|$[4D,20D]$|6000,7680,20700|28,6,1750|
|1/16|7,2|500–590|$[4D,20D]$|6000,7680,20700|26,6,1750|

Peel at $(3,3,10,4)$. For $w=9,\ a\ge2$ use $(3,3,9,8,2)$ above or at $8D$ and $(3,3,9,4,2,\lfloor4D/3\rfloor)$ below. The latter range forces a single factor since two cost at least $8D+6$. At $w=8,\ a\ge2$ necessarily $a=2$. Use $(3,3,8,17,2)$ or one of the first four adaptive rows. These cost at most the uniform Peel price and work for a pair too. Recompute after each removal. Thus either $w\le7$ or $a=1$. If two factors remain their indices are $(3,3)$ or $(3,4)$. Count both by low-index elimination before any single-factor test.

For a single factor reuse Peel as Tall with corners
$$
 (3,3,7,22,2),\ (3,3,9,11),\ (3,3,8,19),\ (3,3,7,25),\ (2,2,6,28,2).
$$
Short has
$$
 (600,3,9,4),\ (560,3,8,4),\ (590,3,7,4),\ (650,2,6,4),\ (520,2,6,20,2).
$$

Use the four adaptive index-seven rows when $a=2$. For the numerical cover, at each $3\le w\le10$, $1\le a\le\lfloor w/3\rfloor$, $\lceil w/3\rceil\le d\le42$ and $d\le h\le1350$, take the union of applicable auxiliary intervals beginning from $\max(dD,4D+3)$. A reduced excess $\eta$ applies through $4D+3\eta+2$. If the degree range is not exhausted, apply the direct estimate in §3. The largest single charge is the linear case $(1350,42,5)$. The pair allowance of twice the largest low-index charge is $51715370170548534261545843042447524864$.

## 7. Ledger and failed comparisons

For $B=\lfloor P_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$ the exact sums are below. The last cost is a maximum because the choices for the remaining single factor or pair are alternatives.

| Case | Fixed | Last | Spare |
|---|---:|---:|---:|
| Eighth | 11115186475733414587390192737043550990 | 139336146365066651855020616386980926250 | 3643854781158589986411345402877047245 |
| Quarter reserved | 11224208388172755442878357730357491338 | 142570095639488886640197193120988480000 | 300883594297014345746603675555553147 |
| Quarter complement | 14608475357518832637280850134819660084 | 138582411414449646166030413154606400000 | 904300849990177625510891237475464401 |
| Sixteenth | 12594122876427079602565403365137550426 | 134502297708036138374430785658346090547 | 6998767037495438451825965503417883512 |

These charges are at most $\lfloor p/2^{128}\rfloor$, giving safety through $n-A$ by the scalar reduction. Monotonicity gives the displayed lower bounds on first failure.

At the eighth-rate third row, $h=11,\delta=D+4A,g=5$, the exact source surplus over that local test is $82693537404504677704165287649036$. Dropping the last cap on both sides gives $-48000634114693671452760986354782294$. At $A=322335000$ even the capped comparison gives $-697836187797160038599080982293484$ at the corresponding pivot. At quarter rate $h=150,\delta=D+5A,g=6$, lowering $A$ by one gives $-1670526178015556058211678153954641004$ with the cap. These are failures of the indicated fixed-profile sufficient tests only. They do not prove those factor parameters occur, or show any lower agreement count unsafe.

## Reproduction and scope

Run the [exact verifier](../../../scripts/probes/probe_mca_capped_rank.py) with assertions enabled.

```sh
python3 -B scripts/probes/probe_mca_capped_rank.py
```

It checks the negative tests, the local rank against explicit substitution over three small fields, direct gain sums, the uncapped formula and a second cone specialization. The small-field checks test the local matrix only. The three production calculations use the prime-field hypotheses above.

[McaCappedRank](../../../ArkLib/Research/ProximityGap/Frontier/McaCappedRank.lean) checks elimination of the intermediate band variables, the exchange and order identities, reconstruction of the Bernstein coefficients and the four supplied budget comparisons. The compression and interpolation arguments, degree estimates, full numerical cover and assembly of the MCA implications remain outside this Lean verification. None of the three thresholds is determined exactly.
