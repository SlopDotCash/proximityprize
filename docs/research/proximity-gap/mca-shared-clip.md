# Using the same jet degree twice at half rate

At $n=2^{30}$ and $k=2^{29}$, **731,805,350 agreements suffice** for MCA safety at tolerance $2^{-128}$ on every injective grid over any prime field of size at least the BLS12-381 scalar prime, at every positive width. The written first-failure lower bound is **341,936,475**, a gain of 1,156 over [three rounds of division](mca-clipped-volume.md).

## 1. The comparison

Use $D=k-1$, $A=731805350$, $\gamma=A-D$, and the primary strict-factor assignment in [the division proof](mca-clipped-volume.md) §§1–2. In particular each selected regular witness kills exactly one of the factors of the squarefree order-two product $G$ over $K=\mathbb F_p(X)$, its separant is nonzero there, and the assigned strict factor remains available until that witness is charged. All degrees of $G$ below are actual maxima on its support. For $Z^cU_0^s U_1^i U_2^j$, put $t=s+i+j$ and let
$$
(h,v,w,a,\mu)=\max(c+t,t,i+2j,j,t+2(i+j))
$$
coordinatewise. In particular $v\le\mu\le v+2w$. Define the nonnegative integer
$$
q=v+2w-\mu.
$$

The old direct graph test allowed $q=0$, and the old division test in §5 allowed $q=2w$. These are opposite ends of the same interval. With a substantial $q$ the graph has smaller mixed degree. With a small $q$ every division removes a substantial amount of the clipping allowance. We bound both tests on integer intervals of $q$. No independence of the five maxima is needed.

For example take $(h,v,w,a)=(59394,197,67,32)$. The graph coefficient before clipping is $995192775931$, above the available $4\mathcal B$ with $\lfloor\mathcal B\rfloor=248797535766$. Using $\mu=v$ the division estimate also fails. At $\mu=331$ division succeeds. At $\mu=303$ division alone still fails, but the graph coefficient falls to $990976537915$, within budget. These are comparisons of bounds, with no assertion that the corresponding degree profiles carry actual MCA witnesses.

## 2. Lifting the cap

Keep the graph of the third derivative $R$, with the five gradings of [the toric graph](mca-toric-graph.md). For exponent $r$ of $R$, put $t=s+i+j+r$. The six gradings in order are
$$
 (c+t,t,i+2j+3r,j+2r,r,\chi),\qquad
 \chi=s+3i+3j+5r.
$$
Thus $R$ has weight **five** for the extra grading. This choice accounts for the mixed terms in the second total derivative. For an interval where $q\ge 2d$, set $f=v+2w-2d$, so $\mu\le f$. We will use the new direct test only with
$$
 h\ge v,\quad v\ge w+2a+2,\quad w\ge 2a,\quad 2\le d\le a,\quad a\ge 4,
 \qquad 2d\in\mathbb Z .
$$
Denote the nonnegative exponent bodies with the following respective upper bounds by $G_*,J_*,L_*$.
$$
\begin{aligned}
 G_*&=(h,v,w,a,0,f),\\
 J_*&=(h,v,w+1,a+1,1,f+2),\\
 L_*&=(h-1,v-1,w-1,a,1,f-1).
\end{aligned}
$$
When $w=2a$ omit the fourth grading everywhere, exactly as in the earlier graph estimate.

Write
$$
 \mathcal D=\partial_X+U_1\partial_{U_0}+U_2\partial_{U_1}+R\partial_{U_2},
 \qquad S=G_{U_2},\quad J=\mathcal D^2G .
$$
The first graph equations $G,\mathcal DG$ have the stated bounds. Indeed $\mathcal D$ increases $\chi$ by at most two. The numerator recursion for $Y_{3+i}=M_i/S^i$ on $S\ne0$ is
$$
 M_0=R,\qquad M_{i+1}=(S\mathcal D-J\partial_R)M_i-iM_i\mathcal D S.
$$
The increments in $\chi$ are bounded by $f-3+2$, $f+4-5$ and $f-3+2$ respectively. All are $f-1$. Giving $R$ weight three would allow $f+1$ in the middle term. The other five increments are those proved in [the toric graph](mca-toric-graph.md) §2. Since $R$ lies in $L_*$, the terminal equations for $k,k+1,k+2$ all fit $kL_*$. The resulting cost is at most
$$
 k^3 C_d,\qquad C_d=L_*^3 G_* J_* .
$$
Here and below products of bodies denote normalized toric intersections. We justify their use with the additional facet next.

## 3. The degree removed by the new facet

For a nonnegative combination of the three bodies add the displayed caps with the same coefficients. Denote the resulting bounds by $(H,V,W,B,b,F)$, where $B$ is temporarily the fourth bound, and put $e=(V+2W-F)/2$. On the individual bodies the values of $e$ are $d,d,d-1$, in that order. Slice at $0\le r\le b$ and use
$$
 H'=H-r,\quad V'=V-r,\quad W'=W-3r,\quad
 B'=B-2r,\quad F'=F-5r,\quad e'=e-r .
$$
In the erased case set $B'=W'/2$. We have $e'=(V'+2W'-F')/2$. Throughout the slices
$$
 H'\ge V',\qquad V'\ge W'+2e',\qquad 0\le e'\le B'\le W'/2 .
$$
It suffices to check the two endpoints of each generator, since these are linear inequalities and every $r$ distributes into the generator intervals. For instance in the unerased case $2B'\le W'$ on $J_*$ uses $w\ge2a+1$, and $e'\le B'$ on $L_*$ uses $d-1-r\le a-2r$.

Set $x=i+j$ and $T=s+x$. The ranges are
$$
 0\le x\le W',\quad 0\le j\le\min(x,W'-x,B'),\quad
 x\le T\le\min(V',F'-2x),\quad 0\le c\le H'-T .
$$
The change in the integer variables is unimodular. The ordered switches in $x$ are
$$
 0,\quad B',\quad W'-B',\quad W'-e',\quad W'.
$$
These ranges also prove the required Minkowski addition. For a fixed linear functional first choose the endpoint for $c$, then those for $T,j$. The remaining piecewise linear function of $x$ is concave with slopes independent of the caps in this order, since an upper minimum is selected only with nonnegative coefficient. Thus one fixed index in the switch list maximizes it, including ties and coincident endpoints. The value is affine in $r$, so a fixed endpoint of $[0,b]$ works too. The support function is therefore linear in the bounds on this chamber. This proves equality with the Minkowski sum and gives half-integral vertices for each of the three original bodies.

Use the normal fan of their sum. Each doubled body gives a globally generated Cartier class, and the origin cone gives the full affine chart since the sum contains initial segments on every coordinate axis. The toric degree formula and proper-intersection argument are as in [the division proof](mca-clipped-volume.md) §3 and [the toric graph](mca-toric-graph.md) §§3–4. In detail, square each section for the doubled classes. At a proper cut each retained multiplicity has at least the factor two, which cancels the doubling. Remaining classes are nef so dropped components cannot increase the required degree. The two graph equations are proper successively on the separant open. The first two Taylor cuts are proper near selected points by the fixed-scalar rank proof of [fixed-scalar tangents](mca-fixed-scalar-tangents.md) §3, since the other factors of $G$ are units there. On a residual curve the third cut is proper or the persistence argument of its §4 applies over $K$. A persistent curve costs at most $n-A+1\le k$ labels. Its $L_*$-degree is at least one, since for any varying coordinate $Y$, the doubled body contains $1,Y,Y^2$, allowing two distinct attained values in a single section. This proves the asserted count, including curves and points with zero coordinates.

The only volume removed at fixed $r$ occurs at $x=W'-y$, $0\le y\le e'$. The $j$-length is $y$ and $T$ loses its last $2(e'-y)$ units. Integrating $H'-T$ over that loss gives the removed four-dimensional normalized volume
$$
 24\int_0^{e'} y\,[2(H-V)(e'-y)+2(e'-y)^2 ]\,dy
 =8(H-V)(e')^3+4(e')^4 .
$$
Write $C$ for the unclipped coefficient of [the division proof](mca-clipped-volume.md) (4). For variables $l,g,z$ marking the multiplicities of $L_*,G_*,J_*$ respectively, set
$$
 u=l+g+z,\qquad b=l+z,\qquad
 E=(d-1-t)l+dg+(d-t)z .
$$
The normalized five-volume loss is the integral in $r=bt$ with factor $5b$. Since the coefficient of $l^3gz$ in the diagonal degree is $20$ times the mixed intersection, the result is
$$
 \boxed{C_d=C-\frac14[l^3gz]\int_0^1
 b\left(8(h-v)u E^3+4E^4\right)\,dt.}
$$
Here is a closed form for the subtracted term, valid in both chambers. Put $x=d-1-t$, $b_0=h-v$. For the $z$ term of $b$ use the four entries $(x,x,x,d)$ once. For the $l$ term use $(x,x,d,x+1)$ three times. Each tuple contributes twice its third elementary symmetric polynomial times $b_0$ plus four times its product by expansion of the boxed formula. The sum is
$$
 b_0\left(8x^3+(6+24d)x^2+12dx\right)+16dx^3+12dx^2.
$$
Integration from $x=d-2$ to $d-1$, with $Q=2d$, gives
$$
 2(C-C_d)=(8Q^3-45Q^2+76Q-32)(h-v)+2Q^4-15Q^3+38Q^2-32Q .
$$
For example $d=15$ saves $88874(h-v)+624120$. The correction remains affine in $h$.

## 4. Covering all degrees at the new agreement

Apply §§1–5 of `mca-clipped-volume.md` with the following numerical changes and the new final tests below. We keep the clipped contact filtration, rank upper bound and division telescope. The primary, Middle and Late input tuples are unchanged, and Early is enlarged. The new $V$ values and exact surpluses are as follows.

| Round | $(m,W,L,H)$ | $V$ | $\Sigma$ |
|---|---|---:|---:|
| Primary | $(1100,498,238,550000)$ | 1499 | 617170331821476173496 |
| Early | $(8500,3878,1848,3442500)$ | 11586 | 244491083234667604160881616 |
| Middle | $(100000,45618,21744,41600000)$ | 136309 | 64619340526015746548643746441720 |
| Late | $(8000000,3649477,1739520,3328000000)$ | 10904749 | 214027935287305546047667857629569136071454 |

Use the entry embeddings in the next table. The original exception and removal estimate applies with $u=2kn/A$, $D_1=2054312141002$, $D_0=1646652999$. Indeed the first two entry embeddings are unchanged and their auxiliary sections still fit the indicated dilations. The last entry caps contain every unresolved Middle product as checked below. All dilations cover the Early auxiliary too.

| Entry | Caps | Normalized volume | Dilation |
|---|---|---:|---:|
| Early | $(550000,1499,499,239)$ | 1023278501223680 | 8 |
| Middle | $(162000,460,124,61)$ | 5937199108974 | 368 |
| Late | $(78000,245,79,39)$ | 599036168640 | 46196 |

Reserve the same
$$
 E_{\rm exc}=4\cdot550000+
 \big[D_1+P(P_0)+\textstyle\sum_i\lambda_iP(P_i)\big]\,(u^2+u+1)+D_0(u+1)
$$
with rows indexed from zero and $P$ as in the base note. For $B=\lfloor P_{\rm BLS}/2^{128}\rfloor$, write $\mathcal B=(B-E_{\rm exc})/(4k^3)$. Its floor is $248797535766$. The largest Early debit on the four old corners is $244158969438061395822052088$, strictly below the new surplus. The two special cases using the older $246000000000$ cutoff require 45 and 55 comparisons, all successful. For all other triples use first the unclipped direct coefficient $C$ and the supporting planes in the base note.

| Round | Sufficient slope | Last index | Unresolved triples |
|---|---:|---:|---:|
| Middle | 345478812196513239050 | 679 | 8476 |
| Late | 175586810784265416304659223 | 54786 | 2692 |

The scan covers 1,375,550 triples. The Middle intervals have $h\le77906$, $v\le244$, $w\le78$, $a\le38$. The Late intervals have $171\le v\le226$, $61\le w\le74$, $27\le a\le36$, hence satisfy the chamber conditions of §2. Each remaining triple comes with an inclusive height interval $[h_0,h_1]$ escaping both old tests.

For each such interval start with $[q_0,q_1]=[0,2w]$. The following recursion uses only enclosing bounds.

1. For $q_0<4$ keep $C$. Otherwise set $d=q_0/2$ and use $C_d$ from §3. We always have $q_0\le 2a$ by the split rule below. Write the resulting bound as $M h+N$ and check $M>0$. Heights below
   $$
    h_*=\max\big(h_0,1+\lfloor(4\mathcal B-N)/M\rfloor\big)
   $$
   are paid directly. If $h_*>h_1$ stop on that interval.
2. For the remaining heights use $h_*$ and $\mu_*=v+2w-q_1$. In the Late division sum of §5 of the base note use the enclosing caps at division index $j\ge1$
   $$
   (H+4-jh_*,\ V+4-jv-(j-1)\gamma/D,\ W+3-jw,\ L+1-ja,\ F+7-j\mu_*)
   $$
   with $F=3V-2m$. The last bound follows by additivity of the actual clipping degree on products, since $\mu\ge\mu_*$. It is valid whether or not the maximum is attained by a monomial attaining any other cap. The residual body decreases under increases of either $h$ or $\mu$. The same integral, affine switch partition and degree-four finite differences apply because the fifth cap is still affine. Stop at the last index allowed by the first four original caps. If the rounded-up debit is below the Late surplus, this whole interval passes.
3. Otherwise split just after $\min(\lfloor(q_0+q_1)/2\rfloor,2a-1)$, checking explicitly that the split gives two nonempty intervals. A failure to split or an unpaid singleton would invalidate the computation.

There are 2,581 splits, 1,275 leaves entirely paid by the graph and 3,998 leaves using division for at least one height. The largest rounded-up debit among accepted leaves occurs at
$$
 (h_*,v,w,a,\mu_*,q_0,q_1)=(61122,202,65,31,302,24,30).
$$
It is $214027654252619031486418205290622379489672$, leaving **281034686514561249652338946756581782** dimensions. This maximum is over the conservative accepted comparisons. It need not be attained by an actual product. The verifier checks this sum again by visiting every division index.

Each successful division comparison gives a nonmultiple and removes at least one factor as in the base note. Recompute the degrees when returning to the comparison. In particular $q$ itself need not be monotone under removals. The actual entry caps persist and the cost of all proper removals within each round was reserved at entry. At most one direct charge is taken, since it pays for the entire remaining regular product. Thus the total charge is at most $E_{\rm exc}+4k^3\mathcal B=B$. The original scalar and width reduction gives the stated result.

## 5. Why a single product denominator does not suffice

Here is a separate obstruction to charging the maximum pole order just once when clearing the **product** of the three rational functions. It concerns what follows from support and graph regularity alone. We can realize that obstruction at the actual degree tuple used in §1.

Over $K=\mathbb F_p(X)$ put $u=U_2$ and take
$$
 G=u^2/2-U_1-U_0+Z^{59394-197}U_0^{194}u^3+
 U_0^{111}U_1^{61}u^3+Xu^{32}.
$$
Its five maxima are $(59394,197,67,32,303)$. It is irreducible by primitivity as a polynomial linear in $X$ (the constant coefficient and $u^{32}$ are coprime), then by localization to $K$. On $G=\mathcal DG=0$ the locus $u=0$ has $U_0=U_1=0$ with $Z,R$ free. The Jacobian in $(U_0,U_1)$ there has rows $(-1,-1),(0,-1)$. This is a smooth divisor in the graph near its generic point, with parameter $u$, and $S=u+O(u^2)$ has order one. In particular it is approached by the separant open. Along the divisor $J=R^2-R$ and $\mathcal D S=R$.

The operator $S\mathcal D-J\partial_R$ preserves the graph ideal and takes $u$ to $SR$. Its induced action on the divisor is $-(R^2-R)\partial_R$. Thus for the restrictions $m_i=M_i\bmod u$,
$$
 m_0=R,\qquad m_{i+1}=-(R^2-R)m_i'-iRm_i .
$$
Inductively $m_i$ has degree $i+1$ and leading coefficient $(-1)^i(2i-1)!!$ with the empty product equal to one. Each next leading multiplier is $-(2i+1)$, nonzero throughout the relevant range since $p>2k$. Hence $Y_{3+i}$ has exact pole order $i$. The three orders are $k-3,k-2,k-1$, and their product has pole order **$3k-6$**. Multiplying that product by $S^{k-1}$ cannot make it regular there.

The tuple of three functions can of course be expressed with one common denominator. The valuation calculation concerns their product only. It does not exclude a better intersection bound by other local generators, elimination, boundary subtraction or a different graph. This example has no supplied strict contact certificate and makes no claim about the existence of a bad MCA stack. The positive result above instead uses the smaller support inequality for the same three cuts.

## Reproduction and scope

Run the [exact verifier](../../../scripts/probes/probe_mca_shared_clip.py) with assertions enabled.

```sh
python3 -B scripts/probes/probe_mca_shared_clip.py
```

The verifier independently checks 56 mixed degrees by integrating the entire clipped slices and taking finite differences of diagonal degrees. These checks include half-integral widths and both fourth-cap chambers. It then covers all the degree intervals and recomputes the largest accepted division sum term by term.

[McaSharedClip](../../../ArkLib/Research/ProximityGap/Frontier/McaSharedClip.lean) checks the common interval inequality, weight increments, endpoint conditions, polynomial evaluation of the primitive, sum of the pole orders and supplied numerical comparisons. The interpolation, geometric intersection argument and full sweep remain outside Lean. No matching failure is known.
