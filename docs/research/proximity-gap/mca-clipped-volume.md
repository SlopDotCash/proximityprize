# Three rounds of division at half rate

Let $n=2^{30}, k=2^{29}$ and $A=731806506$. For a prime at least the
BLS12-381 scalar prime, on any injective grid over that field, at every
positive width and tolerance $2^{-128}$, MCA is safe through
**341,935,318 errors**. This gives a written first-failure lower bound
of **341,935,319**, up 60,016 from [the quotient bound](mca-quotient.md).

## Why use three auxiliary equations?

At a regular solution the order-two equation and its derivative give
a graph in five coordinates. The cost of the last three cuts depends
strongly on the degrees of the graph. Division by a high-degree product
leaves few monomials, so that is precisely when interpolation should
give a second equation. The expense of using that second equation also
depends on the degrees at the beginning of the round.

We first reduce those degrees twice, reserving the largest interpolation
space for the smallest embedding. A supporting plane to a volume
function suffices for nearly every final comparison. The last 330
triples have a common feature. The plane counts a corner of the body
which was already removed by the restriction on positive derivatives.
Keeping that restriction during division lets us integrate the smaller
body directly. This also gives a useful check on sharpness. At one
fewer agreement this particular comparison fails at degrees
$(59762,196,67,32)$. That failure says nothing about the existence
of an attack.

## 1. Counting contacts

Keep the [scalar reduction, strict assignment and full witness sets](mca-quotient.md)
of the order-two proof. Write $D=k-1$, $\gamma=A-D$. For
$X^b Z^c U_0^s U_1^i U_2^j$ put $t=s+i+j$, $x=i+j$ and $I=i+2j$.
Each row gives $(m,W,L,H)$, with $V=\lfloor(mA-1)/D\rfloor$,
$F=3V-2m$. Allow monomials satisfying
$$
 b+Dt<mA,\quad c+t\le H,\quad t\le V,\quad I\le W,\quad
 j\le L,\quad t+2x\le F .
$$
Call the last inequality the clip. The dimension is the sum of
$(H+1-t)(mA-Dt)$ over the allowed triples $(s,i,j)$.

At a site $y$ with affine received value $L_y(Z)$ use
$$
 X=y+T,\quad U_0=L_y(Z)+TP-T^2 B+T^3 E,\quad U_1=P,\quad U_2=2B .
$$
The order in $T$ is additive since the substitution is invertible
with $T$ inverted. The backward Taylor identity gives at least that
order on evaluation at a hit. In the local image allow arbitrary site
powers. Translation by the site and removal of $L_y(Z)$ preserve the
space in both directions. In fact dropping one $U_0$ adds at most one
scalar degree and relaxes the clip.

Put $X_t=\min(t,\lfloor(F-t)/2\rfloor)$, $d=X_t-x$, $e=W-I$,
$f=L-j$, $q=\min(d,e)$ and $U=W-2j$. An upper bound on the local
rank modulo $T^m$ is
$$
 R=\sum_{s,i,j}(H+1-t)(m-s-g)_+,\qquad
               g=\min(2q,q+f,U).                                  \tag{1}
$$
Indeed, at fixed $c,t,I-b$ pull out $T^{t-I+b}$. The forms become
$u=P-B'+E', v=P, w=B'$ with $B'=TB,E'=T^2E$, up to unit scalings.
Set aside $u^{t-X_t}$. The remaining product permits the replacements
$$
 uv\mapsto u(v+w)-v^2,\qquad u\mapsto u-v+w,\qquad u\mapsto u-v.
$$
The leading outputs are $PE'-(B')^2,E',-B'$. Thus the gains in order
are $2,2,1$ and the respective costs in $(I,j)$ are bounded by
$(1,1),(2,1),(1,0)$. Use $(g-e)_+$ conics, $(g-q)_+-(g-e)_+$ doubles and
$g-2(g-q)_+$ singles. These are nonnegative since $q\le e$ and
$g\le 2q$. They use at most $i$ first jets, $d$ spare zeroth jets,
$e$ index units and $f$ second-jet slots by $g\le e+i$ and $g\le q+f$.
The gain is $g$. All other input terms have larger index, hence larger
site power at this shift. The changes are triangular with unit diagonal
after dropping powers $b\ge m$. The original order is $b+s$, so at
most $(m-s-g)_+$ columns per triple and scalar exponent remain. Only
an upper bound is used.

### Exact summation

For every row $Y=m+W-V>0$, $2Y\le L$, $2L<W$, $2W<m$ and $V-2Y\ge W$.
For the source first omit the clip. At fixed $j$ the count at $t$
is $\min(t-j+1,U+1)$ for $j\le t\le V$. At $t=V-2b,V-2b-1$
remove $\binom{Y-b+1}2$ triples apiece for $0\le b<Y$ by summing
the missing values of $x$.

For the local bound first omit the clip and allow all $s\ge0$.
Start with $(m-s)_+$. Each gain level $z=1,\ldots,U$ saves one over
the rectangle
$$
 B_z=\max(\lceil z/2\rceil,z-f),\qquad
 B_z\le s\le m-z,\quad 0\le i\le U-B_z .
$$
Its mean $t$ is $(W+m-z)/2$. Split levels at $2f$ and separate parities.

For the two high-degree corrections put $z=m+W-t$ and
$\psi(z)=\sum_{\ell\ge0}(z-3\ell)_+$. At $t>V$ subtract all the
contributions, which before the scalar weight are
$\sum_{j=0}^{z-1}\psi(z-j)$ for $1\le z<Y$, zero above this tail.
At $V-2Y<t\le V$ put $a=W-X_t$. For $j<a$ replace $\psi(z-j)$
by $\psi(z-a)$, leaving the other terms unchanged. Indeed, in the
unrestricted or restricted sum respectively take $\ell=U-i$ or
$\ell=X_t-j-i$ in these slots. Where a contribution is possible,
$j\le Y$, $f\ge Y$, $U\ge2Y$ and $3\ell<z\le3Y$. Hence the gain
is $2\ell$ and the range includes every required $\ell$. Beyond this
range $\ell+g$ is nondecreasing. This proves both corrections.
The verifier sums the resulting polynomial pieces by finite differences
of degree at most four, separating residues modulo three or six for
the tails.

| Round | $m$ | $W$ | $L$ | $H$ | $V$ | Surplus $\Sigma$ after $nR$ |
|---|---:|---:|---:|---:|---:|---:|
| Primary | 1100 | 498 | 238 | 550000 | 1499 | 671428535763647290296 |
| Early | 8000 | 3650 | 1740 | 3240000 | 10904 | 179823051110402843005741152 |
| Middle | 100000 | 45618 | 21744 | 41600000 | 136309 | 64900881612037077953735954441720 |
| Late | 8000000 | 3649477 | 1739520 | 3328000000 | 10904766 | 214950421856084861504272233730146105012498 |

## 2. The division test

Use the primary row to select strict factors with $A$ marked hits per
witness. Charge pure scalar, lower-order and singular cases as in
§3. Work over $K=\mathbb F_p(X)$ on the regular locus for the original
squarefree product of order-two factors. Each retained witness lies
on exactly one such factor. For a current nonempty subproduct $G$
write $(h,v,w,a,\mu)$ for its actual maxima of
$(c+t,t,I,j,t+2x)$, $\delta$ for the maximum of $b+Dt$, and $g_y$
for its contact order. In particular $h\ge v\ge a\ge1$,
$2a\le w\le2v$, $\mu\ge v$ and $\delta\ge Dv$.

The local partials in $B,E$ show that $TG_{U_2}$ has contact at
least $g_y$. The evaluated separant is nonzero with degree at most
$\delta-D$. Thus on any of the retained $A$-sets we have
$\sum g_y\le\delta+\gamma$. At stage $l$ subtract $l$ times the
five actual maxima from the caps, impose cutoff $mA-l(\delta+\gamma)$
and ask for contact $(m-lg_y)_+$ at each site. Every kernel element
vanishes identically on every retained witness. If all are divisible
by $G$, primitivity, additivity of each degree and of contact put
their quotients in the next kernel with the cutoff relaxed by $\gamma$.
Restoring the cutoff costs at most $\gamma N_{l+1}$ dimensions.
Here $N_j$ may count the exponent quadruples in the residual caps
subject to
$$
              Dt\le mA-1-jDv-(j-1)\gamma .                         \tag{2}
$$
This relaxation follows from $\delta\ge Dv$. The kernels eventually
vanish since $a\ge1$. As in the [division proof](mca-quotient.md),
$$
                    \gamma\sum_{j\ge1}N_j<\Sigma                    \tag{3}
$$
therefore gives an auxiliary equation missing at least one irreducible
factor. Remove it, charge the proper intersection, and repeat.
In (2)–(3) the index $j$ counts divisions, independent of the exponent
in §1.

## 3. Geometric charges

Write $Q(h,v,w,a)$ for the real body in the four nonnegative exponent
coordinates using the first four caps. Its normalized volume in the
chamber $h\ge v\ge w\ge 2a$ is
$$
 P(h,v,w,a)=12a(w-a)[h(2v-w)-v^2]+w^4-(w-a)^4-a^4.
$$
Use the following embeddings at entry to each removal round.

| Round | Entry caps $P_i$ | Normalized volume | Dilation |
|---|---|---:|---:|
| Early | $(550000,1499,499,239)$ | 1023278501223680 | 8 |
| Middle | $(162000,460,124,61)$ | 5937199108974 | 368 |
| Late | $(75000,235,77,38)$ | 523232033064 | 47396 |

Use the [exception and removal estimate](mca-quotient.md#4-accounting-for-the-removed-factors)
with $u=2kn/A$, primary $D_1=2054312141002$, $D_0=1646652999$.
For each round the **entry** product and its separant control the
regular chart, even as the product in the division test shrinks.
Removed factors have total degree at most the degree of that one entry
section. Each equation fits the indicated dilation in the entry body
by distributing the exponents in order $j,i,s,c$. The Early equation
also fits both subsequent dilations. The shortened Taylor count on
the proper cuts uses the entry product throughout the round, with no
new singular cases. Thus the reserved charge is
$$
 E=4\cdot550000+
 \left[D_1+P(P_0)+\sum_i\lambda_i P(P_i)\right]\,(u^2+u+1)+D_0(u+1).
$$
Here $P(P_i)$ denotes evaluation at the tabulated caps. With $B$ the
minimum field budget, $\lfloor(B-E)/(4k^3)\rfloor=248809060691$.
Write $\mathcal B=(B-E)/(4k^3)$.

### Direct charge on the regular product

Use the [prolonged graph](mca-toric-graph.md) with $R$ the next jet.
Give its exponent $r$ weights $(1,1,3,2,1)$, the last cap tracking $r$
itself. The two graph equations $G,\mathcal DG$ use cap bodies
$G_*=(h,v,w,a,0)$ and $J_*=(h,v,w+1,a+1,1)$. The Taylor numerator
recurrence starts with $R$ and adds at most $(h-1,v-1,w-1,a,1)$
each time. For the three terminal cuts there are at most $k-1$ steps.
The [fixed-scalar rank and persistence proof](mca-fixed-scalar-tangents.md)
applies to the assigned factor at every retained point since the
others are units there. The first two cuts are proper near that point.
On a curve the last cut is proper or the curve carries one affine
family, costing at most $n-A+1\le k$ bad labels.

The ordinary Segre charge is $4k^3$ times the normalized volume of
$Q(h,v,w+1,a+1)$. Indeed the base hypersurface degree is bounded by
that volume by the Hilbert function. Taking a product with the line
for $R$ costs four and $\mathcal DG$ cuts properly on the separant
open. To see the terminal degree bound even for small $v,w$, distribute
the second-jet exponent evenly over $k$ slots. Each part fits
$\min(v,a+1,\lfloor(w+1)/2\rfloor)$ since the terminal caps on total degree,
index and fourth weight are at most $1+(k-1)(v-1)\le kv$,
$3+(k-1)(w-1)\le kw$ and
$2+(k-1)a\le k(a+1)$ respectively.
The remaining first-jet capacities $\min(v-j,w+1-2j)$ sum to the
smaller of the two aggregate capacities because the switching point
is integral. Fill zeroth jets and scalars, and distribute the $R$
powers one per slot. This proves the degree $k$ needed in each cut.

### Mixed degree when $a\ge2$ and $v\ge w+2$

Use the five-coordinate body $L_*=(h-1,v-1,w-1,a,1)$ for the
terminal equations. Since $w\ge4$ and $a\ge2$, $R$ itself belongs to
$L_*$. Thus each terminal section fits $kL_*$. When $w=2a$ erase
the cap on $j+2r$ in all three bodies. In both cases the retained
regular graph costs at most $k^3 C_*$, where
$$
                            C_*=L_*^3G_*J_* .                       \tag{4}
$$

For $w\ge2a+1$ these are the common normal fan and intersection
argument of [the toric graph proof](mca-toric-graph.md#3-a-compactification-that-retains-zero-coordinates),
including weak boundaries by continuity. For the erased cap the ranges
at general bounds $(h',v',w',b')$ are
$$
 0\le r\le b',\quad 0\le j\le(w'-3r)/2,\quad
 0\le i\le w'-3r-2j,\quad 0\le s\le v'-r-i-j,\quad
 0\le c\le h'-s-i-j-r .
$$
Here $h'\ge v'\ge w'\ge3b'$. Maximize a linear functional first over
$c$, then $s$, then the triangle in $(i,j)$, finally $r$. The choices
of endpoints or triangle vertices are independent of the caps.
Thus Minkowski sums again add the caps. Doubling makes all vertices
integral. On the projective toric variety of the fan for strict bounds,
the origin cone gives the full affine chart and the doubled bodies
give globally generated classes.

On this chart square each cutting equation for the doubled classes.
At a proper cut the multiplicity at least two cancels the doubling.
Other components may be discarded by nonnegativity against the
remaining globally generated classes. The two graph equations cut
properly on the separant open and the first two terminal equations
cut properly near selected points. On a retained curve any varying
coordinate $Y$ has $1,Y,Y^2$ in $2L_*$. Two distinct attained values
give a section with at least two zeros, hence $L_*$-degree at least
one. This covers the persistent-family alternative and proves (4).

For caps $(h,v,w,a,b)$ in the common chamber the diagonal degree is
$$
          5\int_0^b P(h-r,v-r,w-3r,a-2r)\,dr
$$
by slicing in $r$. With erased cap use $(w-3r)/2$ as last argument.
Insert $l L_*+g G_*+j J_*$ and take the coefficient of $l^3gj$
divided by 20. The verifier expands this over the rationals by setting
$r=bt$ and integrating each power of $t$ on $[0,1]$. It checks that
$32C_*$ has integral coefficients, is affine in $h$ and increases
with $h$ for every triple tested. Use this direct charge whenever
$32C_*\le128\mathcal B$.

## 4. Covering the product degrees

### Early

In (3) drop the clip and (2), counting the lattice points of
$Q(H-jh,V-jv,W-jw,L-ja)$ at each step by summing over the second-jet
exponent first. Test the four lower corners
$$
 (162001,1,2,1),\ (461,461,2,1),\ (62,62,124,1),\ (61,61,122,61).
$$
The largest debit is $179811961337271966943623845$, below the Early
surplus. Since $v\ge\lceil w/2\rceil\ge a$, after these removals the
product fits $(162000,460,123,60)$.

At any subsequent step with $v\le w+1$ or $a=1$ use the ordinary
graph. In the first case bound the normalized volume by
$3h(w+1)^3$ by the jet simplex with weights $1,1,2$ relaxed as
follows. At each $(i,j)$ with $i+2j\le w+1$ the zeroth-jet length
is at most $w+1-i-j$ and the scalar length at most $h$.
Integrating gives $3h(w+1)^3$. In the second case use
$48h\cdot460w$ from $j\le2$, $t\le460$ and integrating the allowed
width in $i$ over $j$ (at $w=2$ truncate at $(w+1)/2$).
For either bound $hU_w$ count directly through $246000000000$.
Above that test the Early equation at
$(1+\lfloor246000000000/U_w\rfloor,\lceil w/2\rceil,w,1)$ whenever
in range. All 45 and 55 comparisons respectively pass.

### Middle and Late

For each row put $U=(H+4,V+5,W+3,L+1)$, $K_0=4P(U)$,
$b=\nabla P(U)$ and $q=(h,v+\gamma/D,w,a)$. Write $s=b\cdot q$.
The union of positive unit cubes at the residual lattice points lies
in $Q(U-jq)$ by (2). Indeed the cubes add at most $(4,3,3,1)$ and
$\gamma<D$. By Brunn–Minkowski and inclusion of Minkowski combinations
the fourth root of the normalized volume is concave in the nonnegative
caps. The supporting plane at $U$ gives
$$
             24N_j\le P(U)(1-js/K_0)_+^4 .
$$
Negative residual caps give zero. Thus $s\ge s_*$ suffices whenever
$$
 24\Sigma K_0^4 >
        \gamma P(U)\sum_{j=1}^{\lfloor(K_0-1)/s_*\rfloor}(K_0-js_*)^4 .
$$

| Round | $s_*$ | Last index | Triples still requiring a test |
|---|---:|---:|---:|
| Middle | 343987628069755003556 | 682 | 4,799 |
| Late | 174834982802700623195127510 | 55,022 | 330 |

Enumerate $4\le w\le123$, $2\le a\le\lfloor w/2\rfloor$,
$w+2\le v\le460$. In each of the 1,375,550 triples find the least
$h\ge v$ escaping (4) and the largest $h\le162000$ escaping the
supporting plane. Both tests are affine with positive slope.
If the interval is empty the triple is settled. All remaining Middle
intervals have $h\le74199,v\le234,w\le76,a\le37$. This pays for the
Late embedding. In each round a successful direct graph test ends
the procedure and a successful interpolation test removes a factor.
The bounds on the entry product persist under all further removals.

## 5. Integrating the clipped remainder

For the 330 Late intervals it suffices to test the smallest remaining
height because enlarging any product degree shrinks the residual body.
At step $j$ enclose the unit cubes using all five caps
$$
 (H',V',W',L',F')=
 (H+4-jh,\ V+4-jv-(j-1)\gamma/D,\ W+3-jw,\ L+1-ja,\ F+7-jv).
$$
Indeed (2) gives the second bound and $\mu\ge v$ gives the last,
with cube increments $3,7$ respectively. Stop when any of the first
four unexpanded caps becomes negative. Replace $V'$ by $\min(V',H')$.
The remaining integral is zero if a cap is nonpositive.

At fixed $x$ the second-jet exponent runs from zero to
$\min(x,W'-x,L')$. Total degree runs from $x$ to
$T=\min(V',F'-2x)$ and scalar length is $H'-t$. Thus the normalized
volume is exactly
$$
 12\int_0^{\min(V',W',F'/3)}
       \min(x,W'-x,L')\big[(H'-x)^2-(H'-T)^2\big]\,dx .             \tag{5}
$$
The change from the three jet exponents to $x,t$ and the second-jet
exponent has unit absolute determinant. The integrand is piecewise
cubic with internal switches among $W'/2,L',W'-L',(F'-V')/2$.
Evaluate by the three-point rule on each interval after scaling
the caps by $6D$.

As the division index varies, the endpoints and switches are affine
until their order changes. Include zero, all original caps, $F'/3$
and both choices of $(F'-V')/2$ before taking the minimum with $H'$.
Splitting at every pairwise crossing therefore makes (5) polynomial
of degree at most four in the index. At a tie the formulas agree.
The verifier sums by finite differences and divides back by
$24(6D)^4$ after summing. It also repeats the largest debit by direct
summation over all division indices.

The maximum rounded-up debit at $(59762,196,67,32)$ is
$214950333503536946784153151235630309548226$, leaving
$88352547914720119082494515795464272$ dimensions of strict surplus.
This proves (3) in all remaining cases. Adding the reserved charges
and at most one direct graph charge gives at most $B$ labels.

## Reproduction and scope

Run the [integer verifier](../../../scripts/probes/probe_mca_clipped_volume.py)
with assertions enabled.

```sh
python3 -B scripts/probes/probe_mca_clipped_volume.py
```

It also compares small local sums and early lattice counts with direct
enumeration. [McaClippedVolume](../../../ArkLib/Research/ProximityGap/Frontier/McaClippedVolume.lean)
checks the replacement counts, rectangle identity, cube increments,
cubic integration identity and supplied strict comparisons. The
interpolation, geometric descent and full degree sweep remain outside
Lean. The exact threshold remains open.
