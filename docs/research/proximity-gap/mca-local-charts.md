# Two Taylor charts for one MCA determinant

At length $n=2^{30}$ and dimension $k=2^{29}$, **342,471,824 errors
are safe** for Grand MCA at tolerance $2^{-128}$ on every injective grid
over a prime field of size at least the BLS12-381 scalar prime, in every
positive interleaving width. This raises the written lower bound on
first failure from [342,360,225](mca-separant-discriminant.md) to
**342,471,825**. The exact first failure remains open. The last section
lists the checks and the scope of the Lean results.

## 1. Why use two descriptions?

Consider a message $P$ which hits a received value at a site $y$. In
divided derivatives $Y_i=P^{(i)}/i!$, writing $T=X-y$, a hit implies
both
$$
 Y_0=L_y(Z)+TY_1-T^2Y_2+T^3Y_3\bmod T^4
 \quad\text{and}\quad
 Y_0=L_y(Z)+TY_1-T^2Y_2\bmod T^3.
$$
The first description gives more constraints. Why would the second
ever help? Our determinant lives on a quotient. Higher contact of the
equation itself shrinks the image we can subtract from the local rank.
Relaxing the relation makes the highest derivative independent, and
sometimes this gives back exactly the order we need. We choose separately
at each site, with one fixed global quotient and one fixed set of rows.

The motivating comparison is with §§6, 8 and 10 of
[The abc conjecture](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf),
from the [December 12 release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md#december-12-2026).
That work organizes several local coefficient tests around shared
linear data. Here the common object is a single polynomial minor ratio.
The local estimates apply to its orders directly over the given finite
field. We need no height comparison or lift of the received words.
The new step relative to the [separant calculation](mca-separant-discriminant.md)
is to save an order exactly at the sites certified by the discriminant.
This eliminates the separate high-degree comparisons for all surviving
index-three factors.

## 2. Reducing to one factor

Use the notation and setup of [the separant argument §1](mca-separant-discriminant.md#1-why-another-polynomial-is-available).
Set $D=k-1$, $A=731270000$ and $\gamma=A-D$. For a fixed received
pair take one witness per distinct bad label $Z$, keep the full
nonjoint support, project simultaneously to width one and mark $A$ hits.
Here $L_y$ is the projected received line. Use the same strict assignment,
coprime removal, division loss and frozen Bridge separant as there.
In particular subsequent rounds involve only assignments regular on their
original strict factor. Write $h,d,w$ for total degree in label and jets,
jet degree, and jet index. For $Z^cY_0^uY_1^iY_2^jY_3^\ell$ set
$x=i+j+\ell$, $t=u+x$. The cap order is
$$
 (c+t,t,i+2j+3\ell,\ell,j+2\ell,j+\ell,2j+3\ell,t+x)
 \le (H,V,W,L,U,K_0,M_0,F).
$$
With the exact local rank and division costs of
[pooled degrees §2](mca-pooled-degrees.md#2-the-primary-equation-and-successive-divisions),
the net dimensions are as follows.

| Round | $(m,H,V,W,L)$ | Extra caps | Lower corners | Net dimension at least |
|---|---|---|---|---:|
| Primary | $(68,2600,92,38,10)$ | $(21,18,35,116)$ | none | 2581162328208058 |
| Bridge | $(84,3100,114,46,12)$ | $(26,22,43,143)$ | $(1651,1,3),(70,70,3),(7,7,19)$ | 8930660106325056 |
| Early | $(170,5000,231,94,23)$ | | $(751,1,3),(29,29,3),(4,4,10)$ | 624914514254832367 |
| Middle | $(1400,600000,1906,784,196)$ | | $(2,2,5),(14,14,3)$ | 69387756942457236391434 |
| Last | $(6000,40000000,8172,3360,840)$ | | $(8,8,4)$ | 18036576526338294067192740460 |

Specifically $V=\lfloor(mA-1)/D\rfloor$ at each round. For each corner
the deduction is $\gamma$ per surviving monomial at each division,
using $d_*=\max(4,d_0)$ at Bridge and $d_*=d_0$ elsewhere.
This gives successive exit caps $(1650,69,18)$, $(750,28,9)$,
$(750,13,4)$. Each order-three factor has index at least three,
so at most one remains after Middle. The Last round is needed only at
index four. For index four and $2\le d\le7$ apply
[the signed test (8)](mca-separant-discriminant.md#5-high-jet-degree-and-index-four)
with $\lambda=0$, outer caps $(10^9,27250,9700,2100)$ and height
endpoints $d,750$. Subtract $(h,d,4,1)$ for the smaller space.
The effective cutoff is $q=m+\sigma(b_0-g)$ at contact $g$.

| $d$ | $m$ | $b_0$ | $\sigma$ | Least floor after division by $mB$ |
|---|---:|---:|---:|---:|
| 2 | 20000 | 3 | 778 | 48531 |
| 3 | 20000 | 3 | 758 | 120486 |
| 4 | 20000 | 3 | 737 | 67963 |
| 5 | 20000 | 4 | 715 | 74 |
| 6 | 19900 | 5 | 695 | 8125 |
| 7 | 20000 | 5 | 670 | 37994 |

Here $B$ is the quotient dimension. The rank is exact at both sets
of caps, and $g$ ranges over every integer from zero to $d+4$.
The shift of $m$ for degree six changes the point at which the two
rank functions are compared. The global caps need not move with $m$.

## 3. The contact saved at index three

Now let $w=3,d\le13$. Write the surviving primitive irreducible equation
as $f=S(X,Z,Y_0)Y_3+R_0(X,Z,Y_0,Y_1,Y_2)$, $S\ne0$.
Write $\delta=\Delta(f)$ for the maximum of site degree plus $Dt$.
As before $\delta\ge4D$ by strictness and regularity.
Let $s=\deg_{Y_0} S\le12$ and $a=\deg_{Z,Y_0} S\in[s,749]$.
Work over $\mathbb F_p(Z)$ and write $S=C_0(X)P_0 Q$ with site content
$C_0$, squarefree product $P_0$ of the distinct primitive factors of
positive $Y_0$ degree, and excess copies $Q$. Put
$$
 r=\deg_{Y_0}P_0,\quad x_*=\Delta(P_0)-rD\ge0,\quad
 \Delta_Q=\Delta(Q).
$$
At a site write $c=\operatorname{ord}_y C_0$, $e=\mu_y(P_0)$,
$b=\mu_y(Q)$ for the content order and ordinary multiplicities
at $(y,L_y)$. Thus $\mu=\mu_y(S)=c+e+b$, $e\le r$, $b\le s-r$.
By the primitive lift and regularity argument of
[the one-fibre proof](mca-separant-discriminant.md#2-contact-at-one-fibre),
$$
 \sum_{\rm marks} b\le\Delta_Q\quad\text{on each witness},\qquad
 D+\sum_y c+rD+x_*+\Delta_Q\le\delta.                               \tag{1}
$$

Both charts set $(Y_1,Y_2,Y_3)=(v,w_2,C)$ with independent variables.
The original chart and the free chart respectively set
$$
 Y_0=L_y+Tv-T^2w_2+T^3 C-T^4 E,\qquad
 Y_0=L_y+Tv-T^2w_2+T^3 F,
$$
where $E$ or $F$ is an additional independent variable. Both specialize
to the actual divided jets over the local ring at every hit.
Substitution is injective after inverting $T$ and order is additive.
Write $g$ for the order of $f$ in the original chart.
In the free chart the coefficient of $C$ is exactly the transformed $S$,
of order $\mu$. The order of $f$ there is therefore at most $\mu$.

For $r>0$ choose the original chart when $g\le\mu$, and the free chart
otherwise. The order in the chosen chart is always at most $\mu$.
Let $\epsilon$ be one for a free choice and zero otherwise. If
$\epsilon=1$ then $g=1+\mu$ since $g\le1+\mu$. For $c=0$ this forces a
strict increase of the root multiplicity in the special fibre of $P_0$.
The proof of [the discriminant bound (3)](mca-separant-discriminant.md#2-contact-at-one-fibre)
uses only index three, squarefreeness and $r<p$. In particular the same
Sylvester argument applies through degree twelve. It gives
$$
 d_y:=e(e-1)+\epsilon[c=0]\le\operatorname{ord}_y\operatorname{Disc}(P_0),
 \qquad
 \sum_y d_y\le(r-1)(rD+2x_*).                                       \tag{2}
$$
For $\epsilon=1,c=0$ necessarily $1\le e<r$. For $r=0$, use the free
chart everywhere and $\mu=c$. This case will use no discriminant.

## 4. One quotient and its local ranks

Use $m=4000$ and $(H,V,W,J,X_0)=(30000000000,5448,1829,864,1448)$.
In a low monomial $Z^cY_0^uY_1^iY_2^j$ put $x=i+j,t=u+x$.
A tuple $(h,v,w,l,x_0)$ imposes the six bounds
$$
 (c+t,t,x+j,j,t+2x,x+2j)\le(h,v,w,l,v+2x_0,3l).
$$
For $0\le i\le24$ take the coefficient of $Y_3^i$ in a space $U$ to
have tuple
$$
 P_i=(H-750i,V-(13-s)i,W-3i,J-2i,X_0-3i).
$$
For the multiplier space $U'$ put at level $i-1$, $1\le i\le24$,
the tuple $P_i$ reduced in its first two entries by $a,s$. These
deductions also reduce the fifth bound by $s$. They subtract the
actual maxima of $S$. For $R_0$ the increments of the six left sides
are at most $(750,13,3,1,19,4)$. The differences from a multiplier
level to the **same** level in $U$ are
$(750+a,13,3,2,19,6)$. Thus multiplication fits. Conversely, from
the leading coefficient in $Y_3$ of any multiple in $U$, subtract
the maxima of $S$ by additivity to recover its top multiplier in the
required layer. Subtract this multiple and descend. We obtain
$U\cap(f)=fU'$.

Let $N,J_t$ count the monomials and sum the **full** jet degrees in
$U$, with $R,J'_t$ the corresponding numbers for $U'$. Put $B=N-R$
and $K=D(J_t-J'_t)$. Suppose there is no proper section vanishing on
all assigned witnesses. The kernel is $fU'$. Take $B$ independent
evaluation rows. The [complementary minor ratio](mca-separant-discriminant.md#4-comparing-complementary-determinants)
is then a nonzero polynomial $\Pi(X)$ of degree at most $K-R\delta$.
The ordinary top-weight multiplication minor suffices here. Only
the local estimate will vary with the site.

Write $R_i(q),R'_i(q)$ for the low ranks of the indicated levels,
each numbered from zero in its space, with rank zero for $q\le0$.
Use the [exact low rank formula](mca-separant-discriminant.md#6-low-jet-degree-at-index-three)
with $J_1=l_0=l$. Define upper and lower bounds for the ranks of
the two spaces as follows.
$$
\begin{array}{ll}
 O_0(q)=\sum_i[R_i(q)-R_i(q-3i)+R_i(q-4i)],&
 I_0(q)=\sum_i R'_i(q-i),\\
 O_1(q)=\sum_i R_i(q),&
 I_1(q)=\sum_i R'_i(q).
\end{array}
$$
For the original chart use the replacement of $T^{3i}Y_3^i$ and
the coefficient of $E^i$ after setting $C=C'+TE$, as in that proof.
Every low coefficient fits one level earlier even after multiplying
by a single lower jet or by $Z$, since $13-s\ge1$ and the fifth
allowance changes by $19-s\ge7$. For the free chart the level sums
are exact. The lower jets only involve $v,w_2,F$, so different powers
of $C$ are independent even modulo $T^q$.

In the chosen chart multiplication by $f$ embeds an image of length
at least $I_\epsilon(q-\mu)$ into the outer image modulo $T^q$.
Indeed if the order is $g'\le\mu$, the multiplication image has
the inner rank at $q-g'$ by additivity. This rank is nondecreasing
in the cutoff. The marked rows annihilate the multiplication image.
Consequently, with $m_y$ selected rows marking $y$, we have
$$
 \operatorname{ord}_y\Pi\ \ge\ m_y q-O_\epsilon(q)+I_\epsilon(q-\mu)
                                                                   \tag{3}
$$
at every nonnegative integer $q$. The global matrices defining $\Pi$
are unchanged.

## 5. Summing the estimates

Fix $s$ and freeze $\theta=R/B$ at $a=749$. At both $a=s,749$ we
have $B>0$ and $0<\theta B\le R$. For $r>0$ set $o=\lfloor(s-1)/2\rfloor$
if $r\le4$ and $o=1$ otherwise. For $r=0$ take $o=0$. At the site put
$$
 q=m+\theta(o-b),\qquad v=\operatorname{round}(q-7s/10-b/2-(1-\epsilon)),
 \quad t_*=I_\epsilon(v+1)-I_\epsilon(v).
$$
Here ties round to even. Interpolate (3) at the two neighboring integers
of $q$. Use the supporting line through $v,v+1$ for the inner rank,
a sum of positive parts. Thus (3) still holds with the last two terms
replaced by $-L_y^*$, where
$$
 L_y^*=O_{\epsilon,\mathrm{lin}}(q)-I_\epsilon(v)-(q-v)t_*+t_*\mu .
$$
This only interpolates complete inequalities with the same right to
charge the chosen cutoff. No convexity of a signed difference is used.

Put $G=BA(m+\theta o)$. Summing marked terms over the chosen rows
and applying (1) gives
$$
 G-\theta B\Delta_Q-\sum_y L_y^*\le\deg\Pi\le K-R\delta.              \tag{4}
$$
It suffices to find site credits $h_y$ with
$$
 \sum_y h_y\le n(\delta-\Delta_Q),\qquad
 K+nL_y^*<G+R h_y\quad\text{at every site}.                         \tag{5}
$$
Indeed summing the strict inequalities, dividing by $n$ and using
$\theta B\le R$ contradicts (4).

For $1\le r\le12$, in increasing order take
$$
 j_r=(1,1,2,2,3,4,5,5,6,7,7,8)_r,\qquad
 C_*=\min\left(\frac{A}{2j_r},\frac{n}{2\max(1,r-1)}\right),
$$
$$
 h_y=D+rD+nc+C_*\left(d_y-\frac{Dr(r-1)}n\right).
$$
The coefficient $C_*$ is fixed for the grid, even when the two charts
alternate. Equation (2) bounds the sum of the last terms by
$2C_*(r-1)x_*\le nx_*$. This proves the first part of (5) by (1).

Check the strict part of (5) for $1\le r\le s\le12$, $a=s,749$,
**every** integer $0\le b\le s-r$, $c=0,1$ and $0\le e\le r$.
Use both charts with the exclusions following (2). At $c\ge1$
the bonus is zero and each additional content order increases the
margin by $n(R-t_*)\ge0$. For fixed $s,r,b,\epsilon,c,e$ all scalar
counts are untruncated and affine in $a$. The fixed $\theta$ keeps
$q,v$ unchanged, so both height endpoints suffice. In contrast the
slope $t_*$ varies with $b$. Checking only the endpoints of $b$ by
this argument would be unjustified.

For $r=0$ we have $s=b=0$, $\Delta_Q=0$, $q=m$, $\mu=c$, and the
free-chart slope $t_*$ is the same at all sites. The required
aggregate replacement for (5) follows from
$$
 R\delta-t_*\sum_y c
 \ \ge\ RD+(R-t_*)(\delta-D)
 \ \ge\ RD+3D(R-t_*).
$$
Thus check $K+n(L_y^*-t_*c)<G+RD+3D(R-t_*)$ at $a=0,749$.

The 12,378 comparisons have minimum margins after division by $mB$
and flooring of **1,737,809** in the original chart and **54,065**
in the free chart. The latter occurs at $(s,r,a,b,c,e)=(12,5,12,5,0,3)$.
This proves the required nonmultiple exists for every remaining
index-three assignment.

## 6. The cost of one section

Use [the label count](mca-separant-discriminant.md#7-bounding-the-number-of-labels)
with these parameters. The Primary third exponent still allows at most
ten distinct order-three factors. Charge the scalar and lower orders at
$(2600,92,40)$, then the following entry and section pairs for the
two directional derivatives of $P_5$. Each has positive unit costs.
The Middle section uses 1907 as a conservative upper cap in this
calculation alone.

| Round | Entry body | Section | Ceiling |
|---|---|---|---:|
| Lower orders | $(2600,92,40)$ | | 1088602882401677997579238872018722752 |
| Bridge | $(2600,92,38)$ | $(3100,114,46)$ | 28418214626048674393258127018196542911 |
| Singular | $(1650,69,18)$ | $(1650,69,18)$ | 1414058781377526734026736692113085965 |
| Early | $(1650,69,18)$ | $(5000,231,94)$ | 6096620767790413306701562911322158817 |
| Middle | $(750,28,9)$ | $(600000,1907,784)$ | 8953670866154947495642460607308547264 |

This totals $45971167923773239927208126100959057709$. There is at
most one remaining factor. Pay just one of the next three ceilings.

| Case | Entry or grading | Section or direction | Ceiling |
|---|---|---|---:|
| Last removal | $(750,13,4)$ | $(40000000,8172,3360)$ | 29525616414391029759239458174303047968 |
| Index four | $(749,6,2)$ | $(1001572900,39850,11800)$ | 4713809292892868013311074051890758400 |
| Index three | $(749,12,1)$ | $(30000017976,5736,1829)$ | 80087370918416832130112614962853842696 |

In the third row solve for $Y_3=-R_0/S$ and clear with $S^{24}$.
At level $i$ the increase relative to the low coefficient caps is
bounded by $750i+749(24-i)$ in total degree, $13i+s(24-i)$ in jet
degree and $3i$ in index. This gives exactly the upper direction
shown, using $s\le12$. Irreducibility and nondivisibility give a
nonzero section. Return to ordinary derivatives by constant
rescaling. In the two graph cases the cleared recurrence, three cuts
and the charge for common curves are as in
[pooled degrees §4](mca-pooled-degrees.md#4-the-cost-of-the-last-section),
using the original strict factor and original nonjoint supports.
For grading $Y$ and upper direction $u$ the ceiling is that of
$(k+4)^3 D_uP_4(Y)/4$. At index three the embedding uses $2Y$ and
cut degree $(k+4)/2$. Using a bound for a degree-eight factor in
place of the degree-thirteen one would undercharge this branch.

The total is at most $126058538842190072057320741063812900405$ bad
scalars. The BLS scalar prime divided by $2^{128}$ and rounded down
exceeds this by $28036648779768584371501413463088624080$. This proves
the safety assertion for all integer error counts at most $n-A$.

## 7. Checking the argument

The [main verifier](../../../scripts/probes/probe_mca_local_charts.py)
checks all stages, both endpoint heights, all integer orders at index
four, the two-chart comparison and the costs. It evaluates the costs both
by explicit gradients and by exact finite differences. Its optional
lattice mode recomputes each low rank by counting integer points. The
[independent verifier](../../../scripts/probes/probe_mca_local_chart_checks.py)
instead tabulates the distribution of low orders at fixed index caps.
It also checks the two choices at degree zero and all Sylvester entry
costs through degree twelve.

For the distribution calculation, put $w,l$ for the low index and second
exponent caps. Below $t=w$ every order is below the cutoff by $q>2w$,
and the means agree by triangularity. At $t\ge w$ before the moving
cap $t+2x\le v+2x_0$, the order minus $t$ is independent of $t$.
The verifier tabulates this integer and takes two prefix sums to get
the sum of positive parts for each cutoff. If the moving cap reduces
the maximum $x$ to $w-a$, only $j<a$ changes. In that range each
contributing rank term is in the first part of the order formula
where the two gains are equal. With $Z=q-t+w$ the old deficits are
$Z-j-3u$ and the new ones $Z-a-3u$ for consecutive $u\ge0$. The
checked inequalities ensure the positive terms lie in that first
part. Summing their difference gives the correction.

```sh
python3 scripts/probes/probe_mca_local_charts.py
python3 scripts/probes/probe_mca_local_chart_checks.py
python3 scripts/probes/probe_mca_local_charts.py --lattice
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaLocalCharts.lean
```

The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/McaLocalCharts.lean)
covers coefficient extraction for the free chart, the supporting line,
the content and degree-zero estimates, the summed discriminant credit,
the contradiction from the site inequalities and the numerical implication
of the prices. The existence of the assigned factor, the geometry,
the rank data and their application to production MCA remain written
arguments with numerical checks.
