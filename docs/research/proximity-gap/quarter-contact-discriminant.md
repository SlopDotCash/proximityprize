# Quarter-rate MCA from two weighted multiplicities

At length $n=2^{30}$, dimension $k=2^{28}$ and tolerance $2^{-128}$,
**588,118,972 errors are safe** for every injective grid over a prime
field at least as large as the BLS scalar field, at every positive
interleaving width. The first failure, if it exists, is at least
**588,118,973**. This improves the
[previous written bound](quarter-fourth-reserved.md) by **15,911**.

This proof uses [exact arithmetic](../../../scripts/probes/probe_quarter_contact.py).
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PrizeContactDiscriminant.lean)
proves the two discriminant budget inequalities used below. The local
valuation argument, factor selection and geometric assembly are written.
The exact first failure is open.

The key step is to examine the three possible coefficients of derivative
index four separately. For two of them, large contact forces a rational
function through many received values. On those sites a witness either
agrees with this rational function identically or has few marked hits.
The latter case lets us reduce the auxiliary order on just those sites.

## 1. The final factor and two order profiles

Put
$$
 D=k-1,\quad A_0=485643202,\quad G_*=20350,\quad A=A_0-G_*=485622852.
$$
Use the projection, strict assignment, singular removal and geometric
cuts of [mixed jets](mca-quarter-mixed.md) with
[one final factor reserved](quarter-mca-reserved.md). Keep one witness
per bad scalar with its original nonjoint support. Mark any $A$ hits on
that support. The parameters for all cuts appear in §6.

We treat the interval of IDs 5 and 6. This is a single regular irreducible
factor $f$ of height $171\le h\le214$ (total degree including scalar
$Z$), jet degree 11, derivative index four, and joint second/third jet
degree one. Its weighted degree is $\delta=11D+E$, $0\le E\le 3D$,
with weights $1,D,0$ on $X$, the jets, and $Z$, respectively.
Write $g_x$ for its free Taylor contact at site $x$ with received
line $L_x(Z)$. The nonzero evaluated separant gives
$\sum_{x\in I} g_x\le\delta+A-D$ on each marked set $I$.

Use the [signed comparison](pp26-fourth.md#the-remaining-comparison)
without the optional positive-jet cap. Both profiles use
$$
(m,H,V,W,L,U,K,M)=(1000000,125000000000,1765000,853600,246000,
492000,405000,831400).
$$
Subtract the factor's actual maxima $(h,11,4,1,2,1,3)$ in the last
seven entries. With global counts $N,J$, enlarged local ranks $R$,
and primes for this subtraction, let $B=N-N'$,
$q_g=(m+(6-g)\iota)_+$ and
$$
 T_g=\frac{B[mA_0+\iota(5A_0+D-\delta)]+N'\delta-D(J-J')
             -n(R(q_g)-R'(q_g-g))}
           {(m+5\iota)B}.
$$
A proper section through the assigned witnesses exists if
$\sum_x T_{g_x}>nG_*$. The slope in $E$ is
$\beta=(N'-\iota B)/((m+5\iota)B)>0$.

At $E=0$ the exact floors are as follows. An entry for a range is the
minimum over all orders in that range. The first zero rank pair includes
all subsequent orders. Every comparison uses both height endpoints.
After the positive denominator is cleared, dependence on height is
affine because $H-214>\max(V,m+6\iota+W)$.

| $\iota$ | $h$ | $g=6$ | $g=7$ | all other $g$ | minimum saving in §5 |
|---:|---:|---:|---:|---:|---:|
| 46230 | 171 | 62 | 102 | 1732092 | 3876037 |
| 46230 | 214 | 0 | 329 | 1732559 | 3876036 |

| $\iota$ | $h$ | $g\le3$ | $4\le g\le6$ | $g\ge7$ | $n\beta$ |
|---:|---:|---:|---:|---:|---:|
| 42100 | 171 | 16809141 | 873960 | −805943 | 5927057 |
| 42100 | 214 | 16807889 | 873896 | −805709 | 5926331 |

Suppose both comparisons fail. Let $G=\{x:g_x=6\text{ or }7\}$,
$o=n-|G|$, $b=|\{x:g_x\ge7\}|$, and $a=|\{x:g_x\le3\}|$.
The first row has $\beta\ge1/500$ and every entry strictly positive at
$E=0$, including the entry of floor zero. Consequently
$$
 E\le500G_*<17000000,\qquad 1700000o\le nG_*,\qquad o<21000000.
$$
The second gives
$$
 873000n-1679000b+15127000a+5900000E\le nG_* .
$$
Since $(873000-G_*)n>2\cdot1679000D$ and the coefficients of $a,E$
both exceed $2\cdot1679000$, we have the joint bound
$$
                         b>2(D+E+a).                         \tag{1}
$$
Grouping all orders at least seven together pays for the actual degree
excess and for the sites below order four. Replacing both losses by their
worst possible values separately would weaken this step.

## 2. Contact constraints on the three coefficients

Work over $K_0=\mathbb F_p(Z)$. Use ordinary derivatives, writing
$Y,v,B_2,B_3$ for the jets. Only the following monomials in the
positive jets can have index four:
$$
 Q=[v^4]f,\qquad R=[v^2B_2]f,\qquad S=[vB_3]f.
$$
Each coefficient is a polynomial in $X,Y$ over $K_0$. Their weighted
degrees are at most $7D+E,8D+E,9D+E$, respectively. At $x$, put
$T=X-x$, $l=L_x(Z)$ and expand in $T,Y-l$. In the table every
coefficient of $T^i(Y-l)^j$ satisfying the displayed test vanishes.

| Target | Prior identities | Contact used | Test |
|---|---|---|---|
| $Q$ | none | $g=4,6,7$ | $4i+j<g$ |
| $R$ | $Q=0$ | $g=6,7$ | $2i+j<g$ |
| $S$ | $Q=R=0$ | $g=6,7$ | $4i+3j<3g-2$ |

Here $g_x\ge g$ suffices. For $S$ the verifier also checks $2i+j<g$.
The weights in the last line allow the term $T^4$ at order six.

For completeness, the following finite elimination verifies the table
uniformly in the stated primes. In each fixed jet grade $t$, take the
source basis
$T^i(Y-l)^j v^r B_2^s B_3^u$ for $0\le i<g$,
$j+r+s+u=t$, $r+2s+3u\le4$, $s+u\le1$. Delete the columns ruled out
by the prior identities. Centre the jets by substituting
$$
 Y-l=T v-T^2 b_2+T^3 b_3-T^4 e,\qquad B_2=2b_2,\qquad B_3=6b_3.
$$
Every output coefficient below $T^g$ vanishes by free contact. In the
expansion, choosing $b_2,b_3,e$ respectively $a_2,a_3,a_4$ times
contributes the multinomial coefficient times
$(-1)^{a_2+a_4}2^s6^u$ at horizontal exponent
$i+j+a_2+2a_3+3a_4$. The matrix separates by $t$.
For each requested vanishing, reduce the corresponding coordinate
row against these output rows. The verifier uses rational elimination,
checks every inverted pivot has numerator and denominator nonzero modulo
all eligible primes, and gets zero remainder in every case. Thus the
implication holds over $K_0$. It suffices to take $j<g$ at the target.
There are four checks at order four and respectively $(8,12,15)$
and $(10,16,20)$ at orders six and seven.

## 3. The fourth power

If $Q\ne0$, repeat the [fourth-power argument](pp26-fourth.md)
using (1) and the following larger vertical divisor. Write
$W_0=\prod_{g_x\ge4}(X-x)$, of degree $n-a$.

* If $\deg_Y Q=7$, take $C=Q$ and $d=7$. Degree six is impossible
  because the leading coefficient would vanish at all $b$ high sites,
  exceeding its degree $D+E$.
* If the degree is at most five, $Q$ vanishes identically on every site
  in $G$ by §2. The degree-four and degree-five coefficients have
  horizontal degree at most $3D+E<|G|$, so both are zero. At degree at
  most three, the order-four test gives $W_0\mid Q$. Take $C=Q/W_0$.
  Its weighted degree is at most $3D+E+a$, so $d=\deg_Y C\le3$.
  At each site of $G$ or of order at least seven, $C(x,Y)$ is
  $Q_X(x,Y)/W_0'(x)$ and has multiplicity at least two or three,
  respectively. If $d<3$, all high sites annihilate $C$. Division by
  their vanisher leaves degree at most $3D+E+a-b<D$. Thus $C$ would
  be independent of $Y$ and vanish on $G$, contradicting
  $3D+E+a<|G|$.

In both cases $C(x,Y)$ has a root at $l$ of multiplicity at least $d-1$
on $G$, and at least $d$ at every high site. Write $c_0,c_1,c_2$ for
its top three coefficients in descending order. Their horizontal degrees
are at most $E+a,D+E+a,2D+E+a$. The polynomial
$2d c_0 c_2-(d-1)c_1^2$ vanishes at the high sites, hence identically
by (1). Applying the [square identity](../../../ArkLib/Research/ProximityGap/Frontier/PrizeFourthQuarter.lean)
on $G$ gives
$$
                        d c_0(x) L_x+c_1(x)=0.
$$
Every marked witness hits $G$ at least $A-o>D+E+a$ times, so
$d c_0(X,z)P_z(X)+c_1(X,z)$ is identically zero. At least
$|G|-E-a\ge k$ sites in $G$ have nonzero symbolic $c_0$.
The rational count in §5 applies. We can now suppose $Q=0$.

## 4. Discriminant estimates and rational factors

For a nonzero polynomial $C\in K_0[X,Y]$ define $m_{i,j}(C,x)$ as
the minimum of $i a'+j b'$ over nonzero coefficients of
$T^{a'}(Y-l)^{b'}$. These orders and the weighted degree
$\Delta=\deg_{(1,D)} C$ are additive under products, by taking the
corresponding extremal parts in a polynomial ring over a field.

For an irreducible factor $C$ of $Y$-degree $d\ge2$ we claim
$$
 4D\sum_{x\in G}m_{2,1}(C,x)\le3n\Delta,\qquad
 8D\sum_{x\in G}m_{4,3}(C,x)\le15n\Delta.                   \tag{2}
$$
Indeed $d\le9<p$, so its binary discriminant in $Y$ is nonzero by
primitivity and separability. Its horizontal degree is at most
$(d-1)(2\Delta-dD)$, since its coefficient degree is $2d-2$
and its index weight is $d(d-1)$.

Here is the local calculation. For a fixed site use the variable $Y-l$.
A projective change fixing zero can put infinity away from the roots of
the reduction. The reduction is nonzero by primitivity and $K_0$ is
infinite. This change preserves all orders above. It substitutes a unit
times the vertical variable, multiplies the polynomial by a unit in the
completed local ring, and has an inverse with the same properties.
It multiplies the binary discriminant by a nonzero constant. The new
leading coefficient is a unit, so in a splitting field of $K_0((T))$
all root valuations $a_i$ are nonnegative, normalised by $v(T)=1$.
Allow an infinite valuation for a zero root.

Put $c(t)=\#\{i:a_i\ge t\}$. Factoring into linear terms gives
$$
 u=m_{1,1}=\int_0^1 c(t)\,dt,\quad
 m_{2,1}=2\int_0^{1/2} c(t)\,dt,\quad
 m_{4,3}=4\int_0^{3/4} c(t)\,dt .
$$
For example the last order of a linear factor is $\min(3,4a_i)$.
The product rule over the valued extension follows by taking initial
forms, or by scaling the vertical variable to the indicated valuation
and using multiplicativity of the Gauss valuation.
The integer discriminant valuation $q_x$ is at least
$\int_0^1 c(t)(c(t)-1)\,dt$, by the product of squared differences.
Averaging separately on each side of the indicated cut gives
$$
\begin{aligned}
 q_x &\ge u(u-1)+v^2, &&v=m_{2,1}-u,\\
 3q_x&\ge 3u(u-1)+w^2, &&w=m_{4,3}-3u.
\end{aligned}
$$
For the second line the averages are $u+w/3$ and $u-w$. All of
$u,v,w$ are nonnegative integers. Set all local quantities to zero
outside $G$. The sum of the $q_x$ is bounded by the degree above.

For clarity, the integer inequalities used to sum these bounds are
$$
\begin{aligned}
 (d-1)(2(u+v)-d)&\le2q_x,\\
 (d-1)(8(3u+w)-9d)&\le24q_x && (d\ge3),\\
 2(3u+w)&\le3q_x+6 &&(d=2).
\end{aligned}
$$
The first follows by adding $z(z-1)\ge0$ for $z=u+v-d+1,u-v$.
In the other two, $w^2\ge3w-2$ gives $q_x\ge u(u-1)+w$ by
integrality. This suffices for $d=2,3,4$ by completing the integer
squares in $u$. For $d\ge5$ the difference in the middle line is at least
$$
 6(2u-d)^2+2(2w-d+1)^2+d^2-5d-2,
$$
which is nonnegative, including at $d=5$ since $2u-5$ is odd.
Summing, using $4D\le n$ and $dD\le\Delta$, gives (2).
The Lean theorems `two_total` and `four_three_total` prove this integer
step from the local and total bounds. Horizontal-only factors satisfy
(2) too. Their two order sums are at most $2\Delta$ and $4\Delta$.

If $R\ne0$, §2 gives
$$
 \sum_{G}m_{2,1}(R,x)\ge6(n-o)+2D-o>
               \frac{3n(8D+E)}{4D}.
$$
Here at least $b-o>2D-o$ sites in $G$ have order seven.
If $R=0$, $S\ne0$ since the index is four. In this case
$$
 \sum_{G}m_{4,3}(S,x)\ge16(n-o)+3(2D-o)>
               \frac{15n(9D+E)}{8D}.
$$
Both strict comparisons use the loose bounds on $E,o$ from §1.
By additivity some irreducible factor violates the corresponding bound
in (2). It must have degree one in $Y$.

## 5. Lower order at the sites on a rational graph

Lift the selected factor to a primitive $C=c(X,Z)Y+d(X,Z)$ over
$\mathbb F_p[Z]$. By Gauss's lemma it divides the original coefficient
polynomial there. Its scalar degree is at most $h$. Put $r=\Delta/D\ge1$
for its weighted degree $\Delta$. At any site where $C(x,L_x)=0$,
$c(x,Z)\ne0$ over $K_0$ by primitivity in $Y$.
The two orders there are exactly 1 and 3, respectively, and are zero
off that graph. Consequently
$$
 J=\{x\in G:C(x,L_x)=0\},\qquad |J|>\tfrac58 r n.
$$
In the case from $R$ we even have $|J|>3rn/4$.

Separate the labels with $C(X,z,P_z(X))=0$ identically. Choose $k$
sites in $J$ with nonzero symbolic leading coefficient. At most $kh$
labels make any of the chosen coefficients vanish. For every remaining
identity label the witness agrees at those sites with the received lines,
so it is the specialization of a single affine family by interpolation.
On its original nonjoint support there is a site with nonidentical affine
discrepancy, accounting for at most one label per site. The identity
labels thus cost at most $kh+n$. The same proof applies to the relation
in §3, whose coefficients also have scalar degree at most $h$ because
$W_0$ is monic and independent of $Z$.

For the other labels $C(X,z,P_z(X))$ has degree at most $rD$, so at
most $rD$ marked hits belong to $J$. Return to the profile $\iota=46230$
and decrease its local auxiliary order by $c_*=10000$ at every site of
$J$. This changes no global caps. In the signed minor argument the
lower bound for the sum of marked orders on each remaining witness
decreases by at most $c_*rD$. At a site in $J$ replace $R(q_g)-R'(q_g-g)$
in the local cost by $R(q_g-c_*)-R'(q_g-c_*-g)$. Here $R$ denotes the
rank function from §1. Both new orders are positive on $J$. Multiplication
by $f$ still embeds the smaller local image into the larger one.
The last column in §1 measures the resulting increase in $T_g$,
uniform for $g=6,7$ and independent of $E$. The net comparison per site
is therefore greater than
$$
 r\left(\frac58\,3800000-\frac{10000 D}{m+5\iota}\right)>G_*.
$$
This uses just $T_g>0$ before discounting. Hence a proper section
exists for all the remaining assignments. The identity count must be
**added** to this section's cost when the two types coexist.

## 6. Complete traversal

Retain [the uniform and signed formulas](mca-quarter-mixed.md) and the
[three-round price](quarter-mca-reserved.md). The entry triples remain
$(2120,121,52),(1450,80,23),(625,36,11)$. The following table gives
the exact uniform parameters and the minimum surplus floor after all
applicable division tests, in units of $mN$. All corner tests are
unchanged. Primary and Early retain caps $2j+3\ell\le49,112$ respectively.

| Stage | $m$ | $H$ | $V$ | $W$ | $L$ | $U$ | Floor |
|---|---:|---:|---:|---:|---:|---:|---:|
| Primary | 67 | 2120 | 121 | 52 | 14 | 28 | 836 |
| Bridge | 80 | 2279 | 144 | 62 | 16 | 34 | 25 |
| Early | 150 | 4065 | 271 | 117 | 33 | 63 | 10833 |
| Middle | 1500 | 180000 | 2713 | 1170 | 345 | 690 | 80093 |
| Short | 60000 | 840000 | 108545 | 49530 | 13440 | 26880 | 7100 |
| Tall | 18300 | 44500000 | 33106 | 14320 | 4201 | 8402 | 6721 |

For the remaining [signed IDs](mca-quarter-intervals.md) use the mixed
jet parameters of IDs 0, 1, 3, 4, 7, 8 and 9, including the height
extension to 214. The 358 order entries give respective worst floors
4641, 11339, 58836, 152588, 11744, 285086 and 1034302. ID 2 can be
dropped. The direct bill with the actual survivor reserved covers
degrees nine and ten through heights 216 and 190 respectively, and
ID 3 begins at 191. Degree eleven is direct through height 170.
For joint second/third degree one the combined interval of IDs 5 and 6
now uses §§1–5. For joint degree two use ID 7.

The [cleared section](mca-quarter-cleared.md) for either profile has
caps at most $(125052398000,4225000,1099600)$ and cost
$130943080897039881199469669423504000000$.
The exhaustive traversal handles 17,520 triples directly and 46,840 by
section intervals. It tests both joint degrees, covering every weighted
degree from $\max(4,d)D$ through $67A-1$. Only one final factor can
remain after Middle. Before the identity labels the largest bill is
$154077189415266988643953979774239415639$ at $(h,d,w)=(241,7,4)$.
Conservatively add $214k+n=58518929408$ to that maximum. The resulting
bill is
$$
 154077189415266988643953979832758345047
 <154095187621958656428822154526901524485
 =\lfloor P_{\rm BLS}/2^{128}\rfloor.
$$
This bounds the number of bad scalars at $A$ agreements. The inherited
projection uses the original nonjoint supports, so the conclusion holds
at every positive width. Monotonicity gives the claimed integer bound.

## Reproduction

Run from the repository root.

~~~sh
python3 -B scripts/probes/probe_quarter_contact.py
uv run --no-project --with sympy python -B scripts/probes/probe_quarter_contact.py --only audit
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeContactDiscriminant.lean
~~~

The first program includes the local certificates, both order profiles,
second lattice specializations at the two critical orders including the
discounted orders, all inherited comparisons and the final price.
The separate audit checks all 64,360 prefix profiles with the factored
polar form and backward sums, 18 allocation coordinates by exact vertex
enumeration, the direct boundary and the cleared degree by finite
differences. Neither run constitutes a formalization of the geometry.
