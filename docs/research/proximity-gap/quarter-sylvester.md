# A mixed resultant at quarter rate

At $n=2^{30}$ and $k=2^{28}$, every injective grid over a prime field
with $p\ge P_{\rm BLS}$ is MCA safe through **588,205,629 errors** at
tolerance $2^{-128}$, at every positive interleaving width. This adds
**37,007** errors to the [high-order estimate](quarter-high-tail.md).
The first failing error count, if it exists, is at least **588,205,630**.

This is a written proof. Lean checks [the Taylor cancellations and ten
Sylvester orders](../../../ArkLib/Research/ProximityGap/Frontier/QuarterSylvesterOrders.lean)
and [the aggregate inequalities](../../../ArkLib/Research/ProximityGap/Frontier/QuarterCoupledContact.lean).
The [exact verifier](../../../scripts/probes/probe_quarter_sylvester.py)
checks the local implications, ranks and case coverage. The geometric
reductions, the passage between the local and global polynomial
identities, and the assembly of the operational bound remain written.

Previously the fourth-power coefficient was handled by showing that
a quadratic expression vanished at more sites than its degree.
Here the mixed term $v^2 B_2$ supplies a second polynomial. Its
combination with the fourth-power coefficient has extra local
divisibility. The resultant then vanishes on the whole line. The case
where one polynomial divides the other requires a further argument.

## 1. Two comparisons on one factor

Put
\[
 D=k-1,\qquad A_0=485643202,\qquad G=107007,\qquad A=A_0-G=485536195.
\]
Keep the scalar projection, the original nonjoint supports and $A$
marked hits per label from [the reserved calculation](quarter-mca-reserved.md).
Section 6 below gives the changes to that calculation. After removal
the case of interest is one regular factor $f$ with index four, jet
degree 11, total degree $170\le h\le214$ including the scalar, and
joint degree one in the second and third jets. Its weighted degree is
$11D+E$, $0\le E\le 3D$. Write $g_x$ for the free contact order and
\[
 a=\#\{g_x\le3\},\quad u=\#\{g_x\le5\},\quad
 b=\#\{g_x\ge7\},\quad c=\#\{g_x\ge8\}.
\]
Let $\mathcal G$ be the $n-u$ sites of order at least six. Call the $b$
sites of order at least seven high. At each site of $\mathcal G$ use
$g=\min(g_x,7)$ for the local arguments below.

Use the [signed comparison](quarter-high-tail.md#1-two-different-sets-of-sites)
with unchanged Base profile. In the second profile use
$(V,\iota)=(1769000,42000)$. The remaining common parameters
$(m,H,W,L,U,K,M)$ are
$(1000000,125000000000,853600,246000,492000,405000,831400)$.
Use the same subtraction $(h,11,4,1,2,1,3)$ from $(H,V,W,L,U,K,M)$.
As there, a positive sum $\sum_x T_{g_x}+n\beta E-nG$ supplies a proper
section. After clearing the positive common denominator all tests are
affine in $h$. These are floors of the endpoint minima.

| Profile | $h$ | $g_x\le3$ | $4,5$ | $6$ | $7$ | $\ge8$ | $n\beta$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Base | 170 | 11285197 | 1844639 | 64 | 96 | 1732081 | 2225699 |
| Base | 214 | 11283913 | 1844224 | 0 | 329 | 1732559 | 2224969 |
| 42000 | 170 | 16912124 | 4392319 | 894642 | −823376 | −855619 | 6059207 |
| 42000 | 214 | 16910845 | 4391900 | 894577 | −823137 | −855123 | 6058462 |

If both comparisons fail, the verified inequalities give
\[
\begin{aligned}
 1700000(u+c)+9000000a+2200000E &\le nG,\\
 894000n-1718000b-32000c+3490000u+12500000a+6050000E &\le nG.
\end{aligned}
\]
In particular
\[
 u+c<68000000,\qquad E+a<53000000,\qquad
 b>1.81D+2u+7a+3.5E. \tag{1}
\]
The decimal coefficients here are exact rationals.

## 2. Local cancellation

Work over $K_0=\mathbb F_p(Z)$ with horizontal variable $X$ and value
variable $Y$. Write $v,B_2,B_3$ for the positive jets. Set
\[
 Q=[v^4]f,\qquad R=[v^2 B_2]f,\qquad S=[vB_3]f .
\]
The brackets extract exactly the indicated powers of all positive jets.
Their $(1,D)$-weighted degrees in $(X,Y)$ are at most
$7D+E,8D+E,9D+E$. At one site write $T=X-x$, $l=L_x(Z)$ for the
received line, $y=Y-l$ and **$U_x=R+yQ$**. The orders in $T$ of the
coefficients in increasing powers of $y$ have the following lower bounds.

| $g$ | $Q$ | $U_x$ |
|---:|---|---|
| 6 | 2, 2, 1, 1, 1, 1, 0, 0 | 3, 3, 2, 2, 1, 1, 0, 0, 0 |
| 7 | 3, 2, 2, 1, 1, 1, 1, 0 | 4, 3, 3, 2, 2, 1, 1, 0, 0 |

Thus $m_{2,1}(U_x)\ge g$, where $m_{2,1}$ is the least $2i+j$ of
a nonzero $T^i y^j$ term. Take the order of zero to be infinite.
The first entry **three** at order seven for $Q$ is stronger than
the old $4i+j<g$ test.

Here is a derivation. In the [Taylor substitution](quarter-contact-discriminant.md#2-contact-constraints-on-the-three-coefficients)
set $v=1$ and write $y=T(1-Tb'+T^2c'-T^3e')$, $B_2=2b'$,
$B_3=6c'$. First separate homogeneous jet grades $t$ before setting
$v=1$. In one grade group the source terms by their horizontal exponent
minus their positive jet index, say $i-4$. Replace $Tb',T^2c',T^3e'$
by formal variables $z,w,s$ of weights $1,2,3$. A monomial of weight
$j$ in this group has horizontal exponent $t+i-4+j$ in the original
expansion. Thus the groups do not interfere. Divide out the common
power of $T$ and the formal unit $(1-z+w-s)^{t-4}$. With
$P=1-z+w-s$, the remaining expression is
\[
 Q_i+2zP R_i+6wP^2 S_i+
 JP+2zP^2K+6wP^3L+P^2M+2zP^3N+P^3F+P^4B.
\]
Here $Q_i,R_i,S_i$ have horizontal exponent $i$ and value exponents
$t-4,t-3,t-2$. The subsequent three coefficients have horizontal
exponent $i-1$, the next two $i-2$, then $i-3$ and $i-4$.
Absent or negative slots are zero. All coefficients of weight less
than $g+4-i-t$ vanish. Multiplication by the formal unit, in either
direction, preserves this condition.

For $i=0$, the constant and linear $z$ terms give the needed statements.
For $i=1,2,3$, the vanishing through weight $i+1$ gives $2(R_i+Q_i)=0$
by the three linear combinations in the Lean file. These are exactly
the cutoffs needed when $2i+t-3<g$. For $Q_i$ alone put $w=s=0$.
If all coefficients through degree $i+2$ vanish for $i=1,2$, the
polynomial in $z$ is zero since it has degree at most $i+2$.
Setting $z=1$ leaves only $Q_i$. This gives the required first
horizontal row and also $[T^2y^0]Q=0$ at $g=7$. Direct elimination
in the original coordinates checks all 47 implications by two
expansions, with denominators only 1, 2 and 4.

## 3. The determinants

For formal degrees $d,e$ use the Sylvester determinant with $e$ shifts
of the first input and $d$ shifts of the second, allowing leading zeros.
A coefficient order vector gives a lower bound on the order of each
entry. In each nonzero determinant term each row and each column is
used exactly once. The verifier minimizes the sum over all such
assignments by dynamic programming. The Lean proof independently gives
potentials for the columns and debits for the rows whose differences
fit below the individual entries. It proves divisibility of the
resultant over any commutative ring.

For a polynomial $C$ of vertical degree $d$ take the binary
discriminant up to a nonzero constant as the resultant of the two
partial derivatives of its degree-$d$ homogenization in the vertical
variables. For a coefficient order vector $(w_0,\ldots,w_d)$ in $y$,
the inputs have orders at least $(w_1,\ldots,w_d)$ and
$(w_0,\ldots,w_{d-1})$. This works also when a leading coefficient
specializes to zero. Translation by $l$ preserves this determinant up
to a unit. If $C$ has weighted degree at most $dD+e$, its discriminant
has horizontal degree at most $(d-1)(dD+2e)$. Indeed the two derivative
bounds are $(d-1)D+e$ and $dD+e$. The sum of the vertical indices in
each determinant term is $(d-1)^2$. Irreducibility over $K_0(X)$ gives
nonvanishing in degrees three and seven by separability.

These are the lower orders provided by Section 2.

| Determinant | Extra hypothesis | $g=6$ | $g=7$ |
|---|---|---:|---:|
| $\operatorname{Res}_{7,8}(Q,U_x)$ | none | 12 | 18 |
| Binary discriminant of the septic $Q$ | none | 8 | 12 |
| Same | $m_{2,1}(Q)\ge g-1$ | 11 | 16 |
| Same | $m_{2,1}(Q)\ge g$ | 15 | 21 |
| Binary discriminant of the cubic $C$ below | none | 1 | 3 |

For a hypothesis $m_{2,1}(Q)\ge j$, raise each order at value
exponent $i$ to at least $\lceil(j-i)/2\rceil$. In the cubic row,
divide out one horizontal zero from the first four entries for $Q$.
The extra horizontal order identified in Section 2 raises the first
order of the cubic at a high site to two.

## 4. The fourth-power branch

Suppose $Q\ne0$. As in the [degree selection](quarter-eighth-contact.md#2-the-nonzero-fourth-jet-branch),
degree six is impossible because its leading coefficient would vanish
at all $b>D+E$ high sites. At degree at most five the coefficients
at powers five and four vanish on $\mathcal G$ and have degree at most
$3D+E<n-u$. Thus $Q$ has degree at most three. The order-four test gives
\[
 W_0=\prod_{g_x\ge4}(X-x)\mid Q,\qquad C=Q/W_0 .
\]
Here $C$ has weighted degree at most $3D+E+a$ since $n=4D+4$.
It has a root at $l$ of multiplicity at least two on $\mathcal G$ and
at least three at high sites. The inequalities $b>D+E+a$ and
$n-u>3D+E+a$ rule out degrees two and below. When $Q$ has degree seven
instead, use $C=Q$. In both cases put $d=\deg_Y C$, $e=E+a$ for
the cubic and $e=E$ for the septic. Write $c_i=[Y^{d-i}]C$.

### Split factors

If $C$ is reducible over $K_0(X)$, factor it over $K_0[X,Y]$ into
two factors of positive vertical degrees $d_1,d_2$, absorbing any
horizontal content into one of them. Write $c_{ji}$ for the coefficient
of $Y^{d_j-i}$ in factor $j$. The weighted degrees are $d_jD+e_j$
with $e_1+e_2\le e$ by additivity. At all high sites except at most
$e$ zeros of $c_0$ both factors are pure powers up to scale. Thus
\[
 d_2c_{11}c_{20}-d_1c_{21}c_{10}=0
\]
there. The left side has degree at most $D+e<b-e$, so the identity
is global. On any site of $\mathcal G$ with $c_0(x)\ne0$, at least
one factor is a pure power of $Y-l$ since the total multiplicity is
at least $d-1$. Its normalized first coefficient determines both,
including when a factor repeats. Consequently $dc_0(x)l+c_1(x)=0$
on all but at most $e$ sites of $\mathcal G$. Every witness has
$A-u-e>D+e$ marked sites available for this relation.

### Irreducible cubic

The last row of the table forces discriminant order at least
$n-u+2b>6D+4(E+a)$. This exceeds the global degree, a contradiction.

### Irreducible septic

First, the mixed determinant is the **same polynomial** at every
site. Adding $(Y-l)Q$ to $R$ adds multiples of the shifted $Q$
columns to the shifted $R$ columns, within the nominal sizes.
Translation of the vertical variable has determinant one. Hence
\[
 \operatorname{Res}_{7,8}(Q,R)=\operatorname{Res}_{7,8}(Q,U_x).
\]
Its horizontal degree is at most $8(7D+E)+7(8D+E)-56D=56D+15E$
by the same index sum. But the first row of the table gives at least
$12(n-u)+6b>56D+15E$ zeros counted with multiplicity. The resultant
vanishes. Since $Q$ has exact degree seven, even with degree padding
on $R$ this forces
\[
 R=(\alpha Y+\beta)Q,\qquad \alpha,\beta\in K_0(X)
\]
by irreducibility, including the possibility $R=0$.

Write $r_i=[Y^{8-i}]R$ and $q_i=[Y^{7-i}]Q$. Let $j_1,j_2$ count
sites in $\mathcal G$ with $m_{2,1}(Q)\ge g-1,g$ respectively, using
the site's truncated $g$. From the discriminant rows, separately,
\[
 8(n-u)+4b+3j_1\le42D+12E,\qquad
 8(n-u)+4b+7j_2\le42D+12E.
\]
In particular $n-u-j_1>2E$ and $A-u-j_2>D+E$ by (1).

At each of the $n-u-j_1$ sites the leading horizontal coefficient of
$Q$ as a polynomial in $Y$ might vanish. Clear denominators first.
Coefficient comparison gives
\[
 q_0^2 U_x =
 \big[q_0(r_0+q_0)Y+r_1q_0-r_0q_1-q_0^2l\big]Q .
\]
The order of the bracket is at least two by additivity and Section 2.
Its linear coefficient in $y$ must vanish at $x$. The product
$q_0(r_0+q_0)$ has degree at most $2E$. Thus $r_0=-q_0$ identically.
The sharper cleared relation is now
\[
 q_0 U_x=(r_1+q_1-q_0l)Q.
\]
At every site outside the $j_2$ exceptions in $\mathcal G$, its
right-hand multiplier must vanish at $x$. This gives a relation of
weighted degree at most $D+E$ on more than $D+E$ marks of every
witness. Neither step divides by a specialized leading coefficient.

### Counting the labels

In each surviving case the relation has the form $c(X,Z)Y+d(X,Z)$,
with $c\ne0$, horizontal degrees at most $e,D+e$ respectively and
scalar degree at most $h$. Substituting a witness polynomial of
degree at most $D$ gives a polynomial in $X$ with more than $D+e$
roots. It is zero identically. There are at least $k$ sites
satisfying the symbolic relation with $c(x,Z)\ne0$. To see this,
the number satisfying the relation exceeds $D+e$ even on any marked
set, and at most $e$ sites have zero symbolic coefficient. The
[original-support argument](quarter-contact-discriminant.md#5-lower-order-at-the-sites-on-a-rational-graph)
now costs at most $kh+n$ labels. Indeed excluding at most $kh$
specializations allows interpolation on those $k$ sites, giving
one affine family. Each remaining nonjoint explanation has a
nonidentical affine discrepancy on its original support, contributing
at most one label per site.

## 5. If the fourth-power coefficient is zero

If $Q=0$ and $R\ne0$, the [contact discriminant proof](quarter-contact-discriminant.md#4-discriminant-estimates-and-rational-factors)
gives total $(2,1)$ order at least $6(n-u)+b$ on $\mathcal G$.
If $Q=R=0$, then $S\ne0$ since the index is four and joint degree is
one. In this case retain sites of orders **four and five** too.
At any positive contact the coefficient $S(x,l)$ is zero by setting
$T=0$ in the free contact identity. This gives $(4,3)$ order at
least three. The respective contributions on $\mathcal G$ are at
least 16 and 19 for orders six and at least seven. Thus the total
on the sites of order at least four is at least
\[
 16(n-u)+3b+3(u-a)=16n-13u-3a+3b.
\]
The two tests are strict by (1),
\[
\begin{aligned}
 4D(6(n-u)+b)&>3n(8D+E),\\
 8D(16n-13u-3a+3b)&>15n(9D+E).
\end{aligned}
\]
Apply the same factorwise discriminant estimate with the indicated
sets of sites. Its local and total bounds allow zero contributions
on the complementary set. Some primitive factor linear in $Y$, of
weighted degree $rD$ with $r\ge1$, gives a graph $J$ containing more
than $5rn/8$ of the retained sites. Identity labels again cost at most
$kh+n$.

For the remaining witnesses decrease the Base cutoff by 10,000 on
the subset of $J$ with $5\le g_x\le8$. Each loses at most $10000rD$
in marked order by the polynomial root bound for the graph. At each
changed site the **whole** new $T_{g_x}$ exceeds 3,800,000. At order
four or at least nine even the original $T_{g_x}$ exceeds that amount.
All other Base contributions are positive. The net normalized gain
therefore exceeds
\[
 r\left(\frac58\cdot3800000-\frac{10000D}{1231150}\right)>107007.
\]
This gives the required proper section. It uses the cost of the
discounted rank only at the four checked orders.

## 6. Remaining cases and total cost

Use the [high-order calculation](quarter-high-tail.md#4-the-other-intervals)
with the changes below. All degree and index cuts are inclusive. The
primary jet degree $\lfloor(67A-1)/D\rfloor$ is still 121. The three
entry triples are $(2264,121,52),(1512,80,23),(625,36,11)$.
The mixed uniform parameters are

| Stage | $m$ | $H$ | $W$ | $L$ | $U$ | $M$ | Minimum floor |
|---|---:|---:|---:|---:|---:|---:|---:|
| Primary | 67 | 2264 | 52 | 14 | 29 | 49 | 1878 |
| Bridge | 80 | 2380 | 62 | 17 | 34 | 58 | 5888 |
| Early | 153 | 4200 | 122 | 34 | 69 | 114 | 13237 |

Primary fits in Bridge. Bridge and Early check the three exits from
the second and third entry triples. In Middle, move the split for
index at least six to $311D/50$. Use $(2,2,6,311/50)$ above and
$(2,2,6,4)$ below, including equality in the upper interval. In the
lower interval only a single factor is possible because two cost
at least $8D+6$. Its integer excess is at most
$\lfloor(311/50-4)D/3\rfloor=\lfloor37D/50\rfloor$ by
[adaptive contact](mca-adaptive-contact.md#3-allocation-of-the-interpolation-steps).

Short uses the following full list of corners.
\[
\begin{gathered}
(241,10,3,10),\ (590,4,4,4),\ (495,5,4,5),\ (370,6,4,6),
\ (295,7,4,7),\\
(248,8,4,8),\ (221,9,4,9),\ (217,9,4,10),\ (215,9,4,21/2).
\end{gathered}
\]
In Tall use $J_*=9D+120000000$ in place of the old cut at
$9D+60000000$. The respective minimum floors of Middle, Short
and Tall are 531, 2441 and 7288.

At index four and degree 11 the direct calculation succeeds through
height 169. Sections 1–5 treat joint degree one from 170 to 214.
For joint degree two use
\[
 (m,H,V,W,L,U,K,M,\iota)=
 (1000000,125000000000,1766400,843800,244950,490300,314300,843800,44356).
\]
Subtract $(h,11,4,1,2,2,4)$ and keep the same clearing caps.
The minimum floors at 170 and 214 over the 30 contact orders are
107068 and 107007 with $\beta>0$. At height 214 and order
six the floor 107007 is attained. Increasing $G$ by one would fail
this particular rank comparison. This gives no failure witness.

Here are the other changed signed rows. The columns for weighted
degree use units of $D$, with $j_*=J_*/D$. Use the existing signed
pivot four at index five and six at index four.

| Row | Index | Jet degree | Height | Weighted degree | $(W,L,H,U,V,\iota)$ |
|---|---:|---|---|---|---|
| 0 | 5 | 2–7 | 2–625 | 4–8 | 69500, 19750, 210000000, 69500, 180850, 4031 |
| 1 | 5 | 8 | 8–625 | 8–9 | 70500, 20500, 210000000, 70500, 174900, 3962 |
| 3 | 4 | 10 | 189–201 | 10–11 | 86200, 23355, 202000, 46500, 180390, 583 |
| 10 | 5 | 9 | 9–625 | $9$–$j_*$ | 70000, 21000, 100000000, 70000, 170000, 3750 |
| 11 | 5 | 2–7 | 2–625 | $8$–$j_*$ | 70000, 20500, 100000000, 70000, 180500, 3990 |
| 12 | 4 | 9 | 215–220 | 9–10 | 85500, 23355, 210000, 46500, 181340, 600 |
| 13 | 4 | 10 | 202–214 | 10–11 | 85500, 23355, 202000, 46500, 180240, 550 |
| 14 | 4 | 9–10 | 215–216 | $10$–$21/2$ | 85500, 23355, 202000, 46500, 180290, 531 |
| 15 | 5 | 8 | 8–625 | $9$–$j_*$ | 70000, 20500, 100000000, 70000, 174950, 3815 |

The two choices of section in rows 1 and 15 cover degree eight on
opposite sides of $9D$, with both available at equality. Row 2 is
an exact alias of row 3. Rows 0, 1, 3, 4, 8–15 check 987 orders.
The respective minimum floors are 95734, 5726, 96849, 46433, 180231,
930096, 99098, 142130, 153421, 512770, 1111213 and 210029.
The verifier tests both joint degrees and the union of weighted-degree
intervals. Of 64,360 triples,
17,726 close directly and 46,634 by sections. The largest charge is
at $(114,16,4)$. Even adding the identity cost there gives
\[
\begin{aligned}
 &154094609464419317820567042773927745555+214k+n\\
 &\quad=154094609464419317820567042832446674963\\
 &\quad<154095187621958656428822154526901524485
 =\lfloor P_{\rm BLS}/2^{128}\rfloor .
\end{aligned}
\]
The proof provides no matching witness for first failure.

The current Lean aggregation also supports the larger reserve in the
[exact-multiplicity proof](quarter-multiplicity.md#1-where-the-previous-test-stops).
It uses the two separate Base floors at orders four and five and at
eight or more. Both are available in the table above. The numerical
test here retains the original reserve and the original inequalities.

## Reproduction

Use Python with assertions enabled. The independent audit also needs SymPy.

~~~sh
python3 -B scripts/probes/probe_quarter_sylvester.py
python3 -B scripts/probes/probe_quarter_sylvester.py --only audit
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuarterSylvesterOrders.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuarterCoupledContact.lean
~~~

The audit recomputes the signed and mixed critical ranks using
different lattice coordinates. It also checks the prefix on all
triples, the transverse choices, the adjacent direct charges at
heights 169 and 170, and the cleared degree by finite differences.
