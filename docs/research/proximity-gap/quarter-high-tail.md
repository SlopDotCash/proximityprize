# Keeping high-order contacts in the quarter-rate discriminant sum

At length $n=2^{30}$, dimension $k=2^{28}$ and tolerance $2^{-128}$,
**588,168,622 errors are MCA safe** for every injective grid over a
prime field with $p\ge P_{\rm BLS}$, at every positive width. The
first failure, if it exists, is at least **588,168,623**. This adds
**20,000** safe errors to the [joint-degree-two estimate](quarter-joint-two-extension.md).

This is a written theorem. The [replay](../../../scripts/probes/probe_quarter_high_tail.py)
checks the ranks and counts. The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/QuarterHighTail.lean)
checks the numerical implications, including a finite-set inequality for
the graph. The geometric part still uses the written proofs cited below.

## 1. Two different sets of sites

Use the [reserved prefix](quarter-mca-reserved.md) and the
[contact proof](quarter-contact-discriminant.md). Keep the original
nonjoint supports, marking $A$ hits of one witness per bad scalar. Write
$$
 D=k-1,\qquad A_0=485643202,\qquad G=70000,\qquad A=A_0-G=485573202.
$$
Consider the last regular factor $f$ of height $171\le h\le214$,
jet degree 11, index four, joint degree one in the second and third
jets, and weighted degree $11D+E$, $0\le E\le3D$. For its free
contact orders $g_x$ define
$$
 a=\#\{g_x\le3\},\quad u=\#\{g_x\le5\},\quad
 b=\#\{g_x\ge7\},\quad c=\#\{g_x\ge8\},\quad o=u+c.
$$
Keep all $n-u$ sites of order at least six in the discriminant sum.
Order seven is a lower bound at **every** one of the $b$ high sites.
For the subsequent local order reduction use only sites of order six
or seven. We will pay for the difference from the original undiminished
local contribution at order eight and above.

Use the signed comparison of [§1 of the contact proof](quarter-contact-discriminant.md#1-the-final-factor-and-two-order-profiles).
For both profiles take
$$
 (m,H,W,L,U,K,M)=(1000000,125000000000,853600,246000,492000,405000,831400).
$$
Here $M$ bounds $2j+3\ell$. Base retains $(V,\iota)=(1765000,46230)$.
The second profile takes $(1769000,37500)$. Both subtract
$(h,11,4,1,2,1,3)$ from $(H,V,W,L,U,K,M)$.

For clarity let $N,J$ be the population and total jet degree, $P,Q'$ the
subtracted counts and $B=N-P$. Let $R_g,S_g$ be the enlarged local ranks
at $m+(6-g)\iota$ and $m+(6-g)\iota-g$, respectively. Put
$$
 T_g=\frac{B[m A_0+\iota(5 A_0-10D)]+11DP-D(J-Q')-n(R_g-S_g)}
               {(m+5\iota)B},\qquad
 \beta=\frac{P-\iota B}{(m+5\iota)B}.
$$
If $\sum_x T_{g_x}+n\beta E>nG$ we have a proper section. Each
numerator after clearing the positive denominator is affine in $h$,
since $H-214>\max(V,m+6\iota+W)$. We check both endpoints through the
first order where both ranks vanish. These are floors of the minima.

| Profile | $h$ | $g\le3$ | $4\le g\le5$ | $g=6$ | $g=7$ | $g\ge8$ | $n\beta$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Base | 171 | 11285168 | 1844629 | 62 | 102 | 1732092 | 2225682 |
| Base | 214 | 11283913 | 1844224 | 0 | 329 | 1732559 | 2224969 |
| 37500 | 171 | 23067882 | 7198672 | 1882222 | −1739828 | −4211129 | 10242912 |
| 37500 | 214 | 23066635 | 7198258 | 1882157 | −1739587 | −4210400 | 10242170 |

Suppose both fail. All Base entries are strictly positive, including
the one with floor zero. Hence
$$
 1700000o+nE/500\le nG,\qquad o<45000000,\quad E\le35000000.
$$
The second comparison gives
$$
 1882000n-3622000b-2472000c+5300000u+14000000a+10240000E\le nG. \tag{1}
$$
Inserting $c=o-u$ gives
$$
 b>\frac{37}{20}D+\frac{27}{10}E+2u. \tag{2}
$$
The term $5300000u$ in (1) is useful twice. It pays for the low sites
absent from the discriminant sum, and it can be dropped in the
fourth-power branch.

## 2. If the fourth power is present

Write $Q=[v^4]f$ in the notation of the contact proof. If $Q\ne0$,
(2) gives $b>D+E+a$. Apply the [order-eight identities](quarter-eighth-contact.md)
and the same degree selection. The inequalities used there hold since
$E+o<D$, $7D+E<2(n-o)$ and $3D+E+o<n-o$. In detail, the selected
coefficient polynomial is $Q$ of degree seven in $Y$, or
$Q/\prod_{g_x\ge4}(X-x)$ of degree three in $Y$. Its nonzero leading
coefficient has horizontal degree at most $E+a$ and vanishes at all
$c$ sites of order at least eight. Thus $c\le E+a$.

Now (1) gives $b>2(D+E+a)$ because
$$
 (1882000-G)n>2D\cdot3622000,\qquad
 \min(14000000,10240000)-2472000>2\cdot3622000.
$$
The [fourth-power relation](quarter-contact-discriminant.md#3-the-fourth-power)
follows by the same root count, with $A-o>D+E+a$ and
$n-o-E-a\ge k$. The identity labels cost at most $kh+n$.

## 3. If the fourth power vanishes

Use $R=[v^2 B_2]f$, $S=[v B_3]f$ and the weighted orders from
[the local elimination and discriminant proof](quarter-contact-discriminant.md).
Every site with $g_x\ge7$ satisfies the order-seven identities by
truncation. Therefore when $R\ne0$ the total $(2,1)$ order on the
$n-u$ retained sites is at least $6(n-u)+b$. When $R=0$, the index
forces $S\ne0$, and its total $(4,3)$ order is at least
$16(n-u)+3b$. By (2) and the bounds on $u,E$,
$$
 4D(6(n-u)+b)>3n(8D+E),\qquad
 8D(16(n-u)+3b)>15n(9D+E).
$$
The discriminant argument applies to this larger subset since all other
local contributions may be set to zero. Some primitive factor linear
in $Y$ of weighted degree $rD$, $r\ge1$, has a graph meeting a set $J$
of more than $5rn/8$ retained sites. The identity-label argument applies
on $J$, which has size greater than $k$.

For the other labels reduce the Base cutoff by 10000 on
$J_0=J\cap\{6\le g_x\le7\}$. Each witness loses at most $10000rD$
in the marked sum since $J_0\subseteq J$. The rank saving in $T_g$
is greater than 3800000 per point of $J_0$. The $c$ higher sites already
contribute more than 1700000 apiece, without any cutoff change. Thus
$$
 3800000|J_0|+1700000c\ \ge\ 3800000|J|-2100000c.
$$
The normalized surplus before subtracting $G$ is greater than
$$
 r\left(\frac58\cdot3800000-\frac{10000D}{1231150}\right)
       -\frac{2100000\cdot45000000}{n}>106626>G.
$$
This proves the proper-section alternative for the remaining labels.
The argument uses no discounted rank assertion above order seven.

## 4. The other intervals

For joint degree **two** use
$$
 (m,H,V,W,L,U,K,M,\iota)=(1000000,125000000000,1765000,854000,
 243000,489000,345000,854000,45441).
$$
Subtract $(h,11,4,1,2,2,4)$ as in the
[separate joint-degree-two source](quarter-joint-two-extension.md).
At heights 171 and 214 the minima of $T_g$ have floors 73313 and 73532,
respectively, over 30 orders, and $\beta>0$. These exceed $G$ directly.
Keep the same larger clearing caps for both joint degrees.

Use the following changes from the previous uniform and signed parameters.
Write $J_*=9D+60000000$. The entry triples are $(2198,121,52)$,
$(1470,80,23)$, $(625,36,11)$. Uniform caps $V$ use
$\lfloor(mA-1)/D\rfloor$. Primary has height 2198. Bridge has height
2315 and tests the three exits from the second entry. Early uses
$(H,W,L,U,M)=(4080,119,34,68,112)$ and tests the three exits from the
third. Primary still fits in Bridge. The mixed subtraction by three
continues to hold at every division by a third-order factor.

* In Short use $(219,9,4,9)$ and $(215,9,4,10)$ for the last two
  corners. Degree nine is direct through height 216. Add a signed row
  for degree nine, index four, heights 217 and 218, $9D\le\delta\le10D$,
  with the caps and slope of row 3. The corner with threshold $10D$
  supplies higher weights at both heights.
* In Tall take $(2,2,5,J_*/D)$ and $(10,10,5,10)$ as the first two
  corners. Degree at least ten already gives $\delta\ge10D$.
* Set $(W,L,H,U,V,\iota)$ to $(70000,20500,100000000,70000,180900,4033)$
  in row 0 and $(70000,20500,100000000,70000,174950,3915)$ in row 1.
  Extend rows 1, 10 and 11 through $J_*$. Keep the split at $8D$.

All other choices are unchanged. In stage order, the six uniform
floors are 946, 2942, 7058, 33111, 12139, 1030. Signed rows
0, 1, 3, 4, 8, 9, 10, 11, 12 give floors 32418, 8944, 7697, 91767,
225010, 974597, 58024, 190172, 278843 over 565 orders.

The [complete traversal](../../../scripts/probes/probe_quarter_high_tail.py)
covers both joint degrees and every integer weighted degree at each of
64,360 triples. It handles 17,746 directly and 46,614 by sections.
The maximum before identity labels is attained at $(188,29,3)$.
Adding the identity allowance even there gives
$$
 154079295661146410198550423276220002270+214k+n
 =154079295661146410198550423334738931678
 <154095187621958656428822154526901524485
 =\lfloor P_{\rm BLS}/2^{128}\rfloor .
$$
This suffices for all the stated primes. The bound gives no matching
first-failure witness.

## Reproduction

~~~sh
python3 -B scripts/probes/probe_quarter_high_tail.py
python3 -B scripts/probes/probe_quarter_high_tail.py --only audit
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuarterHighTail.lean
~~~

The audit repeats the mixed and signed ranks in different lattice
coordinates. It checks the low-degree selections, the independent
prefix for every triple and the cleared degree by finite differences.
