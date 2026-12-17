# Splitting the scalar height at eighth rate

Set $n=2^{30}$, $k=2^{27}$ and $A=322265000$. On any injective grid
over a prime field $p\ge P_{\rm BLS}$, for every positive width and
every received pair, at most $\lfloor p/2^{128}\rfloor$ scalars have
nonjoint witnesses with $A$ or more hits. Thus Grand MCA is safe
through **751,476,824 errors** at tolerance $2^{-128}$. Any first
failure is at least **751,476,825**.
This gains 45,399 over the eighth-rate row of [signed minor](mca-signed-minor.md).
Every signed test below uses ordinary evaluations, including E2.
The geometric inputs remain written proofs. An exact threshold and
a Lean proof of this endpoint remain open.

For all four campaign rates at this length a first failure exists on
every grid in the sponsor range $P_{\rm BLS}\le p<2^{256}$. Indeed,
let $b=\lfloor p/2^{128}\rfloor$. Choose $b+1\le2^{128}$ distinct
supports of size $k+1$ by varying the choices within 128 disjoint
pairs and fixing the remaining sites. Write $c_S$ for the coefficient
of $X^k$ in interpolation on $S$, a linear functional supported exactly
on $S$ by Lagrange's formula. For random uniform $U$ and fixed
$W(x)=x^k$, each label $-c_S(U)$ gives degree below $k$ on its support,
whereas $W$ cannot have degree below $k$ there. Two such labels collide
with probability $1/p$, so some $U$ separates all of them by
$\binom{b+1}2\le b^2<p$. Repeat the pair in every column.

For unrestricted $p$, existence need not hold. Two labels witnessed on
the same support would by subtraction make both words joint there.
Consequently at most $2^n$ labels can be bad even with all supports
available, and primes above $2^{n+128}$ give safety at every radius.

## 1. Where to split

Put $k=n/8$, $D=k-1$, $\gamma=A-D$. Write $h,d,w,a$ for the actual
maxima of total degree including the scalar, jet degree $t$, jet index and
last exponent of a remaining factor $f$. Its weighted degree $\delta$ is
the maximum of site degree plus $Dt$. It matters here that $d$ and
$\delta$ can be tested separately.

Following the [quarter-rate calculation](mca-quarter-minor.md), use two
different $H/m$ ratios on the degree-ten factor of index six with $a=1$.
At $h=235$ the ratios are $2.4$ and $130000$. The split is
$$
 C_* = D+4A=1423277727,\qquad Q=C_*+24000000=1447277727 .
$$
The low row covers $[10D,Q]$ and the high row covers $[Q,13D]$.
In particular the low row continues **past** the critical value $C_*$.
Stopping there would leave the high row with a negative margin.

Here is the reason. In [signed minor](mca-signed-minor.md) §1 take $\mu=1$, so $e=0$.
For auxiliary caps $C=(H,V,W,L)$ write $N,J$ for population and sum of
jet degrees. Primes signify subtraction of $(h,d,w,a)$ from the caps,
and $B=N-N'$. With $g$ a local chart order, put
$$
 q_g=(m+i(b-g))_+,\quad
 \lambda_g=R(q_g;H,W,L)-R(q_g-g;H-h,W-w,L-a).
$$
Both local images omit the jet-degree cap, with $R$ given
by [capped rank](mca-capped-rank.md) (1) and zero at nonpositive order. Define
$$
 T_g(\delta)=B((m+ib)A-i(\delta+\eta))
             +N'\delta-D(J-J')-n\lambda_g.
$$
Use $\eta=\gamma$ except for $b=4$, where we take
$\min(\gamma,(\delta-4D)/3)$ on the single factor. This is the
regular-witness contact bound of [adaptive contact](mca-adaptive-contact.md) §§1,3.
The signed determinant gives a proper auxiliary if all $T_g>0$.
In brief, under full evaluation rank the complementary minor of
multiplication by the primitive factor bounds the degree of the common
determinant ratio by $D(J-J')-N'\delta$. The local image at order
$q_g$ contains the specified multiples from order $q_g-g$ on the reduced
caps, killed by every hit row. Thus the local loss is at most $\lambda_g$.
Summing the orders at the $A$ chosen hits per evaluation row gives
at least $(m+ib)A-i(\delta+\eta)$ per row before the local losses.
The strict inequality contradicts the degree bound. This uses only
the inclusion of the specified multiples from the signed proof.

When $b=g=5$ and $\eta=\gamma$, the interpolation order is $m$ and
$T_5(C_*)$ is independent of $i$. The slope in $\delta$ is $N'-iB$.
We first fit $W,L,V$ at this order and then vary $i$ against the
neighboring orders. The following entries are exact floors of
$T_5/(mB)$ at $(h,d,w,a)=(235,10,6,1)$, with the specified parameters.

| Row | $10D$ | $C_*$ | $Q$ | $11D$ |
|---|---:|---:|---:|---:|
| E2a | 213201 | 51788 | 4021 | −53931 |
| E2d | −242462 | −53422 | 2521 | 70392 |

Neither of these two fixed rows works throughout even $[10D,11D]$.
At larger heights a second issue arises. The order $g=0$ can dominate
and requires a smaller $i$ in the low row. For instance using $i=48400$
in E2c fails at $h=560,\delta=Q,g=0$ with floor $-2698$.
The final $i=48000$ works for every $g$. The upper order bounds are
small enough to check all orders directly.

## 2. Exact signed certificate

Each interval includes both endpoints. Intersect the stated degree interval
with $\delta\ge dD$. All numbers are unscaled. In this table $w,a$ are
$6,1$ for E1–E3 and E6, $5,1$ for E4–E5, and $6,2$ for Q1–Q2.
The last column is the minimum floor of $T_g/(mB)$.

| Row | $h$ | $d$ | $\delta$ | $m$ | $W$ | $L$ | $V$ | $H$ | $i$ | $b$ | Floor |
|---|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| E1 | 2–560 | 2–9 | $9D,13D$ | 400000 | 354358 | 97882 | 990000 | 90000000000 | 17200 | 5 | 50388 |
| E2a | 235–245 | 10 | $10D,Q$ | 10000000 | 10541200 | 2540570 | 23999000 | 24000000 | 58740 | 5 | 4021 |
| E2b | 245–275 | 10 | $10D,Q$ | 10000000 | 10541200 | 2540570 | 23999000 | 24000000 | 55500 | 5 | 174377 |
| E2c | 275–560 | 10 | $10D,Q$ | 10000000 | 10541200 | 2540570 | 23999000 | 24000000 | 48000 | 5 | 61797 |
| E2d | 235–560 | 10 | $Q,13D$ | 1000000 | 888400 | 245040 | 2432850 | 130000000000 | 39980 | 5 | 2521 |
| E3 | 2–560 | 11–12 | $11D,13D$ | 1000000 | 889890 | 245270 | 2385110 | 104000000000 | 40025 | 5 | 335 |
| E4a | 283–305 | 15 | $15D,16D$ | 10000000 | 10540000 | 2540000 | 23999000 | 24000000 | 49000 | 7 | 39874 |
| E4b | 305–325 | 14–15 | $14D,16D$ | 10000000 | 10540000 | 2540000 | 23999000 | 24000000 | 47000 | 7 | 236517 |
| E5 | 2–325 | 14–17 | $16D,18D$ | 400000 | 425000 | 110000 | 972600 | 40000000000 | 18000 | 7 | 143415 |
| E6 | 2–560 | 2–9 | $4D,9D$ | 400000 | 332333 | 91000 | 960600 | 40000000000 | 16401 | 4 | 31099 |
| Q1 | 2–560 | 2–9 | $4D,13D$ | 50000 | 42942 | 6620 | 120301 | 150000000 | 1776 | 4 | 423380 |
| Q2 | 2–560 | 10–12 | $10D,13D$ | 50000 | 45142 | 6808 | 121147 | 150000000 | 1735 | 5 | 331622 |

For each $d$ test every $0\le g\le b+\lceil m/i\rceil$ (after this
both ranks vanish). At each $g$ the expression is separately affine in
$h,\delta$ on either piece of $\eta$. Indeed $H-h_{\max}\ge
\max(V,m+ib+W)$, so $H$ and $H-h$ affect only the scalar multiplicities
in all contributing layers. Thus the four corners suffice, with the
extra breakpoint $D+3A$ for $b=4$ when inside. The normalization by
$B$ preserves any common lower bound by subtracting that bound times
$mB$ before interpolation. The $h$ range sometimes includes $h<d$,
which enlarges the numerical check. In particular $h=2,d=11$ is only
a bounding corner. The minimum for E3 is there at $11D,g=5$.

## 3. Coverage and costs

Apply scalar projection, full nonjoint supports, strict assignment
and regular-factor deletion as in [third quotient](mca-third-quotient.md) §§1–2 and
[signed minor](mca-signed-minor.md) §§1,4. Use the original exceptional estimate
(1) of [higher variation](mca-higher-variation.md) §2 on $(3400,160,66)$. For the uniform
tests of [signed minor](mca-signed-minor.md) §4 use the following parameters with
$V=\lfloor(mA-1)/D\rfloor$.

| Role | $m$ | $W$ | $H$ | $L$ | $V$ |
|---|---:|---:|---:|---:|---:|
| Primary | 67 | 64 | 3400 | 16 | 160 |
| Early | 121 | 118 | 5000 | 30 | 290 |
| Middle | 1200 | 1200 | 45000 | 300 | 2881 |
| Peel | 2200 | 2112 | 220000 | 528 | 5282 |
| Tall | 12000 | 11490 | 20000000 | 2959 | 28812 |
| Short | 6000 | 6060 | 112000 | 1515 | 14406 |

The primary surplus is $755118435041596$. Early and Middle use the
standard three transition corners to leave $(1170,57,16)$ and
$(560,32,10)$ respectively. Peel uses $(3,3,8,4)$, leaving index at
most seven. The uniform strip comparisons are all positive.
As in the signed proof, the general price on summed factor caps
$g=(x,y,z)$ and auxiliary caps $u=(H,V,W)$ is
$\lceil4k^3J_5((x,y,z+2);g,u)\rceil$ using [Hilbert cuts](mca-hilbert-cuts.md) §2.
Use the entry bounds $(3400,160,64),(1170,57,16),(560,32,10)$ for
these three rounds, with the following one exception.

If the final factor has $(h,d,w,a)=(234,10,6,1)$, all Early removals
together fit $(3166,150,58)$ by additivity, since the survivor was
present throughout. Apply the general price to the removed factors
with that sum bound and embedding body $(3166,150,60)$ as in the
surviving-factor argument of [Hilbert cuts](mca-hilbert-cuts.md) §3. This change affects
only Early. In particular the exceptional estimate stays unchanged.
The mixed price is linear in the actual factor argument before rounding,
with positive coefficients checked in the script.

If a pair remains its indices are $(3,3)$ or $(3,4)$. Keep the original
pair calculation from [signed minor](mca-signed-minor.md) §4, maximizing the index-three
charge with the remaining caps after a four. Otherwise take one last
alternative on a single factor.

* For index seven, or index six above $13D$, or five above $18D$,
  use Tall on $(560,32,7)$ with corners $(3,3,7,7),(3,3,7,4,1,D),
  (2,2,6,13),(2,2,5,18)$ in the notation of the signed determinant proof. The second
  uses reduced excess for $\delta<7D$. The high-degree rows include
  equality at the cutoff.
* At six below $13D$, $d\le12$. Q1 and Q2 cover every quadratic.
  For linear factors apply E6 and E1 at $d\le9$, E2a–E2d at $d=10$
  and $h\ge235$, and E3 at $d=11,12$. Use the direct linear price
  of [capped rank](mca-capped-rank.md) §3 at $d=10,h\le234$.
* At five, use the direct index-five price of [Hilbert cuts](mca-hilbert-cuts.md) §3
  on upper boxes $(282,15),(305,14),(325,13),(358,12),(393,11),
  (450,10),(500,9),(560,8)$. Short on $(560,32,5)$ uses
  $(x+1,y,5,y)$ for boxes $(x,y)$ with $9\le y\le13$. Thus above
  height 325 every remaining shape is covered by a box or Short.
  Up to height 325, E4a and E4b cover the parts of degrees 14 and
  15 outside the direct boxes through $16D$. E5 covers all remaining
  degrees through $18D$.
* At three and four use (4) of [higher variation](mca-higher-variation.md) directly.

For a signed row take $g=(h_{\max},\max(d_{\max},w+3),w)$.
Use $\lceil(k+2)^3J_5((x-1,y-1,z-2);g,u)\rceil$ for the linear
rows by [capped rank](mca-capped-rank.md) §3. Use the general price for Q1 and Q2.
The signed auxiliaries each cut a singleton properly. Their charges
are alternatives. The largest is E3 at
136041226810569922465568051666272520000.

The code also unions the intervals for every $3\le w\le7$,
$1\le a\le\lfloor w/3\rfloor$, $\lceil w/3\rceil\le d\le32$,
$d\le h\le560$ from $\max(4D+3,dD)$ through $P_{\rm BLS}$,
which exceeds the primary weighted cutoff. Any gap triggers a direct
estimate. The pair costs at most 126874437900016307300944448469058662912.
The two final comparisons are against
$\lfloor P_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$.

| Case | Exceptions and first three rounds | Largest final charge | Spare |
|---|---:|---:|---:|
| Ordinary | 11555399669161883467657777086504782771 | 142358951500302571496283918563950375318 | 180836452494201464880458876446366396 |
| Height 234 reservation | 9641523846475684309272223895968959411 | 142987138309268296484434792757907077414 | 1466525466214675635115137873025487660 |

The ordinary peak is the direct linear charge at $(233,10,6,1)$.
Both totals fit. The original projection and monotonicity now give the
stated safety result.

## 4. Reproduction and next obstruction

Run the [integer verifier](../../../scripts/probes/probe_mca_eighth_minor.py)
from the repository root.

```sh
python3 -B scripts/probes/probe_mca_eighth_minor.py
```

At $A=322264000$, the same E3 parameters give floor $-516$ at
$(h,d,w,a)=(225,11,6,1)$, $\delta=11D,g=5$. The direct linear
charge there is 156127949623824072476396764321609635667, already
above budget. This rules out simply lowering $A$ by 1,000 with
these tests. It proves neither realizability of that shape nor
optimality over other caps or slopes. No characteristic transfer,
list-to-MCA implication or small-field inference enters the argument.
The exact first failure and machine checking of the written inputs
remain open here.
