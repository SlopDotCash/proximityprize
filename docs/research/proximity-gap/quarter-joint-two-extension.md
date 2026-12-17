# Enlarging the joint-degree-two comparison at quarter rate

**588,148,622 errors are MCA safe** at length $n=2^{30}$, dimension
$k=2^{28}$, and tolerance $2^{-128}$, on every injective grid over every
prime field $p\ge P_{\rm BLS}$, at every positive width. The first failure,
if it exists, is at least **588,148,623**. This adds **11,800** safe errors
to the [order-eight contact bound](quarter-eighth-contact.md).

This is an unconditional **written** MCA argument with exact arithmetic
certificates. The existing geometric assignment,
projection, persistence, and degree arguments remain inputs. The new finite
source handles joint degree two directly. This avoids an invalid local
transfer of order to $[v^2B_2]f$ in that case.

## 1. A separate source for joint degree two

Keep the regular-factor selection and original nonjoint supports of
[quarter-mca-reserved.md](quarter-mca-reserved.md). Put
$$
D=k-1,\quad A_0=485643202,\quad G=50000,\quad A=A_0-G=485593202.
$$
The remaining critical factor has height $171\le h\le214$, jet degree
11, index four, and weighted degree $\delta=11D+E$, $0\le E\le3D$.
For joint second/third jet degree two use
$$
(m,H,V,W,L,U,K,M,\iota)=
(1000000,125000000000,1765000,855000,251000,485000,355000,855000,45660).
$$
Here $K$ caps the sum of the second/third jet exponents, and $M$ caps
$i+2j+2\ell$ in the notation of
[mca-quarter-mixed.md](mca-quarter-mixed.md). Although $M=W$ makes this
last cap redundant in the source, its subtraction must still be four.
Subtract $(h,11,4,1,2,2,4)$ from $(H,V,W,L,U,K,M)$ on multiplication by
this factor. Both subtraction by joint degree **two** and subtraction by
mixed index **four** are essential.

Write $N,J$ for the population and total jet degree, $P,Q$ for their
subtracted counterparts, and $B=N-P$. Set
$$
T_g=\frac{B[mA_0+\iota(5A_0-10D)]+11DP-D(J-Q)
       -n(R_g-S_g)}{(m+5\iota)B},\qquad
\beta=\frac{P-\iota B}{(m+5\iota)B}.
$$
The two local ranks use orders $m+(6-g)\iota$ and
$m+(6-g)\iota-g$, omitting the value-degree cap in both images.
The existing signed comparison gives a proper section if
$T_g+\beta E>G$ for every $g$. Exact checks give:

| Height | Minimum $T_g$, rounded down | $n\beta$, rounded down | Orders checked |
|---:|---:|---:|---:|
| 171 | 52126 | 2139244 | 29 |
| 214 | 52065 | 2138548 | 29 |

Every numerator remains strictly positive after subtracting $G$ times
its denominator, and $\beta>0$. After clearing that denominator these
inequalities are affine in $h$: $H-214>\max(V,m+6\iota+W)$. Thus they
cover every height and every $E\ge0$. The last order has both ranks zero,
and all subsequent orders also do. No additional coefficient theorem is
needed in this branch.

Regularity matters for the price: the selected factor has **actual**
third-jet degree at least one. Index four therefore makes that degree
exactly one, even when its second-jet degree is two. Write it as
$S U_3+F$, with $S\ne0$ and $S$ independent of $U_2$. The eliminated-chart
proof in [mca-quarter-cleared.md](mca-quarter-cleared.md) applies unchanged.
An arbitrary index-four polynomial independent of $U_3$ is not being
silently treated as such a regular factor.

## 2. Joint degree one still uses the contact proof

Keep the Base profile and both shifted profiles, with slopes 46230,
42100 and 39000, from the order-eight proof. If all fail, Base gives
$$
E\le25000000,\qquad o<32000000,
$$
where $o$ counts the sites outside contact orders six and seven. Let
$a,b,c$ count orders at most three, at least seven, and at least eight.
The unchanged conservative coefficient table now implies
$$
b>\frac{49}{25}D+3E+2a.                                    \tag{1}
$$
Indeed $n(873000-50000)>(49/25)D\cdot1676500$; the other coefficients
still exceed $3\cdot1676500$ and $2\cdot1676500$.

If $Q_4=[v^4]f\ne0$, the previous coefficient-selection proof gives a
nonzero leading coefficient of horizontal degree at most $E+a$.
The order-eight identities force it to vanish at all $c$ high sites,
so $c\le E+a$. The distinct 39000 profile then yields
$b>2(D+E+a)$. Its use is confined to this nonzero branch. All degree,
root-count, and witness-hit inequalities remain strict at the new upper
bounds on $E,o$.

If $Q_4=0$, the two remaining branches use (1) alone. At the worst
allowed $E,o$, the verifier and supporting Lean lemmas check
$$
3n(8D+E)<4D\{6(n-o)+b-o\},
$$
$$
15n(9D+E)<8D\{16(n-o)+3(b-o)\}.
$$
For the second inequality retain $3E$ in (1); its contribution has
coefficient $72D>15n$. The inherited discriminant estimates therefore
force the required rational factor. The unchanged 10000-order reduction
saves more than 3800000 per graph site, and
$$
\frac58\,3800000-\frac{10000D}{1000000+5\cdot46230}>50000.
$$
This completes the same alternative between a proper section and the
bounded identity labels. The order-eight proof was rechecked for signs
and nonvanishing: the leading coefficient is selected at the actual
degree, and $W_0'(x)\ne0$ uses injectivity of the grid. No defect was found.

## 3. Other intervals and the complete bill

Relative to the order-eight result, use primary/first-entry height 2164,
and extend the Tall threshold and the degree-eight/nine bands to
$9D+40000000$. In Short replace $(216,9,4,9)$ by $(217,9,4,9)$;
the direct count independently covers degree nine through height 216.
Keep all other uniform parameters and corners.

One profile cannot cover all the index-five degree-two-through-seven
interval efficiently at this agreement count. Split it at $8D$:

| Row | Weighted interval | $(W,L,H,U,V,\iota)$ | Worst floor |
|---|---|---|---:|
| 0 | $[\max(d,4)D,8D]$ | $(70000,21000,100000000,70000,181100,4020)$ | 15992 |
| 11 | $[8D,9D+40000000]$ | $(70000,20500,100000000,70000,180500,3990)$ | 214767 |

Both have $m=100000,b=4$, $2\le d\le7$, and $d\le h\le625$.
For row 1 (index five, degree eight) change the slope to 3928; its
worst floor is 1999. Keep the remaining signed rows, except row 7 as
specified in §1. Drop duplicate row 2 from testing as before. All 391
noncritical signed orders pass, including the interior bend $D+3A$.
The six uniform minimum floors are 467, 13029, 12559, 51957, 5093, 6192.

Take the maximum clearing caps across both joint degrees and all
successful alternatives:
$$
(H,V,W,L)=(125000000000,1769000,855000,251000).
$$
With $l=(213,10,2)$, the cleared auxiliary has caps
$(125053463000,4279000,1106000)$ and price
$$
130946774020512801017458949125984000000.
$$
Only one successful final section is charged. The same survivor remains
reserved throughout the prefix calculation. All **64,360** terminal
triples, both joint degrees and all weighted intervals are covered:
17,754 directly and 46,606 by sections. The maximum preidentity bill is
154089605680249469409670444379365597883, at $(h,d,w)=(233,23,3)$.
Adding the conservative identity-label allowance $214k+n=58518929408$
gives
$$
154089605680249469409670444437884527291
<154095187621958656428822154526901524485
=\lfloor P_{\rm BLS}/2^{128}\rfloor.
$$
The spare budget is 5581941709187019151710089016997194. Monotonicity in
$p$ gives the stated range of primes. The smaller named-prime benchmarks
have different budgets.

## 4. Exact checks and scope

```sh
python3 -B scripts/probes/probe_quarter_joint_two_extension.py
python3 -B scripts/probes/probe_quarter_joint_two_extension.py --only audit
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuarterJointTwoExtension.lean
```

The independent run recomputes the enlarged joint-two source and every
local rank in different lattice coordinates, replays all noncritical
signed ranks and populations, checks the uniform counts, all 64,360
prefix allocations, and the cleared degree by finite differences. The
verifier uses exact integers/rationals and enforces the inherited 8 GiB
address-space limit. Five Lean lemmas check the two forcing implications,
two discriminant comparisons, and final bill with only the permitted
axioms. They do not formalize the complete geometric argument.
