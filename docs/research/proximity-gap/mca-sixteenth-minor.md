# Splitting weighted degree on a quadratic at rate 1/16

Let $n=2^{30}$, $k=2^{26}$ and $p\ge P_{\rm BLS}$ be prime.
On every injective grid over $\mathbb F_p$ and at every positive
width, **214,209,000 agreements suffice** for Grand MCA at tolerance
$2^{-128}$. This proves safety through **859,532,824 errors**.
Any first failure is at least **859,532,825**. Existence in the
sponsor field range follows from the [support argument](mca-eighth-minor.md).
This gains **122,200** over the sixteenth-rate bound 859,410,625 in
[signed minor](mca-signed-minor.md). The proof uses that note's ordinary evaluation
determinant throughout. It also uses the individual-factor degree
accounting of [quarter minor](mca-quarter-minor.md) §3. The geometric inputs are written
arguments. No Lean verification or matching failure example is claimed.

## 1. The change at index seven

Put $D=k-1=67108863$ and $\gamma=A-D$. Use the projection, one witness per
bad label, original nonjoint support and $A$ chosen hits of
[third quotient](mca-third-quotient.md) §§1–2. For the remaining primitive squarefree
product $f$ of regular assigned factors, let $c=(h,d,w,a)$ record the
maxima of scalar-plus-jet degree, jet degree $t$, jet index and exponent
of the third jet. Put $\delta=\max(\deg_X+Dt)$ on terms of $f$.
All five maxima add on multiplication. In particular
$h\ge d\ge\lceil w/3\rceil$, $w\ge3a$ and $\delta\ge dD$.
A regular assigned factor costs at least $4D+3$ in weighted degree.

The earlier S5 row starts at $19D$ and the earlier direct bill peaks
at $(494,18,7,2)$. Our short-height tests cover the latter case from
$18D$ onwards up to the split, then the tall test takes over. The case
$d=20$ can be handled this way from height 453. The new direct
bottleneck is $(452,20,7,2)$.

Write $C=(H,V,W,L)$ for the auxiliary caps in the same order as $c$.
Let $N,J$ be the population and sum of jet degrees of allowed monomials
over $K=\mathbb F_p(X)$, with primes for $C-c$, $B=N-N'$, and use
$R$ of [capped rank](mca-capped-rank.md) (1). Hats drop only the cap $V$.
For $q_g=(m+i(b-g))_+$ set
$$
 \Lambda=\max_{g\ge0}\{R(q_g;\widehat C)-R(q_g-g;\widehat C-c)\}.
$$
Here $R=0$ at nonpositive order. By [signed minor](mca-signed-minor.md) (1) at
$\mu=1$, it suffices to have
$$
 F(\delta)=B[mA+i((b-1)A+D-\delta)]+N'\delta-D(J-J')-n\Lambda>0.
$$
This uses $\sigma\le\delta+\gamma$ for the contact sum of each chosen
hit set. The resulting auxiliary vanishes at all pending witnesses
and misses at least one factor. Delete one such factor and recompute.

At $(453,20,7,2)$ take $b=7$ and
$Q=\lfloor1027D/50\rfloor=1378416046$. Here are the exact slopes and
values at the split from the verifier.

| Row | $H/m$ | $N'-iB$ | $F(Q)$ |
|---|---:|---:|---:|
| L1 | 3.203 | −28522295071241616968190871444883 | 30619816791493794120133715335698406731 |
| T | 26000 | 13046593187665329843206842024733 | 5368415899281474622346821716486018161 |

L1 has $F(24D)<0$ and T has $F(20D)<0$. These are failures of those
fixed comparisons. Since $\delta$ belongs to the factor, we may choose
L1 when $\delta\le Q$ and T when $\delta\ge Q$. The two positive
margins and opposite signs prove coverage between $20D$ and $24D$.
This use of two ratios also covers $d<20$ in the ranges below. For
$d=21,22,23$ a lower jet cap in row U suffices.

## 2. Signed comparison data

All rows use $a=2$. Bounds are inclusive. In the degree columns a
plain number means that multiple of $D$, while $Q$ is as above and
$R_*=\lfloor71D/5\rfloor=952945854$. Replace each lower limit by its
maximum with $dD$. In the first nine rows $3\le h\le1350$.

| Row | $w$ | $h$ | $d$ | Degree | $m$ | $W$ | $L$ | $V$ | $H$ | $i$ | $b$ |
|---|---:|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| N | 9 | all | 3–11 | 8–12 | 40000 | 38800 | 9120 | 130800 | 160000000 | 1400 | 4 |
| I | 8 | all | 3–9 | 4–11 | 50000 | 50000 | 11250 | 175000 | 300000000 | 1975 | 5 |
| II | 8 | all | 10 | 10–11 | 50000 | 50000 | 11250 | 165000 | 300000000 | 1925 | 5 |
| III | 8 | all | 3–12 | 11–13 | 50000 | 49500 | 10750 | 158500 | 290000000 | 1840 | 4 |
| IV | 8 | all | 3–13 | 13–$R_*$ | 50000 | 52300 | 10950 | 161500 | 300000000 | 1885 | 5 |
| IVb | 8 | all | 14 | 14–$R_*$ | 50000 | 52300 | 10950 | 159000 | 300000000 | 1810 | 5 |
| V | 8 | all | 3–15 | $R_*$–16 | 50000 | 52300 | 10950 | 159000 | 300000000 | 1810 | 5 |
| VI | 8 | all | 3–16 | 16–17 | 50000 | 55300 | 11350 | 161500 | 300000000 | 1840 | 6 |
| VII | 8 | all | 3–18 | 17–19 | 50000 | 55300 | 11350 | 159500 | 300000000 | 1760 | 6 |
| L1 | 7 | 453–470 | 3–20 | 4–$Q$ | 3000000 | 3848100 | 878400 | 9576000 | 9609000 | 13440 | 7 |
| L2 | 7 | 470–500 | 3–20 | 4–$Q$ | 1000000 | 1282700 | 292800 | 3192000 | 3193000 | 4250 | 7 |
| L3 | 7 | 500–620 | 3–20 | 4–$Q$ | 1000000 | 1282700 | 292800 | 3192000 | 3193000 | 3900 | 7 |
| T | 7 | 453–620 | 3–20 | $Q$–24 | 550000 | 671000 | 122650 | 1765500 | 14300000000 | 20356 | 7 |
| U | 7 | 360–620 | 21–23 | 21–24 | 400000 | 488000 | 89200 | 1264000 | 9600000000 | 15000 | 7 |

For every integer $d$ and every $g$ from zero through
$b+\lceil m/i\rceil$, before taking the maximum the comparison is
separately affine in $h$ and $\delta$. Indeed $H-h_{\max}\ge
\max(V,m+ib+W)$, so summing scalar powers gives an affine count on
every contributing jet layer, including in the reduced local space.
Thus both height and both weighted-degree endpoints suffice. At
larger $g$ both ranks vanish. The certificate checks all 1,115 order
indices summed over the rows, each at both height endpoints. IVb is
needed because IV stops at jet degree 13 while V starts above $14D$.

## 3. Earlier removals and uniform tests

Use [signed minor](mca-signed-minor.md) §4 for the uniform comparison, with
$V=\lfloor(mA-1)/D\rfloor$. The source surplus
$mAN-DJ-nR(m;C)$ must be positive and exceed each strip debit
$$
 \eta\sum_{j\ge1}N\left(H-jx,\min\left(V-jy,
 \left\lfloor\frac{mA-1-jtD-(j-1)\eta}{D}\right\rfloor\right),
 W-jz,L-ja_0\right).
$$
A corner $(x,y,z,t,a_0)$ requires $(h,d,w,\delta,a)\ge(x,y,z,tD,a_0)$,
with omitted $a_0=1$. Use $\eta=\gamma$ except as indicated.

| Role | $m$ | $W$ | $H$ | $L$ |
|---|---:|---:|---:|---:|
| Primary | 76 | 88 | 5580 | 20 |
| Early | 141 | 164 | 9400 | 38 |
| Middle height | 5000 | 5750 | 410000 | 1330 |
| Middle degree and index | 5000 | 5750 | 640000 | 1330 |
| Peel | 12000 | 13750 | 50000000 | 3200 |
| Short | 6000 | 7300 | 190000 | 1670 |

Charge pure scalar, lower-order and singular assignments at the outset
by (1) of [higher variation](mca-higher-variation.md) on $(5580,242,90)$. The regular
product starts inside $g_0=(5580,242,88)$.
Early uses $(2201,1,3,4),(86,86,3,86),(8,8,23,8)$, reaching
$g_1=(2200,85,22)$. Middle uses $(1351,1,3,4)$ with the smaller
height, then $(43,43,3,43),(4,4,11,4)$ with the larger. The exit
bound is $g_2=(1350,42,10)$. Recompute after each deletion.

Peel once for $w=10$ or for $w\in\{8,9\}$ with $a\ge2$.
Use the following corners and the signed rows where indicated.

* At ten use $(3,3,10,4)$.
* At nine below $8D$, use $(3,3,9,4,2)$ with
  $\eta=\lfloor4D/3\rfloor$. There can be only one factor by the
  $4D+3$ lower bound, so the reduced excess of
  [adaptive contact](mca-adaptive-contact.md) §3 applies. From $8D$ use $(3,3,9,8,3)$
  for $a=3$. For $a=2$ use N below $12D$, then $(3,3,9,12,2)$.
* At eight necessarily $a=2$. Use I–VII including IVb below $19D$,
  then $(3,3,8,19,2)$. The ordinary determinant works on a product.

One removal leaves $w\le7$ as each factor uses at least three units.
If Peel was skipped and $w>7$, then $a=1$ forces a singleton.
A remaining pair has indices $(3,3)$ or $(3,4)$ and is covered by
twice the maximum direct cost at three or four.

For a singleton allow the Peel row with additional corners
$(3,3,7,24,2),(3,3,9,13),(3,3,8,20),(3,3,7,26),(2,2,6,28,2)$,
and Short at $(585,3,8,4),(620,3,7,4),(650,2,6,4),(550,2,6,20,2)$.
Use L1–L3, T and U as in §2. Any remaining gap costs the full
direct charge of [capped rank](mca-capped-rank.md) §3. The following boxes suffice.

| $(w,a)$ | $d$ | Maximum height charged directly |
|---|---|---:|
| $(3,1),(4,1),(5,1)$ | through 42 | 1350 |
| $(6,1)$ | through 42 | 649 |
| $(6,2)$ | through 19, then 20–27 | 649, 549 |
| $(7,1)$ | through 25 | 619 |
| $(7,2)$ | through 19, then 20, then 21–23 | 452, 452, 359 |
| $(8,1)$ | through 19 | 584 |
| $(9,1)$ | through 12 | 584 |

## 4. The last direct quadratic and the label budget

For an upper bound $g=(x,y,z)$ on the sum of the actual triples
removed, and a common auxiliary triple $u$, use the ordinary price
from [signed minor](mca-signed-minor.md) §3,
$$
 C(g,u)=\left\lceil\frac{4k^3}{20}\,
 D_gD_uP_5(x,y,z+2)\right\rceil,\qquad
 P_5(X,Y,Z)=\frac{360(2XY-Y^2)Z^3-330XZ^4+85Z^5}{216}.
$$
Here $u=(H,V,W)$ and $D_g,D_u$ denote directional derivatives.
The positive unit-direction checks in the probe justify enlarging
the summed first direction. For a signed row use
$g=(h_{\max},\max(d_{\max},w+3),w)$ from its range. For uniform
singleton cuts use $g_2$.

Usually the prefix consists of the original exceptional cost, Early
on $g_0$, Middle on $g_1$ using the larger auxiliary caps, and the
maximum of uniform Peel on $g_2$ and the nine signed choices N and
I–VII including IVb. Include this maximum even if Peel was skipped.

There is one special case. If the direct alternative has
$400\le h\le452,d=20,w=7,a=2$, reserve $s=(400,20,7)$.
That factor was present in every earlier round. By additivity the
triples of the factors removed in Early, Middle and Peel sum within
$g_0-s,g_1-s,g_2-s$ respectively. Use these three triples **also for
the corresponding base embeddings** before adding the two index
units. Indeed for a section on a removed factor, the auxiliary may
have been constructed using a larger product but the chain starts
on that individual factor. Its derivatives and separant fit the
individual embedding, and the auxiliary enters only as the second
direction in the Hilbert difference. This is the regular case of
[quarter minor](mca-quarter-minor.md) §3. The primary exceptional bill is unchanged.
Furthermore, if Peel occurred, its entering index was at least
$7+3=10$, so only the uniform row can have been used. No signed
index-eight or index-nine bill is needed there.

The largest final signed charge is
114646070595369019777629523783188480000 for T. The pair allowance is
51715370170548534261545843042447524864. Both final maxima below are
direct, at $(452,19,7,2)$ and $(452,20,7,2)$ respectively.

| Reservation | Prefix | Largest final charge | Spare labels |
|---|---:|---:|---:|
| None | 14151538614880800775741661630970937363 | 137287625971697974553508102478810095096 | 2656023035379881099572390417120492026 |
| $(400,20,7)$ | 8083435855840060254463635899493470986 | 145825844843432689985272877088768199263 | 185906922685906189085641538639854236 |

Thus the larger total is 153909280699272750239736512988261670249,
below $\lfloor P_{\rm BLS}/2^{128}\rfloor=
154095187621958656428822154526901524485$. The special direct cost
would exceed the budget with the ordinary prefix. The reservation
does not affect the choice of any preceding cut. The bound follows
by the scalar projection and monotonicity of the MCA error profile.

## 5. Verification and scope

Run the [integer verifier](../../../scripts/probes/probe_mca_sixteenth_minor.py)
from the checkout root.

```sh
python3 -B scripts/probes/probe_mca_sixteenth_minor.py
```

It checks the signed comparisons, the uniform strip inequalities
and all 645,775 remaining integer shapes. It also checks that L1 and
T fail at opposite ends. The proof gives a sufficient agreement count.
The exact first failure and the formalization of the geometric argument
remain open.
