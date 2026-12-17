# Exact local rank inputs for the four list bounds

For length $n=2^{30}$ and dimension $k=n/r$, fix any injective grid
over a prime field with
$$
 p\ge P_{\rm BLS}=
52435875175126190479447740508185965837690552500527637822603658699938581184513.
$$
At every positive interleaving width, at most $\lfloor p/2^{128}\rfloor$
messages agree with one received word in at least $A$ positions for
the following inputs.

| Rate | Agreements $A$ | Safe errors | First failure at least | Gain over [shared contact](shared-contact.md) |
|---|---:|---:|---:|---:|
| $1/2$ | 724,180,944 | 349,560,880 | **349,560,881** | 124,647 |
| $1/4$ | 475,751,974 | 597,989,850 | **597,989,851** | 147,943 |
| $1/8$ | 312,993,089 | 760,748,735 | **760,748,736** | 161,543 |
| $1/16$ | 206,922,169 | 866,819,655 | **866,819,656** | 213,647 |

This is a computer-assisted written proof using [coupled incidence](coupled-incidence.md)
and [the two derivative estimates](shared-contact.md). The exact
first failures remain open. The new equality concerns the rank of a
local linear map.

## Why the earlier local bounds left room

Consider $t=4,W=8,M=6,c=2,y=8$. The three populated planes have
sizes $4,9,9$. The two estimates in [the plane calculation](monge-planes.md)
both give 22. But for points $(x,b,h,k')$ in this band,
$$
                     (b-2)(b-3)(b+3h-4)=0.
$$
Indeed $1\le b\le4$, with $h=1$ forced at $b=1$ and $h=0$ at $b=4$.
Even the count which assigned a separate interval to each triple
missed this dependence. The exact answer is 21.

The useful change is to keep track of how many successive coordinates
can vary **in the same fiber**. Compressing each fiber to an interval
starting at zero gives a candidate set of independent columns. Its
cardinality alone says nothing about which columns of small weight are
independent. The [compression proof](taylor-compression.md) supplies a
triangular basis over the integers, built from nineteen small polynomials.
It proves the exact weighted count by controlling the first term of
every row. In particular we cannot improve this local estimate by
finding another relation inside that weighted basis.

There are too many blocks to build those matrices directly. Given the
endpoints of the compressed fibers, the whole evaluation sum is the
difference of two lattice counts in six variables. The weight cutoff
is a union of conditions, but its **complement** needs just three
additional inequalities. The [cone calculation](brion-bands.md)
evaluates both counts by exact rational arithmetic using
[Brion's formula](https://arxiv.org/abs/math/0506466).

## Which rank is exact?

For each support $(m,W,v,c)$, allow arbitrary powers of the local
variable $X-a$. In total jet degree $t$ and at index $y$ the output
monomials $T^s U^\alpha$ satisfy
$|\alpha|=t$ and $s=t+\mathrm{wt}(\alpha)-y$, so distinct $(t,y)$
have disjoint output supports. Use the two projections of the
[Taylor-band calculation](telescoping-quotient.md#initial-rank-in-the-auxiliary-space)
with $M=m+y-t$. On $t-m<y\le W$ the block rank is
$$
 C_c(t,\min(W+1,M))-C_c(t,y)+
 \mathbf 1_{1\le M,y\le W}H(t,W,M,c,y).
$$
Here $H$ is the compression formula. For $y\le0$ there is no
low-weight restriction on the source before the second projection.
For $M>W$ the second projection keeps the whole space. These two
facts also give equality in the boundary cases. Outside the indicated
range the block vanishes. Summing the first two terms uses
[the signed base sum](monge-planes.md#1-a-single-formula-for-the-entire-board).
Some base sums are negative. Only the final sum is a rank.

The actual global sources impose additional restrictions on $X$.
Restriction cannot increase the rank, so this equality supplies an
upper bound where the previous argument needs one. It would not
justify subtracting the computed number for such a restricted source.
The cancellation of intermediate local image dimensions in the
quotient chain is unchanged.

## Numerical certificate

Write $D=k-1$. For primary support degree $v_4$ recompute
$L_4=1+\lfloor(DP_4+nR_4)/(Z_4-1)\rfloor$, using the moment,
rank and count at that support degree. If $Dv_4\ge L_4$, set
$v_4=\lfloor(L_4-1)/D\rfloor$ and repeat. The degree decreases at
each retry. On the auxiliary support take
$\min(v,\lfloor mA/D\rfloor)$ before computing the rank. This
last change saves 36 additional errors at quarter rate. The resulting
rank inputs are as follows.

| $r$ | Primary $(m_4,W_4,v_4,c_4)$ | $R_4$ | Auxiliary $(m,W,v,c)$ | $R$ |
|---:|---|---:|---|---:|
| 2 | (2330,1601,3110,400) | 17670384711911718 | (7600,5320,10187,855) | 22045428759275063083 |
| 4 | (2330,2202,4095,550) | 52523700348417057 | (8000,7520,14178,1128) | 81373380575186469718 |
| 8 | (2850,3249,6565,812) | 333073122696027782 | (8000,9040,18655,1020) | 141972876565131212583 |
| 16 | (2850,3734,8642,933) | 538282750482586720 | (8000,10600,24667,1248) | 249361325035548543026 |

Use the same $l$, power-map parameters, residual degree limits and
thresholds as in [the shared-contact proof](shared-contact.md#4-combined-rank-certificates).
The verifier checks all 54 cases on the new data. The contact column
is $m_4A-L_4-(l-1)(A-D)$, and the next column is the minimum of the
source surplus minus the certified width loss over all cases.

| $r$ | $L_4$ | Contact | Minimum margin | Total charge ceiling |
|---:|---:|---:|---:|---:|
| 2 | 1680180648886 | 43169380 | 24212460522464716260 | 141858727743307033174698075388297157191 |
| 4 | 1099415825292 | 171663811 | 167951243187536995689 | 148190966696561646622370212490917089877 |
| 8 | 881221965940 | 260591352 | 1141322199972228482823 | 119433654493055520621575981926932805281 |
| 16 | 581194578864 | 4991120 | 2823811710686920114066 | 147938460087195187534667667905524752331 |

The margins are positive and the ceilings including exceptions are
below $\lfloor P_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$.
The shared-contact argument now gives the claimed estimates. Packing
the coordinates in the rational function field preserves joint hits
and distinctness at each positive interleaving width.

## Checks

Run the [production verifier](../../../scripts/probes/fourth_order_lists/compressed_contact.py)
from the repository root with assertions enabled.

```sh
python3 -B scripts/probes/fourth_order_lists/test_taylor_compression.py
python3 -B scripts/probes/fourth_order_lists/brion_bands.py
python3 -B scripts/probes/fourth_order_lists/compressed_contact.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/CompressedContact.lean
```

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/CompressedContact.lean)
proves the two fiber endpoint equivalences and the complement test
for the strict weight cutoff. It checks all four terminal inequalities
on the supplied rank, moment, loss and charge inputs. The integer
pivot construction, lattice counts, maxima and global geometry remain
outside Lean.
