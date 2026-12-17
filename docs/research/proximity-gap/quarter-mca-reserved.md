# Reserving the final factor in the quarter-rate MCA calculation

**Written theorem with exact arithmetic certificates.** For every prime
$p\ge P_{\rm BLS}$, every injective evaluation domain of length $n=2^{30}$,
dimension $k=2^{28}$, and every positive interleaving width, MCA is safe
through **588,098,720 errors** at tolerance $2^{-128}$. Thus any first
failure is at least **588,098,721**. This improves the written lower bound
in [the mixed-jet calculation](mca-quarter-mixed.md) by **98 errors**.

More precisely, every received pair has at most
$$
 B_0=154095187621958656428822154526901524485
 =\lfloor P_{\rm BLS}/2^{128}\rfloor
$$
bad scalars with at least $A=485643104$ agreements, where
$$
 P_{\rm BLS}=
 52435875175126190479447740508185965837690552500527637822603658699938581184513.
$$
A bad scalar has a message of degree below $k$ agreeing on an original
support on which the received pair has no joint degree-below-$k$
explanation. The count retains these original supports. Only the contact
calculation marks $A$ sites. It implies probability at most $B_0/p\le2^{-128}$.
No subgroup hypothesis or upper bound on $p$ is needed for safety. For
arbitrarily large $p$, a first failure need not exist.

The construction applies at BLS and larger primes. The two smaller named
benchmark primes, list bounds and other rates are unchanged. Combining
this argument with [fourth-power elimination](quarter-fourth-reserved.md)
gives the stronger bound **588,103,062**.

## Reserving one survivor through three rounds

Use the strict assignment, individual chains, nonjoint-support persistence,
projection to one column, and uniform division argument of
[quarter intervals, sections 1–3](mca-quarter-intervals.md), with the exact
mixed Taylor ranks from [mixed jets, sections 1–3](mca-quarter-mixed.md).
Write $D=k-1$. The three product entry bounds and auxiliary upper bounds,
in total degree including the scalar, jet degree, and derivative index,
are unchanged:

| Round | Entry $E_j$ | Auxiliary $u_j$ |
|---|---|---|
| Bridge | $(2120,121,52)$ | $(2300,144,62)$ |
| Early | $(1450,80,23)$ | $(4000,271,117)$ |
| Middle | $(625,36,11)$ | $(180000,2713,1170)$ |

Fix the **actual** degree triple $s=(h,d,w)$ of a final regular factor.
Every removed factor is disjoint from this survivor. If $r_j$ is the sum
of the actual degree triples removed in round $j$, additivity of the
three maxima on nonzero products gives, coordinatewise,
$$
 s+\sum_{i\ge j}r_i\le E_j.                                      \tag{1}
$$
These are allowances for all later removals, not three independent
copies of the primary allowance. Keep the full primary exceptional bill
$E_{\rm exc}$ from quarter intervals. No survivor is subtracted from it.

For $g_j=E_j-s$, choose the padded unshifted embedding
$$
 b_j=\max((g_j)_d,(g_j)_w+3),\qquad
 a_j=\max((g_j)_h,b_j+1,8),\qquad
 L_j=(a_j,b_j,(g_j)_w+2).
$$
Thus $a_j>b_j>(L_j)_w\ge5$, the embedding contains every removed factor,
and $ka_j\ge n-A+1$. The latter pays for the nonjoint labels on persistent
curves. Padding is retained even when a remaining coordinate is zero.
Define
$$
 216P_5(a,b,c)=360(2ab-b^2)c^3-330ac^4+85c^5,
 \qquad J_5(L;v,u)=D_vD_uP_5(L)/20.
$$
The mixed degree proof bounds the cost of one removed degree vector $v$
by $4k^3J_5(L_j;v,u_j)$. The first proper sections also retain their two
individual derivative boundaries, so their coefficient is
$4k^3+2B_2$, with
$$
 \theta=kn/A,\qquad B_1=2\theta+1,\qquad B_2=3\theta^2+B_1.
$$
For coordinate unit vectors $e_i$ set
$$
 c_{ji}=\begin{cases}(4k^3+2B_2)J_5(L_0;e_i,u_0),&j=0,\\
                     4k^3J_5(L_j;e_i,u_j),&j>0.
       \end{cases}
$$
All used unit prices are positive. This is checked before enlarging any
actual degree. The two derivative-boundary charges belong to the removed
first-section factors, so (1) applies to them as well. The separate primary
exceptional charge stays unchanged.

Let $M_{ji}=\max_{0\le t\le j}c_{ti}$ and $M_{-1,i}=0$. The
[lower-rate partial-summation argument](pp26-eighth.md#1-a-partial-summation-inequality-for-additive-degrees)
now gives the complete prefix
$$
 F(s)=E_{\rm exc}+\left\lceil
      \sum_{i=0}^2\sum_{j=0}^2(M_{ji}-M_{j-1,i})(E_j-s)_i
                         \right\rceil.                    \tag{2}
$$
Round once after summing the removed factors. In particular,
$$
 F(0)=9241018344026434686288679761434744833,
$$
$$
 F(170,11,4)=6698379288691354358944359239428627944.
$$
The former unreserved prefix at this agreement count is
$11912322335038719019017516570781929701$.

The new [Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/McaThreeRoundOptimum.lean)
proves that the envelope is the **exact optimum of constraints (1)**,
coordinate by coordinate. If $c_0$ is largest, put all allowed mass in
round zero. If $c_1$ is largest, use $(E_0-E_1,E_1-s,0)$. When $c_2$ is
largest, use $(E_0-E_2,0,E_2-s)$ if $c_0\ge c_1$, and
$(E_0-E_1,E_1-E_2,E_2-s)$ otherwise. These allocations attain (2)'s
unrounded term. Thus a better price requires additional information
beyond these nested additive allowances or smaller unit prices.
Attainability in this relaxation does not assert realizability by
polynomial factors or MCA witnesses.

## Direct coverage and the auxiliary that remains

Use the existing index-four filtered terminal count, with $a=h-1,b=d-1$:
$$
 C(h,d)=\left\lceil
 P_4(a,b,2)(k+4)^4-
 \frac{((28b-23)a-14b^2+11)(k-1)^4}{6}\right\rceil,
$$
$$
 P_4(a,b,c)=3c^2(2ab-b^2-ac)+7c^4/8.
$$
Use it only at $d\ge8$, where the required padding and scalar segment
conditions hold. Elsewhere retain the previous ordinary direct price.
The verifier computes $F(s)$ with the **same actual survivor** as the
direct price, before comparing with $B_0$.

For the relevant index-four degrees the complete direct region is:

| Jet degree | Last directly affordable height |
|---:|---:|
| 8 | 251 |
| 9 | 216 |
| 10 | 190 |
| 11 | 170 |
| 12 | 154 |
| 13 | 141 |
| 14 | 130 |

The decisive adjacent bills at degree eleven are

| Height | Direct count plus all prior charges |
|---:|---:|
| 170 | 153695776357609322267056353155690761694 |
| 171 | 154592133864505455409827061792449433948 |

The second exceeds $B_0$ and is **not** claimed direct. Every direct
interval in the table is checked at every integer height, not inferred
from endpoint samples.

Retain the six uniform rows and all signed rows of the mixed-jet proof,
except for its duplicate critical rows 5 and 6. Replace their height
range by $171\le h\le214$ and use
$$
 (m,H,V,W,L,U,K,M,\iota)=
 (1000000,125000000000,1765040,853900,247000,492380,
  404900,831400,46241).                                      \tag{3}
$$
Here the seven bounded monomial quantities are
$(c_0+t,t,I,\ell,j+2\ell,j+\ell,2j+3\ell)$; their bounds are
$(H,V,W,L,U,K,M)$. This retains the **joint** second/third-jet maxima.
The critical factor has actual degree $d=11$, index four,
$\kappa=\max(j+\ell)=1$, and $\max(2j+3\ell)=3$.
The alternative $\kappa=2$ retains the old row 7.

Subtract $(h,11,4,1,2,1,3)$ for the multiples space. With populations
$N,N'$, jet-degree moments $J,J'$, and $b=N-N'$, the signed numerator is
$$
 b[(m+6\iota)A-\iota(\delta+A-D)]+N'\delta-D(J-J')
 -n[R(m+\iota(6-g))-R'(m+\iota(6-g)-g)].                    \tag{4}
$$
Use the exact mixed ranks with the jet-degree cap omitted in **both**
local images. Here $N'>\iota b>0$, so the worst weighted endpoint is
$\delta=11D$. Nevertheless the checker verifies both $11D,14D$, both
height endpoints, and every local order $0\le g\le28$, for **116**
strict comparisons. Later local ranks both vanish. Separate affinity
in $h,\delta$ applies because $H-214>\max(V,m+6\iota+W)$.

The least surplus per agreement is
$$
 \frac{4464348880828871781059900110407386}
 {24685071376257962055887505423656885}
$$
at $(h,g,\delta)=(214,6,11D)$. Its numerator in (4) is
$13393046642486615343179700331222158>0$. At $A-1$ the very same
comparison is negative. This is a boundary of this certificate, not
an unsafe received word or an optimality statement over all auxiliaries.

The cleared auxiliary price uses $l=(213,10,2)$ and
$u=(H+213L,V+10L,W+L)$ in the four-coordinate regular chart. Its price is
$$
 (k+4)^3\lceil D_uP_4(l)/4\rceil
 =130943805705549296582081858456201920000.                    \tag{5}
$$
This uses the existing proper-section argument after eliminating $U_3$.
No derivative of the large auxiliary is taken. The independent checker
recovers the degree coefficient $6769635785720$ from an exact shifted
lattice population and its third finite difference.

## Full exhaustion and scope of the checks

At the new $A$, the normalized uniform floors for Primary, Bridge,
Early, Middle, Short and Tall are respectively
$21088,19635,5438,99434,17813,9026$. All division strips are recomputed.
The eight unchanged signed rows pass all their local orders and both
height/weighted endpoints, including any interior excess breakpoint.
There are 521 local-order entries across these eight rows.

After Middle, the surviving product is empty or one regular factor of
index at most five, as in the prior proof. Enumerate every
$$
 3\le w\le5,\quad \lceil w/3\rceil\le d\le36,\quad d\le h\le625.
$$
There are **64,360** triples: **17,520** are paid directly and **46,840**
are paid by final sections. For both values of $\kappa$, the latter
intervals cover every integer weighted degree from $\max(4,d)D$ through
$67A-1$. Every used section includes $F(h,d,w)$ and is affordable.
The empty case is paid by $F(0)$.

The largest complete selected bill is
$$
 154089183120278680278262274912785406065,
$$
at $(h,d,w)=(241,7,4)$, leaving
$6004501679976150559879614116118420$ below $B_0$.
Scalar projection preserves all original nonjoint supports for a
hypothetical $B_0+1<p$ witnesses by avoiding their proper linear
subspaces. The count therefore holds at every positive width, and
monotonicity covers smaller error radii.

The independent checker uses different lattice coordinates and Brion
specialization 103 instead of 101 for the changed production ranks and
moments. It also checks 7,650 finite compression bands, 1,020 direct
substitution ranks and 24 monomial boxes. These test the rank arithmetic.
they are not small-field evidence for a production threshold. A symbolic
identity checks every mixed-price coefficient. A different suffix-sum
calculation replays all 64,360 prefix profiles, and exact vertex
enumeration checks the three-coordinate linear-program optimum on six
representative profiles, including both direct boundary heights and
padded endpoints.

The sparse-separant improvement at eighth rate does not itself strengthen
the unfiltered index-four terminal body here. With $c=w-2=2$, the old
constraint $i+2j\le2r$ already implies $j\le r$ at every scale $r$.
Thus the sparse chart's second-jet cap is redundant, and its normalized
volume is exactly $24ab-12b^2-24a+14=P_4(a,b,2)$. This only limits that
particular extra cap. It does not exclude a stronger argument using
relations among the sparse derivatives, or another interpolation body.
The present gain comes from (2) and the exact auxiliary choices (3).

**Proof status.** Lean proves the exact three-round allocation optimum
and its counterallocation below the optimum. It does not prove the MCA
assembly. The MCA theorem uses the existing written Taylor-rank,
proper-section, strict-assignment and full-support persistence proofs,
with the new accounting argument and exact arithmetic here. No conjecture,
admission or untrusted computation is introduced into Lean. The exact
quarter-rate MCA cutoff and its end-to-end Lean proof remain open.

Run the checks from the repository root with assertions enabled.

```sh
python3 -B scripts/probes/probe_quarter_mca_reserved.py
python3 -B scripts/probes/probe_quarter_mca_reserved_checks.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaThreeRoundOptimum.lean
```

Both programs cap address space at 8 GiB. They reconstruct their
certificates from source parameters and read no saved optimization output.
