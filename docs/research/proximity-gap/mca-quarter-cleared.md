# A larger final equation at quarter rate

At length $n=2^{30}$ and dimension $k=2^{28}$ on any injective grid over a prime field $p\ge P_{\rm BLS}$, the first MCA failure at tolerance $2^{-128}$ is at least **588,088,325** at every positive width. This improves [the two interval calculation](mca-quarter-intervals.md) by 3,500. This is a written proof with arithmetic certificates. It leaves a gap to the failure constructions.

## Why the last degree calculation matters

The limiting degree-eleven factor is linear in the third derivative. Keeping the third derivative as a coordinate makes a high scalar degree expensive at the last cut. Instead, eliminate it while the equation is still regular, then measure the one resulting hypersurface. The increase in each of its three degree bounds depends on the largest *third derivative exponent* in the auxiliary. It is independent of the auxiliary's scalar degree. This allows a 25-fold increase in the local order and enough scalar powers to spread the cost of subtracting a factor of uncertain height.

Use the assignment, strictness, singular removals and width reduction of [the previous proof](mca-quarter-intervals.md) §§1–3 throughout. We keep the original nonjoint supports for persistence and use only $A=485653500$ marked hits per witness for the contact calculation. Put $D=k-1$, $\gamma=A-D$.

## Changes to the interpolation tests

In the uniform comparisons replace the Short corner $(217,8,4,8)$ by $(218,8,4,8)$. Recompute the strip sums and $V=\lfloor(mA-1)/D\rfloor$ at the new $A$. For Primary, Bridge, Early, Middle, Short and Tall the minimum normalized floors are respectively
$$
 7981,\quad 29993,\quad 7119,\quad 109395,\quad 324,\quad 18863.
$$
The Primary surplus is $495471444503356$. The bounds on the products entering each stage remain unchanged. In the direct count for degree eight use $(216,7,2)$ instead of $(215,7,2)$ to cover the extra height.

For the signed comparisons replace slope 646 by 645 in ID 2. Keeping 646 gives a negative floor of $-744$. For IDs 5 and 6 take the common parameters
$$
 (m,H,V,W,L,U,K,b)=(2500000,125000000000,4413250,2136000,615000,1226250,1005250,6).
$$
The factor has index four, jet degree eleven and $\kappa=1$, with $11D\le\delta\le14D$. The interval caps are the same two linear forms as before. Only their sizes change.

| ID | Factor height $h$ | Slope $\iota$ | Minimum floor |
|---|---:|---:|---:|
| 5 | 165–177 | 115392 | 21 |
| 6 | 178–212 | 115390 | 44 |

In detail let $N,J$ denote population and total jet degree and use primes after subtracting $(h,11,4,1,2,1)$ from $(H,V,W,L,U,K)$. With $q_g=(m+\iota(6-g))_+$ and $B_0=N-N'$, the [signed determinant](mca-signed-minor.md) requires
$$
 B_0[mA+\iota(5A+D-\delta)]+N'\delta-D(J-J')
 -n[R(q_g;\widehat C)-R(q_g-g;\widehat{C'})]>0.
$$
Here the excess bound is $\gamma$. Both local ranks omit the jet degree cap, including in the subtracted image. This is legitimate because enlarged multiplication embeds the smaller local image in the larger before restricting the source. Divide by $mB_0$ for the table. Orders $0$ through $28$ include the first pair of zero ranks. All later pairs vanish. Since $H-h_{\max}\ge\max(V,m+6\iota+W)$, the scalar multiplicities at every contributing monomial are affine in $h$. Checking both ends of the height and weighted intervals therefore suffices by separate affinity after clearing the denominator. The other signed floors for IDs $0,1,2,3,4,7,8,9$ are
$$
 38985,\ 45619,\ 17768,\ 90404,\ 190578,\ 49764,\ 322171,\ 1071156 .
$$
These include the bend at $D+3A$ when interior. The ten tests cover 579 orders.

## Degree of the cleared equation

For IDs 5 and 6 write the factor in ordinary jets as $S U_3+F$. Its index bound implies $S$ is independent of $U_2$. In the free coordinates $(Z,U_0,U_1,U_2)$, the total degree, jet degree and index are bounded by $(211,10,1)$ for $S$ and $(212,11,4)$ for $F$. For a proper auxiliary $Q$ the polynomial
$$
 Q_*=S^L Q(Z,U_0,U_1,U_2,-F/S)
$$
is nonzero by irreducibility and nondivisibility. Each replacement of $U_3$ by $F$ adds at most $(211,10,1)$, as does each spare $S$. The resulting degree bounds are
$$
 u=(H+211L,V+10L,W+L)=(125129765000,10563250,2751000).
$$

Use [the eliminated chart](mca-capped-rank.md) §4 with $l=(211,10,2)$. Put $D_0=\partial_X+U_1\partial_0+U_2\partial_1$. On the regular locus $U_{3+j}=N_j/S^{j+1}$ where $N_0=-F$ and
$$
 N_{j+1}=S D_0N_j-F\partial_2N_j-(j+1)(D_0S)N_j.
$$
This follows by differentiation since $\partial_2S=0$. Each step adds at most $l$ as $D_0$ raises index by at most one and $\partial_2$ saves $(1,1,2)$. Hence orders $k$ through $k+3$ fit the embedding under $(k+4)l$. This embedding contains the constant and all four coordinates.

Use [the first Hilbert difference](mca-hilbert-cuts.md) §§2–3 with shift $u$ on this three-dimensional hypersurface. At selected points the terminal equations in the ambient regular chart have fixed-scalar rank three. Two generic proper cuts bring the components through those points down to curves. A final proper cut suffices on each curve unless the terminal tests vanish there. In the latter case persistence on the original supports applies, and the embedding has scalar powers through $211(k+4)\ge n-A+1$ for a varying scalar. A constant scalar costs one. This uses no smoothness of $Q_*$ and takes no derivatives of it. With $P_4(a,b,c)=3c^2(2ab-b^2-ac)+7c^4/8$ the price is
$$
 (k+4)^3\left\lceil D_uP_4(l)/4\right\rceil
 =131502973029030486382439218565820000000 .
$$

## Accounting and checks

For $3\le w\le5$, $\lceil w/3\rceil\le d\le36$, $d\le h\le625$, take the union of the applicable intervals from $\max(d,4)D$ through $67A-1$. Require a direct count if either value of $\kappa$ leaves a gap. Of 64,360 triples, 8,863 require direct counts. These consist of 6,800 at index three, 1,354 plain at index four and 210, 173, 172, 154 filtered at degrees eight through eleven. Degree eight now costs $126767341574440001921185713164549302813$. The maximum direct cost is still at degree eleven. At most one final regular factor survives, so only the maximum of all final costs is added.

| Quantity | Bound |
|---|---:|
| Common charges through Middle | 11912322335027909286919426283187094293 |
| Largest last auxiliary | 131502973029030486382439218565820000000 |
| Largest direct count | 141602600211923288538579279344567984375 |
| Total | 153514922546951197825498705627755078668 |
| Slack below $\lfloor P_{\rm BLS}/2^{128}\rfloor$ | 580265075007458603323448899146445817 |

Run [the full certificate](../../../scripts/probes/probe_mca_quarter_cleared.py) and [the independent check](../../../scripts/probes/probe_mca_quarter_cleared_checks.py) with Python 3 and assertions enabled. The latter recomputes the derivative price by finite differences of monomial counts, tests 20 small boxes and recomputes the two large comparisons by residual-index coordinates and a marked degree variable. These tests check arithmetic. The geometric arguments remain written.
