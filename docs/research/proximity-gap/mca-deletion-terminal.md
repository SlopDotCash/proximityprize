# Terminal estimates after regular assignments are removed

For the [second polar count](mca-polar-deletion.md), put
$A=727650000$. This note bounds the original regular load of each
factor of index w and degree d by $(435w+17d)B/10000$. Use the same
414 triples, heights and notation as the
[previous terminal comparison](mca-polar-terminal.md). In particular
$g$ is chart order, $D=2^{29}-1$ and $\delta=dD+E$ is weighted
degree. The caps are chosen before testing local data.

## How the replay covers the cases

The [combined replay](../../../scripts/probes/probe_mca_deletion_terminal.py)
reads the earlier tree, including the separate cases. It expands actual
maxima before numbering records within each index. The compressed JSON
gives 2,612 replacements among 57,632 inputs. Each split exhausts the
partitions, attainable pairs of maxima or all $d\le t_0\le d+w$ as
appropriate. The replay checks both ends of each height interval.
All ordinary choices use the earlier signed minor comparison with
the new A and price. The ten calls to the two
[earlier resultant tests](mca-polar-resultants.md) use their original
floors less 40,000. In those tests A has coefficient one after
normalization and the separate persistence guard is checked again.

For example the smallest ordinary floor is at $(w,d,\ell,t_0,j,\lambda)
=(5,14,1,16,2,1)$ with a simple quadratic and doubled quartic.
The outer caps are $(685495019,19662,8990,2320,25085,4405,0)$,
$b=14838$, $\theta=399$ and $\eta=0$. At height 1327 and mark
$i=0$ the normalized comparison is exactly

    26754121475845695446157810 / 7274611365220842222336336.

The supporting line and the direct minimum agree at contact ten.

For 41 leaves the selected coefficient contains a quadratic group
with multiplicity $m=1$ or 2 and a quintic with multiplicity three.
Use the [quadratic mark](mca-polar-terminal.md) with clipped quadratic
mass z. Keep the linear mark i and set
$q=b-\theta i-\eta(g-i)-s z$. Subtract $2MsD$ in the signed
comparison. For discriminant weights $\alpha,\beta$ on the two
groups the replay requires $4\beta\le3$ and
$(\theta-\eta)(m-\alpha)\ge s$. As $K\ge M\theta$,
$(K-M\eta)(m-\alpha)\ge Ms$. Thus the unused quadratic excess
pays for the rest of the shift. The linear contribution remains
$(K-M\theta)\lambda D$. As before, evaluate all $0\le i\le\lambda$,
$0\le z\le2$ and $0\le g\le w+d$.

## Four index-five comparisons

Here $(w,d,\ell,j,\lambda)=(5,14,1,2,0)$ and $t_0=17,18$.
Use the [half-edge replay](../../../scripts/probes/probe_mca_half_edge.py).
With positive jets $v,W,C$ and centered ordinate U put

    H=[WC]f=C₀P² or C₀QP²,   M₀=[vW²]f+2[v²C]f,   V=M₀−∂_U H.

The doubled squarefree group P has degree r equal to six or five
respectively. Q, when present, is a coprime quadratic. Neither group
contains linear factors. The ordinate degree of H is twelve.
The weighted degrees give $\Delta(V)\le11D+E$ and
$\deg_X C_0+2E_P+E_Q\le E$, omitting absent terms.

### A derivative correction

Use the chart of [the earlier resultant proof](mca-polar-resultants.md).
At offset a and letter degree N the outside site exponent is $a+N-5$.
The enlarged column list consists of
$(1+W-C+J)^iW^bC^l$ for $5-a\le i+2b+3l\le5$.
The row weights of W, C and J are 1, 2 and 3. Rows of weight
below $g-a-N+5$ vanish. H and $UM_0$ are read at the same
ordinate exponent $s=N-2$. Recover H through weights 3,4,5,5
at offsets 0,1,2 and higher. For $UM_0$ use 2,4,5,5. At the
first three offsets $UM_0+2aH$ is recovered through weight $2+a$.
The [integer block identities](../../../ArkLib/Research/ProximityGap/Frontier/McaHalfEdge.lean)
prove these relations even with unused columns set to zero.

The minimum s in H is therefore bounded below by
$g,g-2,g-4,g-a-2$ respectively. In $M_0$ the corresponding lower
bounds are $g,g-3,g-5,g-a-3$. At $a=0,1,2$ one also has

    M₀[a,g−2a−1] = −2a H[a,g−2a].

Thus for a positive clipped order u the weight of V is at least
$L(u)=\min((g-1)u,2+(g-5)u)$. At $u=1/2$ the weight of
$UV+gH$ is at least $(g+1)/2$. The only possible terms of weight
$g/2$ have multiplier $-2a-(g-2a)+g=0$.

### Removing common factors

If $P^2$ does not divide V choose $l=0$ or 1 maximal with
$P^l\mid V$. Put $R=P/\gcd(P,V/P^l)$ using primitive factors.
Its degree p is r or lies between 2 and $r-2$. Apply the
[homogeneous resultant bound](mca-polar-resultants.md#a-general-resultant-estimate)
to R and $V/P^l$ of nominal degree $m=11-lr$. At a positive
order u of R take the nonnegative part of

    L(u) − l Σ_{z in P} min(u,z) + [u=1/2]/2.

For the bonus apply multiplicativity of the weighted Gauss norm
to $(UV+gH)/P^l$ **before** evaluation. The H term still vanishes
on R and the half-order root has actual order one half. The replay
only uses this bonus for zero content order, g equal to the positive
count, four halves and all other positive orders one. Round the
sum up once per site to get the order bound q.

The score $D(2q-pm)$ costs at most $p(E-lE_P)+mE_R$ on average.
For weight y retain $nc(1-py)$ for content order c. In the groups
Q, R and $P/R$ omit empty groups. For degrees $v_i$,
multiplicities $m_i$, discriminant weights $a_i$, mean weights
$b_i$ and cross weights $x_{ik}$ check

    (v_i−1)a_i + v_i b_i + Σ_{k≠i} v_k x_ik
        + y[p(m_i−l·1_{i in P}) + m·1_{i=R}] ≤ m_i.

This pays the total excess including possible slack in the degree
bound on V.

### When the doubled group divides V twice

Call a site active if $c=0$ and g equals the positive root count
of H with multiplicities and is nonzero. For $r=6$ one must have
$V=0$ by degree. At an active site $M_0(0,U)$ has order at least
g while $\partial_U H(0,U)$ has order $g-1$, a contradiction.

For $r=5$ put $J_0=V/P^2+11C_0\partial_U Q$. Its nominal degree
is one and $\Delta(J_0)\le D+E-2E_P$. At an active site let i be
the positive count of Q. Reduction of P is nonzero by primitivity.
The leading term of $V(0,U)$ is $-g$ times that of $H(0,U)/U$.
Hence $i=0$ is impossible and division gives

    J₀(0,U) = (11i−g) C₀(y) Q[0,i] U^(i−1) + O(U^i).

If $J_0=0$ require $g=11i$. Otherwise $J_0$ is coprime to Q.
At active sites with $i=2$ or $g=11$ it vanishes at the center.
Let q be the sum of the clipped orders of Q there, zero elsewhere.
The resultant score is $D(2q-2)$, costing at most
$2(E-2E_P)+E_Q$. For weight y retain $nc(1-2y)$ and charge
$3y$ to Q. Vanishing at the center alone does not give two units
of order when there is only one positive root.

### Signed test and scope

Let $C_*$ denote the sum of the weighted centered scores and
retained content. Its average is at most E. Apply the signed
comparison with constant mark $b=60000$,

    MbA + K(14D+C_*) − D(J−J′) + n[R′(b−g)−R(b)] > 0.

The outer caps are $(150000000,81353,38813,12869,103982,0,0)$.
The replay enumerates content through 19 since $g\le19$, the
contact allowance grows by one for each unit after two, and
the retained content coefficient is positive. All 17 weight
choices pass at both grades and both height endpoints. The
minimum normalized floor is 914,006.

In total the combined replay checks 678,484 ordinary comparisons,
10,116 quadratic comparisons and 974,150 local states for the
four new resultant cases, in addition to the earlier resultant
tests. Run both commands with Python 3.12 and assertions enabled.

~~~sh
python3.12 scripts/probes/probe_mca_polar_deletion.py
python3.12 scripts/probes/probe_mca_deletion_terminal.py
~~~

[The Lean rank lemmas](../../../ArkLib/Research/ProximityGap/Frontier/McaDeletionRank.lean)
check the fixed-order saving, normalization and rational tangent.
The block and valuation lemmas in `McaHalfEdge` assume the
displayed chart inputs. The global geometry, interpolation
assembly and numerical replay remain outside the Lean theorem.
