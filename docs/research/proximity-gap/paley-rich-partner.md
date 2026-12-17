# Bounding the original Paley operator by separating rich affine lines

Let $p$ be an odd prime, $\chi$ its quadratic character and $A,B\subseteq\mathbb F_p$. Suppose $|A+A|\le C |A|$ and $\min(|A|,|B|)\ge p^\beta$ for fixed $C,\beta>0$. The partner $B$ is arbitrary. We obtain a power saving in the original signed problem if
$$
                           |A||B|\ge p^{5/8-1/7500}.
$$
More precisely, for some $\delta=\delta(C,\beta)>0$,
$$
        \| (\chi(a-b))_{A\times B}\|_{\mathrm{op}}
                       \ll_{C,\beta} \sqrt{|A||B|}\,p^{-\delta}.        \tag{1}
$$
This includes arbitrary bounded vertex weights and a simultaneous projective change, omitting poles at negligible cost. The balanced threshold is $p^{5/16-1/15000}$. This is a written result using the finite-field incidence bounds below and the [mixed slope argument](paley-mixed-slopes.md). It requires no height, Dirichlet or Vojta assumption. It leaves pairs without a structured side open.

The old product threshold was $p^{5/8+\epsilon}$. Near equality in the low-occupancy estimate would require many lines with almost the maximum number of hits on the arbitrary partner. [Petridis, Roche-Newton, Rudnev and Warren, Theorem 2.3](https://arxiv.org/pdf/1911.03401#page=4) forces either concurrency or parallelism. Concurrent families cost little in the collision formula. Parallel families with significant first-side intersections yield a small-difference subset of the partner localized inside few translates of the first side. A separate estimate on the original signed matrix handles every such subset.

## Setup and inputs

Use the reduction of [mixed slopes](paley-mixed-slopes.md#a-slope-inequality) to a proper progression $P$ of fixed rank $R=O_C(1)$ on the structured side. We can work with $m=|P|,n=|B|\ll\sqrt p$,
$$
        mn\ge p^{5/8-\gamma},\qquad \gamma=1/7250 .
$$
Indeed if either original size exceeds $p^{1/2+\tau}$ for a small fixed $\tau>0$, the complete Gram moment against the polynomial-size partner gives the claim. Otherwise enlarge the first side by the bounded factor of the progression theorem and tile into comparable boxes capped at order $\sqrt p$, partitioning the second side likewise. The product loss is $O_C(p^{2\tau})$, admissible for $2\tau<\gamma-1/7500$. The block norm inequality then gives (1). In particular $m,n\gg p^{1/8-\gamma}$ after this reduction.

Set
$$
 K=p^{9\gamma},\quad H=m\sqrt n\, p^{-1/4+9\gamma/4},
 \quad \ell=\gamma/(100(R+1)),\quad L=\lfloor p^\ell\rfloor,
 \quad k=\lceil 1/\ell\rceil .
$$
Put $X=P+P-P$ and take the [contracted steps](paley-affine-amplification.md#one-set-with-bounded-doubling) $D$, excluding the zero step, of size $\gg_R mL^{-R}$ and bounded doubling. Write $r_Z(c,t)=|\{z\in Z:cz+t\in Z\}|$ and use $c\ne0$. Put $d_c=r_D(c,0)$ and $\mu_c=\max_t r_X(c,t)$. We use the [point-line consequences](paley-affine-amplification.md#tools-and-conventions)
$$
 \sum_c d_c^2\ll_R |D|^2\log p,\quad
 \sum_{d_c>0}\mu_c^2\ll_R m^2\log p,\quad
 \sum_{c,t:r_B(c,t)\ge2} r_B(c,t)^3\ll n^4\log p .                   \tag{2}
$$

First greedily remove intersections with translates of $X$ as in the [large-intersection estimate](paley-mixed-slopes.md#treating-the-large-intersections-together) while their size exceeds $H$. Its proof is unchanged. Indeed $H\gg p^{1/8-\gamma}$, and if a size class $[h,2h)$ occurs, $T=n/h$ satisfies $mT\le mn/H\ll\sqrt p$. The only final term requiring a power saving there is
$$
    \frac{p^{1/4} L^{2R+1} T^{2/3}\sqrt{\log p}}{n}
    \le \frac{p^{5/12-3\gamma/2} L^{2R+1}\sqrt{\log p}}{(mn)^{2/3}}
    \le p^{-5\gamma/6} L^{2R+1}\sqrt{\log p}.
$$
We retain the original $m,n$ for normalization. Every later remainder $B'\subseteq B$ has at most $H$ points in each translate of $X$.

## Extracting columns from a parallel family

Whenever there is a slope $c$ with at least $n/K^{11}$ distinct intercepts $t$ satisfying
$$
                r_{B'}(c,t)\ge n/K,\qquad r_X(c,t)\ge m/K^9,          \tag{3}
$$
choose $\lceil n/K^{11}\rceil$ of those intercepts as $T_0$. The graph of $(u,v)\in B'\times B'$ with $v-cu\in T_0$ has at least $\rho n^2$ edges for $\rho=K^{-12}$. Pad both sides by isolated vertices to size $n$.

There is a subset $C_0$ of the neighborhood of one source with
$$
                 |C_0|\gg\rho n,\qquad |C_0-C_0|\ll |T_0|^4/(\rho^5 n^3)\ll n K^{16}.      \tag{4}
$$
Here are details. Call a pair of targets bad if they have fewer than $\rho^2n/100$ common sources. In the neighborhood of a random source the expected number of ordered bad pairs is at most $\rho^2 n^2/100$, while the expected square of the size is at least $\rho^2 n^2$. Thus some neighborhood of size $s$ has $s^2-25\#\mathrm{bad}\ge3\rho^2 n^2/4$. Keep as $C_0$ the targets with at most $s/4$ bad partners inside it, losing at most $4s/25$. Every pair $v,w$ kept has at least $s/2$ intermediate targets good for both. Choosing common sources for the two steps gives $\gg\rho^5 n^3$ representations of $v-w$ as an alternating sum of four labels of $T_0$. They are distinct for fixed endpoints since the ordered labels and starting point recover the path. In particular $s\ge\rho n/2$, so we have at least $\rho^5 n^3/40000$ representations. Use $|T_0|\le 2n/K^{11}$ to obtain (4).

The [Lean extraction theorem](../../../ArkLib/Research/ProximityGap/Frontier/PaleyExtraction.lean)
gives $|C_0|\ge \rho n/2$ and $|C_0-C_0|\rho^5 n^3\le40000|T_0|^4$
for every such neighborhood family. It counts unpopular differences
in the [averaging step](../../../ArkLib/Research/ProximityGap/Frontier/PaleyApex.lean),
[prunes](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPrune.lean) the selected neighborhood,
and applies the [difference count](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPopular.lean) twice.
A difference with fewer than $\rho^2n/100$ representations in
$T_0-T_0$ can have fewer than this many common sources only, since
each shared source gives a distinct representation. The remaining
incidence and analytic steps in (1) are written proofs.

Moreover $C_0$ lies in a translate of $X-cX$ since $T_0\subseteq X-cX$. By any witness to (3) the sets $X$ and $cX+t$ share a subset $W$ of size at least $m/K^9$. We have
$$
             |P+X-cX|\le |P+X-W|\,|W-cX|/|W|\ll_R m K^9
$$
by Ruzsa's triangle inequality and bounded expansions of $P$. A maximal disjoint collection of translates $z+P$, $z\in X-cX$, therefore covers $X-cX$ after replacing $P$ by $P-P$. The latter lies in $O_R(1)$ translates of $P$. Hence $C_0$ is covered by $O_R(K^9)$ translates of $P$.

Split each translate into $O_R(L^{2R})$ short boxes of coordinate diameters at most $N_i/L^2$ for the side lengths $N_i$ of $P$. Extract one intersection $C_1$ of size
$$
         s_1\gg_R nK^{-21}L^{-2R}\gg_R nK^{-22},\qquad
                       |C_1-C_1|\ll nK^{16}.                         \tag{5}
$$
Remove it and repeat (3) until no such slope remains. The extracted sets are disjoint. We prove a bound of the form (1) on each, normalized by $\sqrt{ms_1}$. Squared norms add as an upper bound under horizontal concatenation, so no power is lost in the iteration.

## Cancellation on each extracted set

Fix $b\in C_1$. For $U=P-b$, $V=(b-C_1)\setminus\{0\}$ consider the distribution of $(x-b)/(b-b')$ over $x\in P,b'\in C_1\setminus\{b\}$, with mass $1/(ms_1)$ per choice. At nonzero arguments its squared $\ell^2$ norm is bounded by
$$
         \ll_R \frac{K^{98}\log p}{mn}+\frac{K^{38}}p .              \tag{6}
$$
To check this apply the [rectangular grid proof](paley-optimized-steps.md#a-rectangular-grid-estimate) keeping the size of the enlarged grid explicit. Let $M=|U||V|\asymp ms_1$ and $J=|(U-U)\times(V-V)|\ll_R mnK^{16}$. If the maximum occupancy on a nonzero slope is in $[r,2r)$, subtract all translating vectors in $U\times V$ from a maximizing line. These produce at least $M/(2r)$ distinct lines meeting the enlarged grid in at least $r$ points, since equal translates correspond to points of $U\times V$ on a single parallel.

For $r>C'(1+J/p)$ the [point-line bound of Lewko, Theorem 1](https://arxiv.org/pdf/2609.27023#page=2) gives $O(J^2/r^3+J/r)$ lines. Since $r^2\le M\le J$, the number of slopes is $O(J^2/(Mr^2))$. Each contributes at most $4r^2$ to the nonzero collision count. At smaller occupancies use the first moment $M$. Thus the normalized bound is $O(J^2\log p/M^3+J/(pM))$, giving (6) by (5). The zero argument separately has mass at most $1/m$.

For clarity put $Z(v)=|L^{-1}\sum_{0\le i<L}\chi((v+i)(v+i+1))|$. The [column Gram argument](paley-mixed-slopes.md#treating-the-large-intersections-together) applies since $b-b'$ is a short step inside the extracted box. The fourth power of the normalized operator is $O_R(s_1^{-1}+L^{-1}+\max_b \sum_v\pi_b(v) Z(v))$ with the preceding subprobability $\pi_b$. At nonzero arguments Jensen and Cauchy, using $\sum_v Z(v)^{4k}\ll_k\sqrt p$, bound the $2k$-th power of this last sum restricted to $v\ne0$ by
$$
          \ll_{R,k} \left(\frac{\sqrt p K^{98}\log p}{mn}
                                    +\frac{K^{38}}{\sqrt p}\right)^{1/2}.
$$
Both terms save powers since $(1+9\cdot98)\gamma<1/8$. This proves the extracted-set bound.

## Counting the remaining maps

For the final remainder $B'$ write $x_{ct}=r_X(c,t)$ and $y_{ct}=r_{B'}(c,t)$. Keep $y_{ct}\ge2$. By the [affine amplification and collision formula (5)–(6)](paley-affine-amplification.md#one-set-with-bounded-doubling), the $4k$-th power of the operator normalized by $\sqrt{mn}$ is
$$
          \ll_{R,k}\frac1n+\frac{\sqrt{p\Gamma_*}}{m|D|n^2},\qquad
          \Gamma_*\le\sum_{c,t} d_c x_{ct}y_{ct}^2.                 \tag{7}
$$
For any subcollection of the maps, let $Y$ bound its $y_{ct}$ and let $\mu'_c$ denote its largest $x_{ct}$ at the given slope, zero for absent slopes. Write $E=\sum y_{ct}^3$ over the subcollection. The contribution to the last sum in (7) is
$$
 \ll_R (Y(mnH)^2)^{1/3}\!
             \left(\sum d_c^2\right)^{1/2}
             \left(\sum_{d_c>0}(\mu'_c)^2\right)^{1/6} E^{1/3}.       \tag{8}
$$
Indeed $S_c=\sum_t x_{ct}y_{ct}\ll_R mnH$ by the translate occupancy of $B'$, since $x-b=c(x'-b')$ gives at most $H$ pairs on the left for each pair on the right. With $v_c=\sum_t x_{ct}y_{ct}^2$ we have $v_c\le Y S_c$ and $v_c^2\le S_c\mu'_c\sum_t y_{ct}^3$. Multiply and apply Hölder as in the [slope inequality](paley-mixed-slopes.md#a-slope-inequality).

We split the maps into four classes.

1. With $y_{ct}< n/K$, use (8) with $Y=n/K$.
2. Among $y_{ct}\ge n/K$ call a slope heavy if it has at least $n/K^{11}$ such maps. There are $O(K^{14}\log p)$ heavy slopes by (2). On those slopes set aside the maps with $x_{ct}<m/K^9$. For this collection $\sum_c(\mu'_c)^2\ll m^2 K^{-4}\log p$ in (8). In all remaining collections each slope supports fewer than $n/K^{11}$ maps by termination of (3) and the definition of heavy.
3. From the remaining lines $z\mapsto cz+t$ remove any family of at least $n/K^5$ lines concurrent at a finite point, repeating until none exists. This takes $O(K^8\log p)$ families by (2). Every family contains at most one intercept per slope and therefore costs at most $n^2\sum_c d_c\mu_c\ll_R n^2 |D|m\log p$ by (2).
4. In the remainder group the $y_{ct}$ in ranges $[n/r,2n/r]$ with $1\le r\le K$ and $O(\log p)$ groups, assigning overlaps once. One can use the values $K,K/2,\dots$ down to the last value at least one. Each group has fewer than $n r^3/K$ maps for large $p$. Otherwise take $k_0=\lceil nr^3/K\rceil$ of them and apply [Petridis, Roche-Newton, Rudnev and Warren, Theorem 2.3](https://arxiv.org/pdf/1911.03401#page=4) to $B\times B$, since $B'\subseteq B$. The lines have at least $\alpha n$ hits with $\alpha=1/r\gg n^{-1/2}$, and $\max(k_0,\alpha^{-2}n)\ll n K^2=o(p)$. The theorem gives either
$$
    \gg \alpha^{16}k_0^3/n^2\ge n/(K^3 r^7)\ge n/K^{10}
       \quad\text{parallel lines, or}\quad
    \gg \alpha^8 k_0^2/n\ge n/(K^2r^2)\ge n/K^4
       \quad\text{concurrent lines},
$$
where the displayed lower bounds are up to absolute factors. Both contradict the preceding exclusions. Thus $E\ll n^4 K^{-1}\log p$ for the entire fourth class.

Combining (2) and (8) for classes one, two and four and adding class three gives
$$
 \Gamma_*\ll_R (\log p)^2
      \left(m|D| n^{7/3}H^{2/3}K^{-1/3}
                      + n^2 |D|m K^8\right).
$$
In (7) the first term in parentheses costs at most a constant times
$$
   L^{R/2}\log p\,
       \frac{p^{5/12+3\gamma/4}}{(mn)^{2/3}}K^{-1/6}
          \le L^{R/2}\log p\,p^{-\gamma/12}.
$$
The other term costs $O_R(L^{R/2}\log p\, p^{-1/8+37\gamma})$. Both save a fixed power by the choice of $\ell$. This proves (1) on the final remainder, completing the proof.
