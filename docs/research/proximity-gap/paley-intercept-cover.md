# Covering columns by the intercepts of one slope

Let $p$ be an odd prime, $\chi$ the quadratic character with $\chi(0)=0$, and $A,B\subseteq\mathbb F_p$ of sizes $m,n$. Suppose $|A+A|\le Km$ and $\min(m,n)\ge p^\beta$. Fix $K,\beta,\epsilon>0$. The following is a written operator estimate for an arbitrary partner $B$. For some $\delta=\delta(K,\beta,\epsilon)>0$,
$$
 \frac{\|(\chi(a-b))_{A\times B}\|_{2\to2}}{\sqrt{mn}}\ll p^{-\delta}
 \quad\text{if}\quad
 \max\left\{\frac{m^{16}n^{11}}{p^8},\frac{m^{10}n^{11}}{p^{13/2}}\right\}\ge p^\epsilon. \tag{1}
$$
In particular either $\min(m,n)\ge p^{8/27+\epsilon}$ or $mn\ge p^{27/44+\epsilon}$ suffices. For the latter split at $m=p^{1/4}$.

## Why the covering set should depend on the collisions

In the [iterated estimate](paley-iterated-maps.md) the structured side supplies a fixed shape for clustering the columns. A large global collision count already tells us which affine maps repeatedly align two columns. Fix a single slope $c$ from a contributing class. Every relevant intercept belongs to $X-cX$, where $X$ is a bounded enlargement of the progression on the structured side. The more overlaps on that side, the smaller the intercept set. We can afford to use this larger shape to translate lines while still taking character shifts inside the original progression.

A second issue is that the useful clusters might contain just a fraction $\alpha$ of the columns. Charging directed edges during greedy removal gives an $\alpha^2$ factor in the number of clusters. It pays for the loss from restricting the character sum.

## Set-up and global mass

We argue by contradiction along a sequence with normalized norm $p^{-o(1)}$. Use [Green and Ruzsa, Theorem 1.1](https://arxiv.org/pdf/math/0505198#page=2) and the [block reduction](paley-affine-energy.md#two-places-to-retain-multiplicities) to work with a proper progression $P$ of bounded rank $R$, writing $m=|P|$ and $m,n\le\sqrt p$. The margin in (1) may decrease by a fixed factor. In particular $m,n$ remain polynomially large.

There is a common $f:P\to\mathbb C$, $|f|\le1$, such that after keeping $np^{-o(1)}$ columns,
$$
                  \left|\sum_{x\in P} f(x)\chi(x-b)\right|\ge m p^{-o(1)}
                  \quad\text{for every retained }b.                     \tag{2}
$$
Indeed, for normalized norm $\Delta$ truncate each unit singular vector at $4/\Delta$ times the inverse square root of its side length. The discarded $\ell^1$ norm is at most $\Delta/4$ times the square root of that length. The matrix entries have modulus at most one. Rescaling the remaining coordinates to modulus at most one leaves mean correlation $\gg\Delta^3$, giving (2) by averaging. Relabel the retained set $B$ and its size $n$. Its normalized norm is still $p^{-o(1)}$.

Write $r_{U,V}(c,t)=|U\cap(cV+t)|$, $r_U=r_{U,U}$ and $M_U(c)=\max_t r_U(c,t)$, always with $c\ne0$. We use the following consequences of [Lewko, Theorem 1](https://arxiv.org/pdf/2609.27023#page=2), as in [the affine argument](paley-affine-amplification.md#tools-and-conventions).
$$
 \sum_{c,t:\ r_{U,V}\ge2}r_{U,V}^3\lesssim |U|^2 |V|^2,\qquad
 \sum_{c\in\Omega}M_U(c)^2\lesssim |U|^2.                              \tag{3}
$$
The first requires $|U|,|V|\ll\sqrt p$. The second requires $|U|\ll\sqrt p$, bounded doubling and $|\Omega|\ll |U|^2$. Here $\lesssim$ allows fixed constants and logarithms. Below $\preceq$ also allows $p^{o(1)}$.

Put $X=P+P-P$, $D=(P-P)\setminus\{0\}$ and $d_c=|D\cap cD|$. Then
$$
 \Gamma_*=\sum_{c,t} d_c r_X(c,t)r_B(c,t)(r_B(c,t)-1)
               \succeq m^2 n^3\frac{m^2 n}{p}.                        \tag{4}
$$
Indeed the [Gram estimate (5)](paley-affine-amplification.md#one-set-with-bounded-doubling) gives this with a loss $p^{2R\ell}$ for every sufficiently small fixed template exponent $\ell>0$. Its contracted steps lie in $D$ and all terms are nonnegative. The left side here is independent of $\ell$, so the exponent loss tends to zero. This use of fixed moments followed by a limit avoids requiring uniformity in the moment order.

Select a dyadic class carrying (4) up to logarithms. Group by $M_X(c)\asymp m/L$, $r_B(c,t)\asymp n/q$ and the number of contributing intercepts per slope, comparable with $H$. Take $L,q\ge1$ by adjusting constants. Write $C$ for the number of slopes, $F$ for the contribution divided by $m^2n^3$, and put
$$
                  \rho=C/L^2,\qquad J_0=nq/H.
$$
We have $\rho\lesssim1$ by (3) on $D/D$ and $J_0\gtrsim1$ by the intercept first moment. A translate of $D$ lies inside $X$, so $d_c\le M_X(c)$. Counting the $O(CH)$ maps and then using $CH\lesssim nq^3$ from (3) gives
$$
        \frac{m^2n}p\preceq F,\qquad
        F\lesssim\frac{\rho}{J_0q},\qquad F\lesssim\frac q{L^2}.         \tag{5}
$$

## One slope produces a cover

Choose any slope $c$ in the class. Its contributing intercepts all lie in $Q=X-cX$, with
$$
                        |Q|\asymp mL.                                  \tag{6}
$$
The lower bound follows from the first moment. For the upper bound choose one pair in $X^2$ representing each element of $Q$. Add to the pair any representative of a maximizing intercept $t$. The sum recovers the chosen intercept by subtracting $t$ from its intercept, then recovers both pairs. Thus $|Q|M_X(c)\le |X+X|^2$. Both $Q$ and $-c^{-1}Q=X-c^{-1}X$ have bounded doubling by covering fixed sums of $X$ by boundedly many translates. Each shape has sum and difference with $P$ of size $O_R(mL)$.

Draw an edge $(b,b')$ when $b-cb'\in Q$. There are $\gg Hn/q$ edges. Greedily remove a largest intersection with a translate of either shape. Just before removing a piece of size $h_i$, both degrees of every remaining vertex are at most $h_i$. Charge an edge at the first removal of an endpoint. Thus $2\sum h_i^2\gg Hn/q$. Take a dyadic size class $h_i\asymp h$ of a single shape retaining at least an inverse logarithmic fraction of the square sum. Call that shape $Q$ from now on. Its $J$ pieces contain $N=\alpha n\asymp Jh$ columns. Consequently
$$
              \alpha h\gtrsim H/q,\qquad J\lesssim\alpha^2 J_0.          \tag{7}
$$
By (5), $q,L\lesssim F^{-1}$ and
$$
 mL\preceq \frac p{mn},\qquad
 h/L\gtrsim nFq/L\gtrsim nF^{3/2}\succeq m^3 n^{5/2}/p^{3/2}.
$$
Writing $a=\log_p m,b=\log_p n$, (1) with $a,b\le1/2$ gives $a+b>1/2$ and $2a+5b/3>1$ with fixed margins. For the latter, $16a+11b\le8(2a+5b/3)$ and $10a+11b\le (13/2)(2a+5b/3)$ when $b\le18a$ (otherwise $a<1/36$ and the second branch is impossible). Hence $mL\ll\sqrt p$ and $h/L$ is polynomially large.

## A local bound for two different shapes

The $N$ selected columns are covered by $J$ translates of $Q$. We claim
$$
        \max\{mN/\sqrt p,N/p^{1/4}\}\preceq \sqrt L J^{2/3}.             \tag{8}
$$
Each translate is covered by $O_R(L)$ translates of $P$. Indeed take a maximal disjoint family of translates of $P$ with centers in $Q$, using $|Q+P|\ll mL$, then cover $P-P$ by boundedly many translates of $P$. Greedily remove largest intersections with translates of $P$ until at least half the columns have been removed. At each step the largest size is $\gg N/(LJ)$. Select a dyadic class of sizes in $[k,2k)$ with union $B_1$ of size $\gtrsim N$. Then $k\gg h/L$ and every translate of $P$ meets $B_1$ in at most $2k$ points by the first removal in the class.

Set $U=P-B_1$, so $|U+Q|\ll mLJ$. Use $\Omega=D/D$. For $Z=P$ or $P-P$, put $u_c=|U\cap cU|$. We need
$$
 S_Z=\sum_{c\in\Omega} M_Z(c)u_c
        \lesssim m^2 LJ^{4/3} + m^4 L^2 J^2/p.                         \tag{9}
$$
Translate the line of slope $c$ through the origin by $Q^2$. At least $|Q|^2/M_Q(c)$ distinct lines result, each containing at least $u_c$ points of $(U+Q)^2$. Different slopes give different lines. For $u_c$ above a sufficiently large constant times $1+(mLJ)^2/p$, the point-line theorem gives
$$
       \sum_{\text{high }c} u_c^3/M_Q(c)\lesssim (mLJ)^4/(mL)^2 .
$$
Indeed for a grid of side $w$ the number of lines of richness $b$ above that cutoff is $O(w^4/b^3+w^2/b)$, and $b\le w$. Apply Hölder with exponents $2,6,3$ to $M_Z,M_Q^{1/3},u_c/M_Q^{1/3}$. By (3) the high contribution is
$\lesssim m(mL)^{1/3}(m^2L^2J^4)^{1/3}=m^2 LJ^{4/3}$. For the other slopes use $\sum_\Omega M_Z\lesssim m^2$ by Cauchy. This proves (9), retaining the term that may matter above the square root.

### Character shifts within the smaller shape

Fix a sufficiently small $\ell>0$, $I=[0,\lfloor p^\ell\rfloor)$ and $r=\lceil1/\ell\rceil$. Split each of the $P$-pieces of $B_1$ into $O_R(p^{2R\ell})$ cells by subdividing each progression coordinate of length $s$ into intervals of length $\max(1,\lfloor s p^{-2\ell}\rfloor)$. If $b,b'$ are in one cell, $d=b-b'$ satisfies $|P\triangle(P+id)|\ll_R m p^{-\ell}$ for $i\in I$ by counting boundary strips.

Let $W$ be the sum of the squared cell sizes. By Cauchy,
$$
           Nk p^{-2R\ell}\lesssim W\ll Nk.
$$
Choose unit phases $w_b$ so that the responses in (2) have the same argument after multiplication by $w_b$. By Cauchy separately in each cell $T$,
$$
 \sum_T\sum_{x\in P}\left|\sum_{b\in T}w_b\chi(x-b)\right|^2
       \ge m W p^{-o(1)}.
$$
The diagonal costs at most $mN$, negligible for small enough $\ell$ since $k$ is polynomially large. Shift each off-diagonal term by $id$ and average over $i\in I$. The error is $O_R(mW p^{-\ell})$. Keep the actual $W$ throughout this step.

For $b\ne b'$ in one cell, $x\in P$ and $v=(x-b)/(b-b')$, the shifted product equals $\chi(v+i)\chi(v+i+1)$. Discard $v=0$ at cost $O(W)$. Let $\nu(v)$ count the remaining triples and put $K(v)=\mathbb E_{i\in I}\chi(v+i)\chi(v+i+1)$. The [complete split-polynomial estimate](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean) gives $\sum_v|K(v)|^{4r}\ll_r\sqrt p$. In the expansion the indices of odd multiplicity would have to be invariant under translation by one to give a square. For large $p$ this forces that set to be empty, an event of probability $O_r(|I|^{-2r})$.

We have $\sum\nu\le mW$ and $\sum\nu |K|\ge mW p^{-o(1)}$. Power mean at order $2r$ followed by Cauchy gives
$$
       m^2 N^2 k^2\preceq p^{1/2+4R\ell}\sum_{v\ne0}\nu(v)^2.           \tag{10}
$$
Here $r$ is fixed when taking the limit. The loss from the lower estimate for $W$ occurs only after taking the moment.

### Two ways to count the collisions

Write $B_i$ for the selected $P$-pieces before the short subdivision, and $s_{ij}=r_{B_i,B_j}(c,t)$. Allowing pairs anywhere in each piece, the [affine collision identity](paley-affine-energy.md#collisions-between-cells) gives
$$
 \sum_{v\ne0}\nu(v)^2
  \le \sum_{i,j,c\in\Omega,t}r_P(c,t)s_{ij}(s_{ij}-1)
  \le \left(\sum_{c\in\Omega,t} r_P(c,t)^2 r_{B_1}(c,t)\right)^{1/2}
       \left(\sum_{i,j,c,t:\ s_{ij}\ge2}s_{ij}^3\right)^{1/2}.
$$
In the first sum only $c$ ranges over $\Omega$. The second squared factor is $\lesssim N^2k^2$ by (3). In the first, $\sum_t r_P r_{B_1}\le4k^2 u_c$ since each difference in $U$ has at most $2k$ representations. Thus
$$
                  \sum_{v\ne0}\nu(v)^2\lesssim Nk^2\sqrt{S_P}.
$$
Alternatively a specified numerator and denominator have at most $2k$ representations together. A collision gives two nonzero numerators in $U$ of ratio $c$ and two denominators in $D$ of the same ratio. Consequently
$$
                  \sum_{v\ne0}\nu(v)^2\ll k^2 S_{P-P}.
$$
The upper bounds are independent of $\ell$. Insert each into (10) and let $\ell$ decrease to zero. From (9) the first gives $mN/\sqrt p\preceq \sqrt L J^{2/3}+mLJ/\sqrt p$. Absorb the last term since $LJ/N\ll L/h$ saves a fixed power. This proves (8) for $m\ge p^{1/4}$. For smaller $m$ the second gives $N^2/\sqrt p\preceq LJ^{4/3}+m^2 L^2 J^2/p$. The last term is again negligible relative to the left side. This proves (8).

## Combining the two estimates

Put $E=\max(mn/\sqrt p,n/p^{1/4})$. By (7) and (8),
$$
                  E^6\preceq L^3 J_0^4 \alpha^2\le L^3 J_0^4.          \tag{11}
$$
We now show $F^5 L^3 J_0^4\lesssim1$.

* If $H<\sqrt C$, counting maps gives $F\lesssim L/(nq^2)$. With $F\lesssim q/L^2$ this gives $F^3\lesssim n^{-2}$, contradicting (5) and $2a+5b/3>1$ with a fixed margin.
* If $q\ge F^{-1/5}$, use (5) to get $L^3J_0^4\lesssim (q/F)^{3/2}(Fq)^{-4}\le F^{-5}$.
* If $q<F^{-1/5}$ and $H>n$, use $J_0<q$. Thus $L^3J_0^4\lesssim F^{-3/2}q^{11/2}\le F^{-13/5}\lesssim F^{-5}$.

Otherwise $\sqrt C\le H\le n$ and $n/q^2$ is polynomially large by (5) and $nF^{3/2}\succeq m^3 n^{5/2}/p^{3/2}$. Apply [the affine energy inequalities (4) and (5)](paley-affine-energy.md#energy-of-rich-maps-on-the-remaining-columns) to these $W_0\asymp CH$ maps with overlap $\asymp n/q$ on $B$. The lower bound uses just the common outputs and (3). The upper bound uses the $C$ intercept sets of sizes comparable to $H\le n\le\sqrt p$. Thus
$$
      W_0^4/(nq^6)\lesssim \mathcal E\lesssim W_0^3/\sqrt C,\qquad
      F\lesssim \frac{CH}{nL^2 q^2}\lesssim\frac{q^4}{\sqrt\rho L^3}.
$$
Multiply by the fourth power of $F\lesssim\rho/(J_0 q)$ to obtain $F^5 L^3 J_0^4\lesssim \rho^{7/2}\lesssim1$. By (5) and (11),
$$
       (m^2n/p)^5 \max(mn/\sqrt p,n/p^{1/4})^6\preceq 1.
$$
Expanding gives the contradiction to (1).

## A boundary profile

In units of $\log_p(p^{1/308})$, the following exponents give equality in (5) for the first two bounds, the affine energy comparison, and (11).

| $m$ | $n$ | $L$ | $q$ | $C$ | $H$ | $J_0=J$ | $h$ | $\alpha$ | $F$ |
|---|---|---|---|---|---|---|---|---|---|
| 77 | 112 | 18 | 3 | 36 | 76 | 39 | 73 | 0 | $-42$ |

Thus the numerical inequalities alone permit the product boundary. Whether the simultaneous incidences can occur is a separate question. The argument still needs many progression shifts on one side.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyInterceptCover.lean) checks the intercept injection and directed edge charge from the two degree bounds. The [finite probe](../../../scripts/probes/probe_paley_intercept_cover.py) tests both shapes, the overlap and translated-line counts, and the exponent profile. The analytic and asymptotic arguments above are written proofs.
