# Affine energy and the distribution of differences inside cells

Suppose $p$ is an odd prime, $|A|=m$, $|B|=n$, $|A+A|\le Km$ and $m,n\ge p^\beta$. The partner $B$ is arbitrary. Here is a written improvement to the [mixed slope estimate](paley-mixed-slopes.md). Fix $K,\beta,\epsilon>0$. For some $\delta>0$ depending only on these parameters,
$$
 \frac{\|(\chi(a-b))_{A\times B}\|_{2\to2}}{\sqrt{mn}}\ll p^{-\delta}
 \quad\text{if}\quad
 \max\left\{\frac{m^{28} n^{29}}{p^{71/4}},
            \frac{m^{43} n^{29}}{p^{43/2}}\right\}\ge p^\epsilon .    \tag{1}
$$
In particular the product threshold is $mn\ge p^{18/29+\epsilon}$ and the balanced threshold is $\min(m,n)\ge p^{43/144+\epsilon}$. For the product statement use the first monomial when $m\le p^{1/4}$ and the second otherwise. The [Fourier method](paley-dilation-packing.md) gives a stronger bound for intervals.

## Two places to retain multiplicities

If many affine maps have large overlap with the partner, two such maps frequently have overlapping images. Their relative maps must therefore repeat. This puts a **lower** bound on the affine energy. The distributions of intercepts at the various slopes give an upper bound. Both bounds use just the same point-line estimate.

In the other regime many columns lie in translates of one progression. Each ordered pair within one short cell supplies a step. A single affine map counts a collision of two such pairs and their two row labels simultaneously. Keeping the cell sizes in that identity gives a saving over allowing every possible step for every column.

Use the reductions in [the mixed slope argument](paley-mixed-slopes.md#a-slope-inequality). Enlarge the source to a proper progression $P$ of bounded rank $R$ by [Green and Ruzsa](https://arxiv.org/pdf/math/0505198#page=2). We may work with $m=|P|$ and $m,n\le\sqrt p$. In detail, above $p^{1/2+\xi}$ on either side use the complete Gram estimate with a sufficiently high fixed moment. Otherwise tile $P$ and partition $B$ into blocks of size comparable to the original size capped at $\sqrt p$. A box can be tiled by keeping whole coordinates up to the target size, splitting the next coordinate into comparable intervals, and fixing the rest. The cost in each monomial in (1) is $O(p^{72\xi})$. Choose $\xi$ small enough that (1) holds on all blocks with a fixed margin $\sigma>0$, decreasing $\beta$ if necessary. The normalized operator bound passes to the union by Cauchy on the block vector norms.

Write $\lesssim$ for bounds allowing constants depending on fixed parameters and powers of $\log p$. For $c\ne0$ put $r_{U,V}(c,t)=|U\cap(cV+t)|$, $r_U=r_{U,U}$. For $u=|U|,v=|V|\ll\sqrt p$ we use
$$
 \sum_{c,t:\ r_{U,V}\ge2}r_{U,V}^3\lesssim u^2 v^2 .                   \tag{2}
$$
Apply [Lewko, Theorem 1](https://arxiv.org/pdf/2609.27023#page=2) to $V\times U$ as in the [affine note](paley-affine-amplification.md#tools-and-conventions). Richness $b$ above a large constant gives $O((uv)^2/b^3+uv/b)$ lines. Use $b^2\le uv$ and sum dyadically. For bounded richness at least two count distinct point pairs.

Let $L=\lfloor p^\ell\rfloor$, with $\ell>0$ sufficiently small in terms of $\sigma,\beta,R$, and $k=\lceil 1/\ell\rceil$. Use the contracted nonzero steps $D$, $|D|\gg_R mL^{-R}$, and $X=P+P-P$ from the affine note. We will set $1\le T\le n$ with $mT\le\sqrt p$ and $H=n/T$ polynomially large. As in the mixed slope argument greedily remove a largest intersection with a translate of $X$ while its size exceeds $H$. Normalize every submatrix by $\sqrt{mn}$.

## Energy of rich maps on the remaining columns

Let $B'$ be the remaining partner. The ordered distinct-pair count in the affine note is
$$
 \Gamma_*=\sum_{c,t} d_c r_X(c,t)r_{B'}(c,t)(r_{B'}(c,t)-1),
 \qquad d_c=|D\cap cD|.
$$
We show $\Gamma_*\lesssim m^2 n^3 T^{-5/7}$. Enlarge $X$ to $Y=X+(D\cup\{0\})$. If $r_X(c,t)>0$, then $r_Y(c,t)\ge\max(r_X(c,t),d_c)$ by adding each step pair to one witness. The set $Y$ has size comparable to $m$ and bounded doubling.

Partition contributing maps $g(x)=cx+t$ dyadically by $r_Y(g)\asymp m/q$, $r_{B'}(g)\asymp n\tau$, and then by the number of maps per slope, in $[v,2v)$. Use $0<\tau\le1$. For the resulting family $\mathcal G$ let $s$ be its number of slopes and $U=|\mathcal G|\asymp sv$. Its contribution divided by $m^2 n^2$ is $O(z)$ with $z=U\tau^2/q^2$.

The [maximum slope estimate](paley-affine-amplification.md#tools-and-conventions) gives $s\lesssim q^2$ on the at most $|D|^2$ slopes. Also $\sum_t r_Y(c,t)r_{B'}(c,t)\ll_R mnH$, since each difference $y-b$ has $O_R(H)$ representations by covering $Y$ by boundedly many translates of $X$. Hence $v\lesssim Hq/\tau$. By (2), $U\lesssim n\tau^{-3}$. Thus
$$
 z\lesssim Hq\tau,\qquad z\lesssim\frac n{q^2\tau},
 \qquad z^3\lesssim nH^2\tau.                                        \tag{3}
$$
If $\tau\le T^{-1/7}$ this gives $z\lesssim H T^{2/7}$.

Suppose $\tau>T^{-1/7}$. If $q\ge T\tau$ then (3) gives $z\lesssim nT^{-2}\tau^{-3}\le nT^{-11/7}$, which suffices. Thus assume $q<T\tau$. In particular $v\ll_R Hq/\tau\ll_R n$ by the common-intercept estimate, and $n\tau^2\ge n^{5/7}$. Let $\mu(f)=\#\{(g,h)\in\mathcal G^2:g^{-1}h=f\}$ and $E=\sum_f\mu(f)^2$. Cauchy on the common outputs in $B'$ gives
$$
 \sum_f\mu(f)r_{B'}(f)=\sum_{g,h}|gB'\cap hB'|
       \ge \frac{(\sum_g |B'\cap gB'|)^2}n\gg U^2 n\tau^2.
$$
Terms with overlap at most one cost at most $U^2$. On the rest, Hölder gives $(\sum\mu r)^3\le (\sum\mu)(\sum\mu^2)(\sum r^3)$. By (2),
$$
                         U^4\tau^6/n\lesssim E.                       \tag{4}
$$

For the upper bound, write $V_a$ for the intercepts at slope $a$. For fixed slopes $a,b,c,d$ and intercepts $x,y,z',w$, the relative-map equality requires $ad=bc$ and
$$
                uy+z'=ux+w,\qquad u=c/a=d/b.
$$
Write $J(V,W;u)=\sum_t r_{W,V}(-u,t)^2$. By Cauchy the number of solutions is at most $\sqrt{J(V_b,V_c;u)J(V_a,V_d;u)}$. For any at most $s$ distinct nonzero $u$ and sets of size at most $2v$,
$$
 \sum_u J(V,W;u)\lesssim s v^2+\sqrt{s}\,v^3.
$$
Indeed the terms of richness one cost $O(sv^2)$. For larger terms use Cauchy between the first and third moments and (2), which applies since $v\ll_R n\le O_R(\sqrt p)$.

For fixed $b,c$ the possible $a$ yield distinct $u$, with $d$ forced. For fixed $a,d$ use $u=d/b$. Cauchy on the slope quadruples therefore gives
$$
             E\lesssim s^2(sv^2+\sqrt s\,v^3)
                   \lesssim U^3(v^{-1}+s^{-1/2}).                     \tag{5}
$$
Combining (4) and (5),
$$
 z\lesssim \frac{n}{q^2\tau^4}(v^{-1}+s^{-1/2}).
$$
Use $v\gtrsim z/\tau^2$, $s\gtrsim zq/(H\tau)$ and $q\gtrsim z/(H\tau)$ from the earlier bounds. The two terms give $z^4\lesssim nH^2$ or $z^4\lesssim nH^3/\tau$. Multiply the latter, weaker bound by (3) to obtain $z^7\lesssim n^2H^5$. Hence $z\lesssim HT^{2/7}$ in all cases. Summing the logarithmically many levels proves the claim. The [Gram estimate (5)](paley-affine-amplification.md#one-set-with-bounded-doubling) now gives for the remaining norm
$$
       \Delta^{4k}\lesssim \frac1n+\frac{\sqrt p\, L^R}{m\sqrt n\,T^{5/14}}.    \tag{6}
$$

## Collisions between cells

Use the dyadic classes $[h,2h)$ of removed intersections from the [mixed slope proof](paley-mixed-slopes.md#treating-the-large-intersections-together). For each nonempty class let $B_0$ be its union, $J=n/h\le T$. We have $|B_0+P|\ll_R mJ\le O_R(\sqrt p)$ and every translate of $P$ contains at most $2h$ points of $B_0$. With the same short cells $C_i$ of sizes $s_i$, there are $N\ll_R JL^{2R}$ nonempty retained cells. Use the same visit weights
$$
 \nu(v)=\sum_i s_i^{-1}
   \#\{x\in P,\ b\ne b'\in C_i:(x-b)/(b-b')=v\}.
$$
In addition to the earlier estimate, we show
$$
                    \sum_v\nu(v)^2\lesssim L^{4R} mnJ^{2/3}.           \tag{7}
$$
For $r_{ij}=r_{C_i,C_j}$, the exact identity is
$$
 \sum_v\nu(v)^2=
 \sum_{c,t}r_P(c,t)\sum_{i,j}\frac{r_{ij}(c,t)(r_{ij}(c,t)-1)}{s_i s_j}. \tag{8}
$$
Two ordered pairs $(b,b'),(a,a')$ with distinct endpoints specify one affine map, $c=(b-b')/(a-a')$, $t=b-ca$. Their ratios with centers $x,y$ coincide exactly when $x=cy+t$. The formula includes zero ratios.

Terms with $r_P=1$ cost at most $\sum_{i,j}s_i s_j\le n^2$ by counting the two pairs. This alone need not suffice. We can instead enlarge $P$ in the factor $r_P$ to $X=P+P-P$ and restrict to $r_X\ge2$. Indeed a contributing map has $b-b'=c(a-a')\ne0$, with both differences in $P-P$ by construction of the cells. Adding the respective differences to a row witness gives a second witness in $X$ for the same intercept.

Write $r=r_X$, $y=r_{B_0}$. By disjointness $\sum_{ij} r_{ij}\le y$. Cauchy over $(c,t,i,j)$ bounds the square of the right side of (8) by
$$
 \left(\sum_{c,t:\ r\ge2}r^2 y\right)
 \left(\sum_{i,j}\frac1{s_i^2s_j^2}
       \sum_{c,t:\ r_{ij}\ge2}r_{ij}^3\right).
$$
By (2) the second factor is $\lesssim N^2$. For the first, translate the configurations by all vectors in $P^2$. Two points on a line in $X^2$ and a third in $B_0^2$ are translated to the grids $(X+P)^2$ and $(B_0+P)^2$. Repetition of the first two points is allowed, since the richness of their line in the enlarged grid is still at least two. Each resulting tuple with its line comes from at most $(2h)^2$ choices of the translating vector, by the occupancy bound on the third point. All $m^2$ translations were available. Thus with $r'=r_{X+P}$ and $y'=r_{B_0+P}$,
$$
 \sum_{r\ge2} r^2y
  \ll \frac{h^2}{m^2}\sum_{r'\ge2} (r')^2 y'
  \lesssim \frac{h^2}{m^2}\left(m^4 + m^{8/3}(mJ)^{4/3}\right)
  \lesssim m^2 h^2 J^{4/3}.
$$
For $y'=1$ use the two-point count on the first grid. For $y'\ge2$ use Hölder with (2) on both grids. This proves (7), since $NmhJ^{2/3}\ll_R L^{2R}mnJ^{2/3}$.

As in the mixed slope argument, discard cells smaller than $h/L^{2R+1}$ at normalized norm cost $O_R(L^{-1/2})$. For the retained norm $\Delta_0$, the diagonal and boundary terms in $\Delta_0^4$ cost $O_R(L^{2R}/h+1/L)$. The remaining term raised to $2k$ is bounded by $O_k(p^{1/4}\|\nu\|_2/(mn))$ by the complete moment and Cauchy. Using either the earlier mixed energy bound (separating $v=0$ at cost $1/m$ before taking powers) or (7), we obtain
$$
 \Delta_0^4\lesssim L^{2R}/H+1/L+1/m+
  \left(p^{1/4}L^{2R+1}
    \min\{T^{2/3}/n,\ T^{1/3}/\sqrt{mn}\}\right)^{1/(2k)}.            \tag{9}
$$

## Choosing the cutoff

Put $x=\log_p m,\ y=\log_p n$. The entries in the last column are the common exponent of $p$ in (6) and inside the power in (9), omitting powers of $L$, logarithms and the diagonal.

| Range | $T$ | Term of (9) used | Common exponent |
|---|---|---|---|
| $x\le1/4$ | $(p^{1/4}\sqrt n/m)^{42/43}$ | first | $(71/4-28x-29y)/43$ |
| $x\ge1/4$ | $(\sqrt p/m)^{21/29}$ | second | $(43/2-43x-29y)/58$ |

Both choices give $1\le T\le\sqrt p/m$ because $x,y\le1/2$. From the first monomial when $x\le1/4$ we have $29(x+y)\ge71/4+x+\sigma$. From the second when $x\ge1/4$ we have $29(x+y)\ge43/2-14x+\sigma$. In particular $H=n/T\ge mn/\sqrt p\ge p^{\sigma/29}$ in both cases. The common exponent is at most $-\sigma/58$. Taking $\ell=\min(1,\sigma,\beta)/(1000(R+1))$ absorbs the short-template costs and leaves a power saving after adding all classes. This proves (1).

## Why a second estimate is needed

A stronger bound $\Gamma_*\lesssim m^2n^2$ alone would give the balanced quarter-power scale. It is false for the full partner. Take an interval of length $m=n$ and a partner made of $m/h$ intervals of length $h\mid m$, with gaps exceeding $10m$, in a sufficiently large prime field. For every $|t|\le h/2$ we have $r_X(1,t)\gg m$ and $r_B(1,t)\gg m$. Thus slope one alone contributes $\gg |D|m^3h$. With $h$ a fixed positive power of $m$ and a sufficiently small contraction exponent, this exceeds $m^4$ by a power. It is an obstruction to this estimate, with no conclusion about the signs.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyAffineEnergy.lean) verifies the relative energy and weighted cell inequalities. The [exact probe](../../../scripts/probes/probe_paley_affine_energy.py) checks the collision identities and the translated configurations. The incidence input, asymptotic estimates and conclusion (1) are written arguments. They require a structured source.
