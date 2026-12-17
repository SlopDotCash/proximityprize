# A product threshold with one structured side

Let $p$ be an odd prime. Suppose $|A|=m$, $|B|=n$, $|A+A|\le K m$, $m,n\ge p^\beta$ and
$$
                           mn\ge p^{5/8+\epsilon}.                      \tag{1}
$$
For fixed $K,\beta,\epsilon>0$, the relative operator norm
$$
         \mathcal D(A,B)=\|(\chi(x-y))_{A\times B}\|_{2\to2}/\sqrt{mn}
$$
is $O_{K,\beta,\epsilon}(p^{-\delta})$ for some $\delta>0$. This written estimate gives the balanced threshold $p^{5/16+\epsilon}$ with **no structural hypothesis on $B$**. It applies in any common projective chart by the signed determinant identity. One may omit one pole from either set at relative cost $O(m^{-1/2}+n^{-1/2})$.

The [earlier affine argument](paley-affine-amplification.md) removes large intersections with translates one at a time. Once the threshold goes much below $n$, the number of removals consumes the saving. Here we use the sizes of those intersections twice. Small overlaps reduce the cost of repeated image pairs. Large overlaps allow us to treat **all translates of the same size together**. This builds on the clustered interval method of [Chang, Section 4](https://math.ucr.edu/~mcc/paper/131%20DL5.pdf#page=5). Her Theorem 8 already covers intervals below the balanced cube-root scale. Our argument uses progressions of any bounded rank and controls the operator norm.

For the rank-one case see the [Fourier packing argument](paley-dilation-packing.md), which lowers the product threshold to $p^{1/2+\epsilon}$ without any hypothesis on the partner.

## A slope inequality

Use the [point-line consequences and progression notation](paley-affine-amplification.md#tools-and-conventions), including
$$
 r_C(c,t)=|\{x\in C:cx+t\in C\}|,\qquad M_C(c)=\max_t r_C(c,t).
$$
All slopes $c$ are nonzero. The external incidence input is [Lewko, Theorem 1](https://arxiv.org/pdf/2609.27023#page=2). For nonnegative quantities with $v_c^3\le\mu_c e_c$, Hölder gives
$$
 \sum_c d_c v_c
 \le\left(\sum_c d_c^2\right)^{1/2}
    \left(\sum_c\mu_c^2\right)^{1/6}
    \left(\sum_c e_c\right)^{1/3}.                                    \tag{2}
$$
We use this only on the support of $d_c$. If this support has size $O(m^2)$ and $C$ has bounded doubling and size comparable with $m\ll\sqrt p$, the point-line estimates give $\sum M_C(c)^2\ll m^2\log p$ there. The support bound controls the small multiplicities.

By [Green and Ruzsa, Theorem 1.1](https://arxiv.org/pdf/math/0505198#page=2) enlarge $A$ to a proper progression $P$ of bounded rank $R\ge1$ and comparable size. If either side has size at least $p^{1/2+\epsilon/4}$ the complete Gram estimate on the other side suffices. Indeed for a polynomial-size source it gives $\mathcal D^{4k}\ll_k\sqrt p/N$ against a partner of size $N$, by Cauchy and (2)–(3) of the affine note, with sufficiently large fixed $k$. Otherwise tile the progression and partition the partner into comparable blocks, capping each length at order $\sqrt p$. This costs at most $O(p^{\epsilon/2})$ in the size product. By the block norm inequality it suffices to take
$$
             m=|P|,\quad n=|B|,\quad m,n\ll\sqrt p,\qquad
             mn\ge p^{5/8+\sigma}
$$
with $0<\sigma\le1/8$ fixed and smaller than $\epsilon/2$.

Put $X=P+P-P$, $L=\lfloor p^\ell\rfloor$, $\ell=\sigma/(100(R+1))$, $k=\lceil1/\ell\rceil$. Use the contracted nonzero step box $D$ of $P$. It has bounded doubling and size $\gg_R mL^{-R}$. Define
$$
                            H=m\sqrt n/p^{1/4}.
$$
This is $\gg p^{1/8+\sigma}$ since $n\ll\sqrt p$. Greedily remove a largest intersection of the remaining partner with a translate of $X$ while its size exceeds $H$. All submatrices in what follows keep the original normalization $\sqrt{mn}$.

## Remaining columns

For $B'$ the remaining partner, $q=\max_z|B'\cap(z+X)|\le H$. For each slope write $d_c=r_D(c,0)$, $\mu_c=M_X(c)$, and sum only over intercepts where $r_{B'}(c,t)\ge2$. Abbreviate $x_t=r_X(c,t)$, $y_t=r_{B'}(c,t)$, $S_c=\sum_t x_t y_t$, $v_c=\sum_t x_t y_t^2$. Equal intercepts mean $x-b=c(x'-b')$ and there are at most $q$ choices on the left for each $x',b'$, so $S_c\ll_R mnq$. Cauchy gives
$$
   v_c^2\le S_c\sum_t x_t y_t^3,\qquad v_c\le n S_c,\qquad
   v_c^3\le n S_c^2\mu_c\sum_t y_t^3 .
$$
By the [affine collision formula](paley-affine-amplification.md#one-set-with-bounded-doubling), the ordered distinct-pair collision count $\Gamma_*$ is at most $\sum_c d_c v_c$. Apply (2), using $\sum d_c^2\ll_R |D|^2\log p$, $\sum_{d_c>0}\mu_c^2\ll_R m^2\log p$ and the third-moment estimate $\sum_{c,t:\,y_t\ge2}y_t^3\ll n^4\log p$. We obtain
$$
              \Gamma_*\ll_R m|D|n^{7/3}q^{2/3}\log p .
$$
Thus (5) of the affine note bounds the $4k$th power of the normalized norm on these columns by a constant times
$$
 \frac1n+\frac{\sqrt{p\log p}\,L^{R/2}}{m\sqrt n}
                           \left(\frac Hn\right)^{1/3}
   =\frac1n+\frac{p^{5/12}L^{R/2}\sqrt{\log p}}{(mn)^{2/3}}.           \tag{3}
$$

## A mixed energy bound for the removed columns

Let $D_*=(P-P)\setminus\{0\}$ and $U\subseteq\mathbb F_p$ with $|U+P|\ll_R mT$ for some $T\ge1$, $mT\ll_R\sqrt p$. For nonzero numerators and denominators,
$$
    \#\{(u,d,u',d')\in(U^\times\times D_*)^2:u/d=u'/d'\}
                  \ll_R m^2T^{4/3}\log p .                            \tag{4}
$$
Write $a_c=r_{U^\times}(c,0)$, $d_c=r_{D_*}(c,0)$ and $\mu_c=M_P(c)$. The count is $\sum_c d_c a_c$. Translate the line of slope $c$ through zero by the $m^2$ vectors in $P^2$. At least $m^2/\mu_c$ distinct lines result, each containing at least $a_c$ points of $(U+P)^2$. Applying the third-moment estimate to that grid yields
$$
             \sum_{c:a_c\ge2}\frac{a_c^3}{\mu_c}\ll_R m^2T^4\log p.
$$
Use (2) with $v_c=a_c$ and $e_c=a_c^3/\mu_c$ on slopes with $a_c\ge2,d_c>0$. Both other sums of squares are $O_R(m^2\log p)$. The slopes with $a_c=1$ cost at most $|D_*|^2$. This proves (4).

## Treating the large intersections together

Group the removed intersections by size in dyadic ranges $[h,2h)$ starting at $H$. Fix a nonempty range, let $B_0$ be its union, and put $T=n/h$. There are at most $T$ translates of $X$ covering $B_0$. When the first intersection in this class was removed, **every** intersection of the then remaining columns with a translate of $X$ had size at most $2h$, by the greedy choice. Hence
$$
       \max_z |B_0\cap(z+X)|\le2h,\qquad mT\le mn/H=p^{1/4}\sqrt n\ll\sqrt p .
$$
The set $U=P-B_0$ satisfies the hypothesis of (4) since fixed expansions of $P$ are covered by boundedly many translates of $P$.

Cover the chosen translates of $X$ by $O_R(T)$ translates of $P$, assigning each column once. Split each coordinate of each box of length $N_i$ into intervals of diameter at most $N_i/L^2$, using singletons for short coordinates. This gives $O_R(TL^{2R})$ cells. Discard cells of cardinality below $h/L^{2R+1}$. Their total size is $O_R(n/L)$, costing $O_R(L^{-1/2})$ in normalized operator norm.

For a retained cell $C$ of size $s_C$, two distinct points $b,b'\in C$ have $d=b-b'\in D_*$. Each $0\le i<L$ satisfies
$$
                  |P\mathbin{\triangle}(P+i d)|\ll_R m/L
$$
by bounding the boundary strips of the coordinate box before projection. Put $v=(x-b)/d$. Then
$$
         \chi(x+id-b)\chi(x+id-b')=\chi((v+i)(v+i+1)).
$$
Let $Z(v)=|L^{-1}\sum_{i=0}^{L-1}\chi((v+i)(v+i+1))|$. The complete moment satisfies
$$
                             \sum_v Z(v)^{4k}\ll_k\sqrt p.              \tag{5}
$$
Indeed a tuple of shifts in the expansion has all linear factors of even multiplicity only if every shift occurs evenly. Otherwise the nonempty set of odd shifts would be invariant under addition by one, impossible for a proper subset of the prime field. The paired tuples cost $O_k(pL^{-2k})$ and the rest use the complete character estimate.

Write $G_{bb'}=m^{-1}\sum_{x\in P}\chi(x-b)\chi(x-b')$. For $b\ne b'$ in one cell,
$$
            |G_{bb'}|^2\le |G_{bb'}|\ll_R L^{-1}
               +m^{-1}\sum_{x\in P} Z((x-b)/(b-b')) .
$$
This follows by replacing the sum by its average on $P+id$ with the boundary error above. The fourth power of the cell norm normalized by $\sqrt{m s_C}$ is at most $s_C^{-2}\sum_{b,b'\in C}|G_{bb'}|^2$.

For the union of retained cells the squared operator norm is at most the sum of the squared cell norms, by concatenation. Jensen with weights $s_C/n$, padding to total one by zero, therefore bounds the fourth power of the norm normalized by $\sqrt{mn}$ by a constant times
$$
     \frac{L^{2R}}h+\frac1L+\frac1{mn}\sum_v\nu(v)Z(v),\qquad
     \nu(v)=\sum_C\frac{\#\{x\in P,\ b\ne b'\in C:(x-b)/(b-b')=v\}}{s_C}.
$$
The diagonal costs one per cell before division by $n$. We have $\sum_v\nu(v)\le mn$ and $\nu(0)\le n$. For fixed nonzero $u=x-b$ and $d=b-b'$ the number of triples is at most $2h$, since $b\in B_0\cap(P-u)$ determines the other variables and belongs to a unique cell. Each weight is at most $L^{2R+1}/h$. Thus (4) gives
$$
                 \left(\sum_{v\ne0}\nu(v)^2\right)^{1/2}
                       \ll_R L^{2R+1}mT^{2/3}\sqrt{\log p}.
$$
Jensen at power $2k$ followed by Cauchy and (5) yields
$$
 \frac1{mn}\sum_v\nu(v) Z(v)
 \ll_{R,k} \frac1m+
      \left(\frac{p^{1/4} L^{2R+1}T^{2/3}\sqrt{\log p}}n\right)^{1/(2k)} .
$$
Using $T\le n/H$ bounds the expression inside the power by
$$
                \frac{p^{5/12} L^{2R+1}\sqrt{\log p}}{(mn)^{2/3}} .
$$
As in (3), this saves a power since $-2\sigma/3+(2R+1)\ell<0$. The other terms save powers by the lower bound on $H$. Summing over $O(\log p)$ size classes and adding the remaining columns proves (1).

## Scope and checks

Lean verifies [the two weighted inequalities over intercepts and slopes](../../../ArkLib/Research/ProximityGap/Frontier/PaleyMixedSlopes.lean) and [the underlying pair identity](../../../ArkLib/Research/ProximityGap/Frontier/PaleyAffineCollisions.lean). The [finite check](../../../scripts/probes/probe_paley_mixed_slopes.py) tests the collision inequality, translated lines and mixed ratio count. The external incidence theorem, the amplification and the power saving are written deductions. The estimate uses a bounded-rank progression on one side throughout.
