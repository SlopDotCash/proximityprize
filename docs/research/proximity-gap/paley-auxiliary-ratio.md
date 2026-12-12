# Four-cycle signs after introducing a fifth site

This is the two-sided counterpart of the [one-sided signed ratio test](paley-signed-ratio-transfer.md). The law to be approximated now depends on both sets, with no sign attached. We give a single-prime rank obstruction including polynomial sizes below $p^{1/4}$. We do not establish low rank for arbitrary inputs.

Fix disjoint $N$-sets $A,B$ in the projective line over an odd prime field with $5\le N\le\sqrt p/2$. Write $\Delta$ for the maximum normalized signed determinant-character sum on $A\times B$. Choose $a,c\in A$ and $b,d\in B$ uniformly without replacement on each side, then a fifth site $e$ from a prescribed set $S$ of size $M\ge N$, excluding those four. Normalize $a,b,e$ to $\infty,0,1$ by $g$ and let $P$ be the joint probability matrix of
$$
                            u=g(c),\qquad v=g(d).
$$
Each ratio is defined without using any character. We allow $S$ to be an arbitrary auxiliary grid, including $A$ or the whole projective line.

For any $S$ define
$$
              D_1=\frac1{N\sqrt M}.
$$
When $N\le M\le\sqrt p$ also define
$$
             D_2=\sqrt{\log(2M)}
                 \left(N^{-8/5}M^{-2/5}+N^{-1}M^{-1}\right).
$$
Write $D$ for the least available bound. Then
$$
 \Delta^4\ll N^{-1}+\sqrt{p\,\operatorname{rank}_{\mathbb R} P}\,D.       \tag{1}
$$
If $P$ is within total variation $\eta$ of a mixture of $k$ product distributions then
$$
 \Delta^4\ll N^{-1}+\eta+\sqrt{pk}\log p\, D .                            \tag{2}
$$
For $\eta=0$ one may remove the logarithm multiplying $D$.

* With $S=A$ this is a power saving for $N\ge p^{1/4+\epsilon}$, $k\le p^{\epsilon}$, $\eta\le p^{-\epsilon}$.
* With $M=\lfloor\sqrt p\rfloor$ it is a power saving for $N\ge p^{3/16+\epsilon}$ under the same assumptions.
* With $S$ the entire projective line we get the necessary rank $\gg N^2\Delta^8$ whenever $\Delta^4$ dominates $2/N$ by a fixed factor. Likewise $k\gg N^2\Delta^8/\log^2 p$ for $\eta$ sufficiently small compared to $\Delta^4$. This applies to every polynomial size. For very sparse inputs the sparse support of the underlying ratio distribution can already force substantial rank independently of the signs.

## Proof

By Cauchy twice, $\Delta^4$ is at most the average four-cycle sign over $a,c,b,d$ sampled with replacement. Repeats cost at most $2/N$. The sign is unchanged by a common projectivity and changes of lifts since every site occurs twice. On the normalized cycle the sign is exactly
$$
                  K(u,v)=\chi(u)\chi(u-v)=\chi(1-v/u).
$$
This is independent of the fifth site used for normalization. We have
$$
           \Delta^4\le2/N+|\langle P,K\rangle|,\qquad
           \|K\|_{\rm op}\le\sqrt p
$$
by quadratic shift orthogonality. Hence (1) and (2) follow by singular value decomposition and the dyadic block trimming argument in the linked note once $\|P\|_F\ll D$.

For $D_1$ write $r=v/u$. This depends only on the first four sites. Its collision probability is $O(1/N^2)$ by the [fourth falling moment](paley-rich-projectivities.md) on $A\cup B$, because two quadruples have equal $r$ exactly when a projectivity matches them. To apply the affine grid estimate we first move the union off infinity. Given the first four sites, varying $e$ makes $u$ vary injectively. Indeed any fixed chart taking $a,b$ to $\infty,0$ is rescaled by the reciprocal of the image of $e$. Thus at fixed $r$ every conditional atom of $u$ is at most $1/(M-4)$. The change $(u,v)\leftrightarrow(u,r)$ gives the first estimate on the Frobenius norm. With $S$ the entire line, one may instead choose a uniformly random nonzero scaling of the chart without excluding the images $u=1$ or $v=1$. The same proof then gives exactly $\|P\|_F^2=\sum_r\Pr(r)^2/(p-1)$, and in this variant the rank is precisely the number of nonzero multiplicative Fourier coefficients of the ratio law. Indeed $P(u,v)=\Pr(r=v/u)/(p-1)$ is a convolution matrix on $\mathbb F_p^\times$.

For $D_2$ count pairs of ordered five-tuples with the same $(u,v)$. Such tuples are matched by exactly one projectivity $T$. Put $j_T=|T(A\cup B)\cap(A\cup B)|$ and $l_T=|T(S)\cap S|$. The number of matches is at most $\sum_T(j_T)_4 l_T$. The part with $l_T<5$ costs $O(N^6)$ by the fourth falling moment. On the part with $l_T\ge5$ use Hölder directly with $j_T\ge4$, giving
$$
 \sum_{l_T\ge5}(j_T)_4l_T
 \ll \left(\sum_{j_T\ge4}j_T^5\right)^{4/5}
     \left(\sum_{l_T\ge5}l_T^5\right)^{1/5}
 \ll N^{24/5}M^{6/5}\log(2M).
$$
Here $j_T=4$ is covered by the fourth falling moment, and above four use the [fifth falling moment](paley-five-site-gap.md) on the two grids separately. Each grid can be moved off infinity independently since these are sums over the entire group. Every ordered five-tuple has probability $O(1/(N^4M))$, so the collision probability is $O(D_2^2)$, as claimed.
