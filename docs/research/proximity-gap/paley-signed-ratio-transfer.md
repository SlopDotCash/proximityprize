# A signed five-site obstruction to sparse Paley bias

Fix an odd prime $p$ and arbitrary sets $A,B\subseteq\mathbb F_p$ of sizes $5\le m\le\sqrt p$ and $n\ge1$. Give $A$ fixed signs $w_a\in\{\pm1\}$. Define
$$
 \Delta_w=\frac1{mn}\sum_{t\in B}\left|\sum_{a\in A}w_a\chi(a-t)\right|.
$$
This allows arbitrary weights of modulus at most one on $B$. Maximizing over signs on $A$ suffices for the signed cut norm by convexity. Ordinary discrepancy only needs $w=1$.

Sample an ordered distinct five-tuple $(a,b,c,d,x)$ uniformly from $A$. Send $a,b,c$ to $\infty,0,1$ by
$$
  g(t)=\frac{(t-b)(c-a)}{(t-a)(c-b)},\qquad
  u=g(x),\quad v=g(d),\quad s=w_c w_d\chi((c-b)(d-b)).
$$
Let $P$ denote the joint law of $u$ and $(v,s)$. This distribution uses $A$ and its signs alone. In particular it uses neither the partner $B$ nor any elliptic traces.

**Claim.** Suppose $P$ is at total variation distance at most $\eta$ from a mixture of $k$ product laws $\sum_{i=1}^k \lambda_i P_i(u)Q_i(v,s)$. Then
$$
 n\Delta_w^4\ll 1+\frac{p}{m^2}
  +\sqrt p\left(\frac1m+\eta+
         \frac{\sqrt{kp}\log p\sqrt{\log(2m)}}{m^2}\right)^{1/2}.             \tag{1}
$$
For exact mixtures one may drop the $\log p$ factor. The constants are absolute. For $m,n\le\sqrt p$ with $mn\ge p^{3/4+\epsilon}$, this is a power saving if $k\le p^\epsilon$ and $\eta\le(n^2/p)p^{-\epsilon}$. In particular, at balanced sizes $p^{3/8+\epsilon}\le m=n\le\sqrt p$, any subpower bias forces polynomial complexity at this accuracy. The bound is a single-prime inverse theorem. It does not show that the law admits such a short description for every set.

## Exact signed transfer

Write $Q(a,b,c,x)$ for the complete projective character sum for four finite sites, using finite lifts $(a,1)$ and so on and the lift $(1,0)$ at infinity. For distinct finite sites,
$$
 Q(a,b,c,x)=1+\sum_{t\in\mathbb F_p}\chi((t-a)(t-b)(t-c)(t-x)).
$$
Normalize by $q=Q/(2\sqrt p)$ and put $q=0$ on repeats. Let
$$
   \mu=\mathbb E_{a,b,c,x\in A} w_a w_b w_c w_x q(a,b,c,x)
$$
with independent draws. Hasse gives $|q|\le1$. The [repeated-label calculation](paley-trace-endpoints.md#repeated-labels-and-the-size-threshold), keeping the signs on distinct sites, gives
$$
                     n\Delta_w^4\le2\sqrt p\,\mu+O(1+p/m^2).               \tag{2}
$$
Indeed the complete fourth moment on the column variable majorizes the moment on $B$, and the difference between the affine and projective sums is one on each distinct tuple.

Write $L(t)=\sum_z\chi(z(z-1)(z-t))$ and $\ell=L/(2\sqrt p)$, so $|\ell|\le1$ including the singular parameters. For the distinct five-tuple above, the exact sign identity is
$$
               q(a,b,c,x) q(a,b,d,x)=
             \chi((c-b)(d-b))\,\ell(u)\ell(u/v).                         \tag{3}
$$
Indeed apply the matrix of $g$, taking the second coordinate of a finite lift to $(c-b)(t-a)$. Determinant factors occur to the fourth power and the common sites $a,b,x$ have their lift changes squared. Only the lift changes at $c,d$ survive, giving $\chi((c-a)(d-a))$. The quartics in the new chart are $-L(u)$ and $-\chi(v)L(u/v)$ by scaling by $v$. Finally $\chi((c-a)(d-a)v)=\chi((c-b)(d-b))$ by the formula for $v$. Equivalently this follows by multiplying two instances of the [quartic normalization](paley-cross-ratio-moments.md#the-quartic-sum-in-a-prescribed-chart).

Apply Cauchy–Schwarz in the outer variables $a,b,x$ before averaging in $c$. In the resulting square use a new independent variable $d$. The product is zero unless both quartets are distinct. The case $c=d$ costs at most $1/m$. The all-distinct contribution is the probability of distinctness times $\mathbb E_P s\ell(u)\ell(u/v)$, hence
$$
             \mu^2\le 1/m + \left|\mathbb E_P s\ell(u)\ell(u/v)\right|.     \tag{4}
$$
The signs in (3) matter here. Replacing both $L$ values by their magnitudes would lose the cancellation used below.

## A square-root operator bound

Put $C_{zu}=\chi(z-u)$ on the full affine line. Then $C^*C=pI-J$, where $J$ is the all-ones matrix. For $v\ne0$,
$$
  (C^*\,\operatorname{diag}(\chi)\,C)_{uv}
       =\sum_z\chi(z)\chi(z-u)\chi(z-v)=\chi(v)L(u/v).
$$
The last equality follows by $z=vt$. Thus $(\ell(u/v))_{u,v\ne0}$ has operator norm at most $\sqrt p/2$. In particular
$$
                K_{u,(v,s)}=s\ell(u)\ell(u/v)
$$
has norm at most $\sqrt{p/2}$ by contracting the rows and adjoining negated columns. Each entry has magnitude at most one. The companion Lean module proves the exact dilation, the character transform energy identity given quadratic orthogonality, and the signed pairing estimate for a sum of separable terms.

Writing $F=\|P\|_F$ for the Frobenius norm of the probability array, one has
$$
                      F^2\ll \log(2m)/m^4.                                \tag{5}
$$
Forgetting $s$ only increases this squared norm. The sum of squares of the multiplicities of $(u,v)$ is exactly the fifth falling moment of the rich projectivity counts. The [five-site estimate](paley-five-site-gap.md) bounds it by $O(m^6\log(2m))$, and the normalizing divisor is $(m)_5^2\gg m^{10}$. The same bound holds for subsets of the array and for entries contracted by scalar weights of magnitude at most one.

Consequently, even for arbitrary real rank $k$ tests $R$ with $\|R\|_F\le F$,
$$
                  |\langle R,K\rangle|\le \sqrt{kp/2}\,F.                 \tag{6}
$$
This follows by singular value decomposition and Cauchy–Schwarz. In particular $|\langle P,K\rangle|$ obeys (6) with $k$ the ordinary real rank of $P$. If $\Delta_w^4 n$ dominates the error in (2) by a sufficiently large absolute factor and $\Delta_w^8 n^2\gg p/m$ with a sufficiently large implied constant, the squared ratio of the nuclear norm of $P$ to $F$ is at least
$$
                \gg \frac{(mn)^4\Delta_w^{16}}{p^3\log(2m)} .             \tag{7}
$$
This uses (4), $\|K\|_{\rm op}\le\sqrt{p/2}$ and (5). One may replace $P$ here by the signed matrix $P(u,v,+1)-P(u,v,-1)$ and use its own Frobenius norm, since that norm likewise satisfies (5).

## Stability for approximations in total variation

Let $R=\sum_i R_i$ be the approximating mixture, with $R_i=\lambda_i P_i\otimes Q_i$. Total variation is half the entrywise sum of absolute differences. Merely bounding $\|R\|_F$ by $F+2\eta$ would magnify the error by $\sqrt{kp}$. The following trimming avoids that loss.

Partition each probability vector $P_i,Q_i$ into dyadic ranges between $p^{-4}$ and one and discard smaller entries. These discards cost at most $3p^{-3}$ in mass after weighting. The remaining entries form $O(k\log^2 p)$ nonnegative rank-one blocks $D$, each with its positive entries comparable within a factor four. Let $\mathcal B=\{R>2P\}$. We have $\sum_{\mathcal B}R\le2\sum_{\mathcal B}(R-P)\le2\eta$. Discard every block having more than half its mass on $\mathcal B$. This costs at most $4\eta$. For every retained block,
$$
                \|D\|_F^2\le8\sum_{(u,v,s)\notin\mathcal B}D(u,v,s)^2.
$$
Indeed at least half the mass is on good entries and each positive entry there is at least a quarter of the maximum. Summing over blocks and using nonnegativity gives $\sum_D\|D\|_F^2\le32F^2$. Each rank-one pairing costs at most $\sqrt{p/2}\|D\|_F$. Apply Cauchy to the block sum and use $|K|\le1$ for the discarded mass and original approximation error. This gives
$$
             |\langle P,K\rangle|\ll \eta+p^{-3}+\sqrt{kp}\log p\,F .
$$
Equations (2), (4) and (5) prove (1). For the stated range $m\ge p^{1/4+\epsilon}$, $n\ge p^{1/4+\epsilon}$ and $mn^2\ge p^{1+2\epsilon}$. After squaring the main term in (1) and dividing by $n^2$, the rank term is at most $p^{3/2+\epsilon/2}(mn)^{-2}\log p\sqrt{\log(2m)}$, which saves a fixed power.

## Formal scope

[PaleySignedRatioIdentity](../../../ArkLib/Research/ProximityGap/Frontier/PaleySignedRatioIdentity.lean)
checks the normalization and the surviving sign.
[PaleySignedRatioTransfer](../../../ArkLib/Research/ProximityGap/Frontier/PaleySignedRatioTransfer.lean)
checks the kernel factorization, the transform estimate under shift
orthogonality and the sum over rank-one terms. The distributional
estimates and the approximation argument remain written.
