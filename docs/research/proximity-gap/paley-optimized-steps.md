# Optimizing the two progression steps

For sets $A,B$ of sizes $m,n\ge p^\beta$ and doubling constants at most $K$, put
$$
           s=|A-B|,\qquad s_*=\min_{c\in\mathbb F_p^\times}|A-cB|.
$$
Then the relative Paley operator norm saves a power whenever
$$
                          mn\,s/s_*\ge p^{1/2+\epsilon}.                \tag{1}
$$
All parameters $\beta,\epsilon,K$ are fixed. This is a written extension of the [common-chart product criterion](paley-affine-amplification.md). The placement of the sets is prescribed. We only optimize the ratio of the steps used to replicate the matrix.

For example take $A=[0,H)$ and $B=t+\lambda[0,H)$, where $\lambda\ne0$. Define
$$
 r(\lambda)=\min_{a\equiv\lambda b\bmod p,\ p\nmid b}\max(|a|,|b|)
$$
over integers $a,b$. For $H\le\sqrt p/3$, a sufficient condition for cancellation **at every translation** $t$ is
$$
                      H^2\min(H,r(\lambda))\ge p^{1/2+\epsilon}.       \tag{2}
$$
In particular if $r(\lambda)\ge H$ this reaches $H\ge p^{1/6+\epsilon}$. One example is $\lambda=H$. At the other extreme $\lambda=1$ gives only the quarter-power threshold from (2).

Indeed $s_*\le2H-1$. Integer points $(i,j)\in[0,H)^2$ in each difference fiber satisfy $i-\lambda j=\mathrm{constant}$ modulo $p$. The determinants of two displacement vectors are multiples of $p$ of absolute value at most $2H^2<p$. Thus all points of each fiber lie on one real line. Distinct points are at distance at least $r(\lambda)$ in the maximum norm, so the fiber size is $O(1+H/r(\lambda))$. Hence $s\gg H\min(H,r(\lambda))$. Absorb fixed factors by slightly decreasing $\epsilon$ in (1).

It follows that at $H=\lfloor p^{1/4-\kappa}\rfloor$ for $0<\kappa<1/12$ and sufficiently small $\eta>0$, only $O(p^{4\kappa+2\eta})$ directions can fail a suitable power saving at any translation. All such slopes have $r(\lambda)\ll p^{2\kappa+\eta}$ and are counted by the possible integer pairs.

## A rectangular grid estimate

For two sets $U,V$ of bounded additive doubling and sizes $u,v$, let $E^\times(U,V)$ count equal ratios of nonzero members of $V$ to nonzero members of $U$. Then
$$
              E^\times(U,V)\ll_K uv\log p+u^2v^2/p.                   \tag{3}
$$
In the proof of the [slope bound](paley-affine-amplification.md#tools-and-conventions) use the rectangular grid $U\times V$. If the maximum number on a line of a given nonzero slope belongs to $[b,2b)$, translate a maximizing line by $U\times V$ to obtain at least $uv/(2b)$ distinct lines with at least $b$ incidences in $(U+U)\times(V+V)$. The [point-line estimate](https://arxiv.org/pdf/2609.27023#page=2) bounds the number of such slopes by $O_K(uv/b^2)$ for $b>C_K(1+uv/p)$, since $b^2\le uv$. Sum the squared multiplicities through zero on these dyadic ranges. For the remaining slopes use the first moment at most $uv$ times $O_K(1+uv/p)$.

## Producing the steps

Use the same [progression covers](paley-affine-amplification.md#tools-and-conventions) $P,Q$ of ranks at most $R$ as before. For every $c\ne0$,
$$
 |P-cQ|\le |P-A|\ |A-cB|\ |B-Q|/(mn)\ll_K |A-cB|
$$
by two applications of Ruzsa's triangle inequality and bounded doubling of the covers. The reverse comparison follows by containment.

Choose $c$ minimizing $|P-cQ|$, put $h=|P||Q|/|P-cQ|\asymp_K mn/s_*$ and $W=(P-P)\cap c(Q-Q)$. By aligning a longest coordinate of each progression we see $h\gg_R\min(m,n)^{1/R}$. Indeed for lengths $M,N$ this alignment gives at most $(M+N)|P||Q|/(MN)$ differences. A translate of $cQ$ meets $P$ in at least $h$ points, yielding $|W|\ge h$. Also $|W+W|\ll_R h$ by the injection
$$
                (w,t)\longmapsto (p_t+w,cq_t+w)
$$
for $w\in W+W$ and one fixed representative $p_t-cq_t=t$ for every $t\in P-cQ$. The image lies in bounded expansions of the two boxes.

Let $I=[0,L)$ with $L=\lfloor p^\ell\rfloor$, $\ell=\min(\beta,\epsilon,1/2)/(100(R+1))$. Contract both boxes as in the affine argument. The set of differences between their contracted step sets, the second scaled by $c$, has size at most $|P-cQ|$. Some translated intersection thus has size at least $hL^{-2R}$. Subtract one member and omit zero to obtain
$$
   D\subseteq W^\times,\qquad |D|\gg_R hL^{-2R},\qquad
                 ID\subseteq P-P,\quad ID/c\subseteq Q-Q .
$$

## Averaging only over a single dilation

For $q\ne0$ let $V_q(z)$ be the operator norm of $(\chi(z+i-qj))_{i,j\in I}$ divided by $L$. Uniformly in $q$, for fixed $k\ge1$,
$$
                \sum_z V_q(z)^{4k}\ll_k pL^{1-2k}+\sqrt p .           \tag{4}
$$
Use the [shifted matrix moment](paley-sums-of-translates.md). For completeness, dominate the norm power by the trace of the $2k$th power of the Gram matrix and expand in alternating closed walks of length $4k$. Pairing equal labels $i-qj$, there are $O_k(L^{2k+1})$ walks with every label even. Choose the initial vertex and the next vertex on each first visit to a paired label. On the second visit the current vertex and the label force the next vertex since $q\ne0$. Each such walk costs at most $p$ in the shift sum. For all other walks the [complete character estimate](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean) gives $O_k(\sqrt p)$. Divide by $L^{4k}$.

Set $X=P+P-P$, $Y=Q+Q-Q$, $Z=X-Y$. Then $|Z|\asymp_K s$, $|Z+Z|\ll_K s$ and $\max_z r_{X-Y}(z)\ll_K mn/s$ by (8) of the affine argument. In (9) there use the dependent steps $d,d/c$ for uniform $d\in D$. The short matrix has entries $\chi(d)\chi((x-y)/d+i-j/c)$, so
$$
                 \mathcal D(A,B)^2\ll_K\sum_z \pi(z)V_{1/c}(z)^2
$$
where $\pi$ is the distribution of $(x-y)/d$ for uniform independent $x,y,d$. For each nonzero ratio, each numerator and denominator pair has at most $O_K(mn/s)$ representations. The probability of ratio zero is $O_K(1/s)$. Consequently
$$
 \sum_z\pi(z)^2\ll_K \frac{E^\times(W,Z)}{s^2|D|^2}+\frac1{s^2}
                  \ll_K L^{4R}\left(\frac{\log p}{hs}+\frac1p\right)
$$
by (3) and $h\ll_K s$. With $k=\lceil1/\ell\rceil$, Jensen, Cauchy and (4) give
$$
           \mathcal D(A,B)^{4k}\ll_{K,k}
                  L^{2R}\left(\frac{\sqrt p\log p}{hs}
                                     +\frac1{\sqrt p}\right)^{1/2}.
$$
This saves a fixed power by (1). The [finite probe](../../../scripts/probes/probe_paley_mixed_slopes.py) checks the alternating-walk expansion at length six and the pairing count at every nonzero direction at four primes. The analytical result has no claim of Lean verification.
