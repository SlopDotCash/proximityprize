# Affine amplification of Paley matrices

## Results

For $A,B\subseteq\mathbb F_p$ of sizes $m,n$ let
$$
       \mathcal D(A,B)=
         \frac{\|(\chi(x-y))_{x\in A,y\in B}\|_{2\to2}}{\sqrt{mn}},
        \qquad E_+(B)=\sum_z r_{B-B}(z)^2 ,
$$
where $\chi$ is the quadratic character at an odd prime, $\chi(0)=0$, and $r$ counts ordered representations. Thus $\mathcal D$ bounds the relative discrepancy with arbitrary real or complex vertex weights of magnitude at most one. Say a set $A$ has bounded doubling if $|A+A|\le K|A|$ for fixed $K$.

Fix $\beta,\epsilon>0$ and let $m,n\ge p^\beta$. Each row below gives a **written** bound $\mathcal D(A,B)\ll p^{-\delta}$ for some $\delta>0$ depending only on $K,\beta,\epsilon$.

| Structure | Sufficient condition |
|---|---|
| $A$ has bounded doubling, $B$ arbitrary | $m^2 n^4\ge p^{1+\epsilon}E_+(B)$ |
| $A$ has bounded doubling, $B$ arbitrary | $m,n\ge p^{1/3-\kappa(K)}$ for a fixed $\kappa(K)>0$ specified below |
| Both sets have bounded doubling in a common chart | $mn\ge p^{1/2+\epsilon}$ |
| Both sets are projective images of arithmetic progressions, possibly in different charts | $mn\ge p^{1/2+\epsilon}$ |
| Both sets have bounded doubling in different projective charts | $\max(m^2 n^{77/50},n^2m^{77/50})\ge p^{1+\epsilon}$ |

The first row includes $m^2n\ge p^{1+\epsilon}$ since $E_+(B)\le n^3$. For $E_+(B)=n^{2+o(1)}$ it needs only $mn\ge p^{1/2+\epsilon}$ with a slightly smaller margin in the criterion. The second row passes strictly below the balanced cube-root threshold even for a partner with large energy. The common-chart result gives the balanced quarter-power threshold with an arbitrary fixed positive margin.

A common projective coordinate change preserves the normalized norm for the projective determinant kernel because it changes only vertex signs and a global sign. In applying the criteria one can omit a pole on either side at cost $O(m^{-1/2}+n^{-1/2})$ by the Frobenius bound. For the first row measure the energy in the chart where $A$ has bounded doubling. Charts with the same point at infinity differ by an affine map, preserving the doubling constant.

For context, [Schoen and Shkredov, Theorems 2–3](https://arxiv.org/pdf/2004.01885#page=2) discuss the earlier cube-root regime and asymmetric hypotheses. [Illarionov and Oganisyan](https://arxiv.org/abs/2612.16339) study double sums over intervals. Our argument uses the [prime-field point-line bound of Lewko, Theorem 1](https://arxiv.org/pdf/2609.27023#page=2). The last row additionally uses a point-curve estimate and a theorem on additive energy. We make no priority claim.

Two follow-ups give stronger ranges. The [mixed slope estimate](paley-mixed-slopes.md) reaches $mn\ge p^{5/8+\epsilon}$ with one bounded-doubling side. The [optimized step ratio](paley-optimized-steps.md) strengthens the product criterion in a common chart when the prescribed difference set is larger than the smallest one obtainable by dilation.

## Why count ordered image pairs?

Reducing to [folded lists](paley-folded-list.md) keeps all the scalar rows, but it leaves open how often many of their signs can be biased simultaneously. The [surface estimate](paley-projective-surfaces.md) addresses this for families of relative placements. For a progression we can generate many placements **from one weighted rectangle**. A step $d$ converts $x+di-y$ into $d(i-(y-x)/d)$. Under the change of variables a long row set becomes a short interval, and each partner label visits many new positions.

Counting the placements without multiplicity misses a useful feature. Two distinct labels determine an affine map, while one label leaves a free slope. We retain the number of visits to every **ordered pair of distinct labels** and charge their square sum against a complete Gram moment. If both sets have bounded doubling, a large difference set spreads the relative placements. A small difference set yields many shared steps and the two short intervals can be treated by one convolution.

## Tools and conventions

By [Green and Ruzsa, Theorem 1.1](https://arxiv.org/pdf/math/0505198#page=2), a set of bounded doubling is contained in a proper generalized arithmetic progression $P$ of rank at most $R=R(K)$ and size $O_K(m)$. A nontrivial subgroup in a coset progression gives the whole prime field, which can be represented as an interval. Enlarging to such a progression costs at most a constant in the normalized norm. We take $R\ge1$. Fixed sums and differences of a progression are covered by boundedly many translates of it, by covering the corresponding integer boxes. In particular they have bounded doubling.

We can tile a proper progression into proper subprogressions of sizes comparable with any requested $M$ between one and its size, with constants depending only on $R$. Retain whole coordinate lengths until the next factor would overshoot $M$, split that coordinate into intervals of comparable lengths near the needed factor and fix all subsequent coordinates. If every block matrix has norm at most $\rho\sqrt{m_i n_j}$ for row and column block sizes $m_i,n_j$, Cauchy on the block vector norms bounds the full normalized norm by $\rho$. This justifies subdivision in both directions. In product conditions $mn\ge p^{1/2+\epsilon}$ we may cap each length at order $\sqrt p$ with a smaller fixed margin since both original sizes are polynomial.

For $C\subseteq\mathbb F_p$ write
$$
 r_C(c,t)=\#\{b\in C:cb+t\in C\},\quad M_C(c)=\max_t r_C(c,t),
 \quad E_\times^*(C)=\sum_{c\ne0}r_{C\setminus\{0\}}(c,0)^2.
$$
All slope sums below are over $c\ne0$. We use three incidence consequences.

1. For $|C|=u$ with bounded doubling, the number of slopes with $s\le M_C(c)<2s$ is $O_K(u^2/s^2)$ when $s>C_K(1+u^2/p)$. Translate one such rich line per slope by $C^2$. At most $2s$ translations give the same intercept, so each slope contributes at least $u^2/(2s)$ lines with at least $s$ incidences in $(C+C)^2$. The point-line bound $I\ll (NL)^{2/3}+N+L+NL/p$ for $N$ points and $L$ lines gives $O_K(u^4/s^3+u^2/s)$ rich lines. Division gives the assertion since $s\le u$.
2. Thus $E_\times^*(C)\ll_K u^2(1+u^2/p)\log p$. For small multiplicities use the first moment at intercept zero and for larger ones sum the preceding estimate dyadically. Also $\sum_{c:M_C(c)>C_K(1+u^2/p)}M_C(c)^2\ll_K u^2\log p$.
3. For any $C$ with $u\ll\sqrt p$,
   $$
      \sum_{c,t:\ r_C(c,t)\ge2}r_C(c,t)^3\ll u^4\log p .               \tag{1}
   $$
   Use the rich-line bound directly on $C^2$ for large dyadic multiplicities. For bounded multiplicities at least two use $\sum_{c,t}r_C(c,t)(r_C(c,t)-1)\le u^4$ by uniqueness of an affine map on two distinct inputs.

Take $I=[0,L)$ with $L=\lfloor p^\ell\rfloor$ for small fixed $\ell>0$, and an integer $k=\lceil1/\ell\rceil$. For $P=a_0+\sum_{i=1}^R[0,N_i)v_i$ put
$$
 D_0=\left\{\sum_i a_i v_i:0\le a_i\le\lfloor(N_i-1)/L\rfloor\right\}.
$$
Then $|D_0|\ge |P|L^{-R}$, $ID_0\subseteq P-P$ and $D_0$ is a proper progression. We always choose $\ell$ small enough that the contracted size grows polynomially. Deleting zero leaves a set $D$ with $|D|\gg_R |P|L^{-R}$.

Put $K(z,w)=L^{-1}\sum_{i\in I}\chi(i-z)\chi(i-w)$. The [complete tuple bound](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean) gives
$$
                         \sum_{z,w}|K(z,w)|^{4k}\ll_k p.               \tag{2}
$$
Indeed, expand over $4k$ uniform independent sites and take the expected square of the complete sum. All-even tuples cost $O_k(p^2L^{-2k})$. All others cost $O_k(p)$. For $|Z|\le n$ the squared Frobenius norm of the restricted Gram matrix dominates its largest eigenvalue squared. Raising to the $k$th power and using the power mean inequality with zero padding gives
$$
      \left(\frac{\|P_{I,Z}\|_{2\to2}}{\sqrt{Ln}}\right)^{4k}
        \le \frac1{n^2}\sum_{z,w\in Z}|K(z,w)|^{2k},                  \tag{3}
$$
where $P_{I,Z}$ denotes the matrix of quadratic characters of differences.

## One set with bounded doubling

Use $P$ containing $A$, with $D,I$ as above. Put $X=P+P-P$, so $A-DI\subseteq X$ and $|X|\asymp_K m$. For $x\in X,d\in D$ put $Z_{x,d}=(B-x)/d$. The basic amplification is
$$
    \mathcal D(A,B)^2
          \le\frac{|X|}{m}\mathbb E_{x,d}\mathcal D(I,Z_{x,d})^2.        \tag{4}
$$
For each $d$ extend the row vector by zero off $A$ and write each $a$ as $x+di$ in $L$ ways. The corresponding template block has entries $\chi(d)\chi(i-(y-x)/d)$. For unit input vectors the sum of squared norms of the repeated row vectors over $x$ equals $L$. Cauchy over $x$ bounds the original norm squared by $L^{-1}\sum_x\|P_{I,Z_{x,d}}\|_{2\to2}^2$. Average over $d$ to get (4). If $B$ is replaced by a subset, the same proof holds with the original $n$ retained in both normalizations.

Define $\lambda(z,w)$ to be the number of copies $Z_{x,d}$ containing both labels. Write $\Gamma=\sum_{z,w}\lambda(z,w)^2$ and $\Gamma_*$ for the same sum over $z\ne w$. Jensen, (3), Cauchy over $z,w$ and (2) give
$$
  \mathcal D(A,B)^{4k}
    \ll_{K,k}\frac{\sqrt{p\Gamma}}{|X||D|n^2}.
$$
Alternatively one can bound the diagonal separately, giving
$$
  \mathcal D(A,B)^{4k}
    \ll_{K,k}\frac1n+\frac{\sqrt{p\Gamma_*}}{|X||D|n^2}.               \tag{5}
$$

Write $d_c=r_D(c,0)$. Counting a pair of labels in two copies in the other order gives
$$
 \begin{aligned}
   \Gamma   &=\sum_{c,t}d_c r_X(c,t)r_B(c,t)^2,\\
   \Gamma_* &=\sum_{c,t}d_c r_X(c,t)r_B(c,t)(r_B(c,t)-1).              \tag{6}
 \end{aligned}
$$
Indeed a label in both copies corresponds to $b=x+dz$, $b'=x'+d'z$ with $b=cb'+t$, $c=d/d'$, $t=x-cx'$. The number of ordered distinct common labels is the falling factorial of this overlap. The choices of the two steps and the two centers contribute the first two factors.

### The energy criterion

For each $c$, $\sum_t r_B(c,t)^2\le E_+(B)$ by Cauchy between the difference counts at $u$ and $cu$. Also
$$
                \sum_c d_c M_X(c)\ll_K m^2(1+m^2/p)\log p.
$$
For low $M_X(c)$ use $\sum_c d_c=|D|^2$. For the other slopes apply Cauchy, bounding $\sum d_c^2$ by $E_\times^*(P-P)$ and using the second incidence consequence for the remaining sum of squares. The first formula of (6) therefore yields
$$
        \mathcal D(A,B)^{8k}\ll_{K,k}
          L^{2R}\log p\left(\frac p{m^2}+1\right)\frac{E_+(B)}{n^4}.    \tag{7}
$$
When $m^2n^4\ge p^{1+\epsilon}E_+(B)$, choose $2R\ell<\min(\epsilon,\beta)/2$. Both terms save a fixed power, since $E_+(B)\le n^3$.

## Two sets with bounded doubling in a common chart

Enlarge to proper progressions $P,Q$ of sizes now denoted $m,n$. By the tiling observation assume $m,n\ll\sqrt p$ and $mn\ge p^{1/2+\rho}$, $m,n\ge p^\rho$ for some fixed $\rho>0$. Put
$$
 X=P+P-P,\quad Y=Q+Q-Q,\quad s=|P-Q|,\qquad w=mn/s.
$$
The covering observation gives $|X-Y|\ll_R s$ and the same upper bound for its doubling set, since it is covered by boundedly many translates of $P-Q$. Furthermore,
$$
                     \max_z r_{Y-X}(z)\ll_R w.                        \tag{8}
$$
For each $t\in P-Q$ fix $p_t-q_t=t$. At a fixed difference $y-x=z$, the map $(x,y,t)\mapsto(x+p_t,y+q_t)$ is injective since the difference recovers $t$. There are $O_R(mn)$ outputs. Use $\ell=\rho/(100(R+1))$ and the contracted boxes $D_0,E_0$ of the two progressions.

**Large difference set, $s\ge\sqrt p$.** Take independent nonzero steps $d\in D=D_0\setminus\{0\}$ and $e\in E=E_0\setminus\{0\}$. For uniform $x,y,d,e$ let $\pi$ be the distribution of the affine map
$$
                  T(j)=b+cj,\quad b=(y-x)/d,\quad c=e/d.
$$
The two-sided analogue of (4) is
$$
   \mathcal D(P,Q)^2\le \frac{|X||Y|}{mn}
                     \sum_T\pi(T)\mathcal D(I,T(I))^2.               \tag{9}
$$
In fact $x+di,y+ej$ represent each original pair $L^2$ times. For fixed steps the squared norms of the row and column block vectors sum separately to $L$ for unit input vectors. Apply Cauchy over block pairs. This argument also works with dependent steps.

Let $u_c=|\{d\in D:cd\in E\}|$. The multiplicity $W(c,b)=\sum_{d\in D:\,cd\in E}r_{Y-X}(db)$ is $O_R(wu_c)$ and sums over $b$ to $|X||Y|u_c$. Also $\sum_c u_c^2\le\sqrt{E_\times^*(D)E_\times^*(E)}\ll_R mn\log p$ by the incidence consequences for the containing boxes. Hence
$$
              \sum_T\pi(T)^2\ll_R\frac{L^{4R}\log p}{s mn}.            \tag{10}
$$

To use (3), put $F(T)=L^{-2}\sum_{i\ne j\in I}|K(T(i),T(j))|^{2k}$, with the sum over ordered distinct indices. Then $\mathcal D(I,T(I))^{4k}\le L^{-1}+F(T)$. By Cauchy within the sum for $F$ and sharp two-transitivity of the affine group,
$$
 \sum_T F(T)^2\le L^{-2}\sum_{i\ne j\in I}\sum_T |K(T(i),T(j))|^{4k}
                 \ll_k p
$$
by (2). Jensen in (9) and Cauchy with (10) now give
$$
        \mathcal D(P,Q)^{4k}\ll_{R,k} L^{-1}+
                       \left(\frac{pL^{4R}\log p}{s mn}\right)^{1/2}.
$$
Since $s mn\ge p^{1+\rho}$ this suffices.

**Small difference set, $s<\sqrt p$.** Here $w>p^\rho$. There is a translate of $E_0$ meeting $D_0$ in $\gg_R w L^{-2R}$ sites by averaging over $D_0-E_0$, of size at most $s$. Subtract one point from that intersection and discard zero to obtain a common step set $D$ with $|D|\gg_R wL^{-2R}$ and
$$
            ID\subseteq H=(P-P)\cap(Q-Q).
$$
The same injection as in (8) with $x=y\in H+H$ gives $|H+H|\ll_R w$, and a largest intersection of $P$ with a translate of $Q$ has at least $w$ points. Subtracting one point shows $|H|\ge w$. Thus $H$ has bounded doubling, and
$$
       E_\times^*(D)\ll_R w^2\log p,\qquad
       E_\times^*(X-Y)\ll_R s^2\log p .
$$

Use the same $d$ on both sides in (9). Write $\nu(t)$ for the number of triples $x,y,d$ giving $t=(x-y)/d$. By (8), Cauchy on the ratio counts and a separate count at zero,
$$
 \sum_t\nu(t)^2\ll_R w^2\sqrt{E_\times^*(X-Y)E_\times^*(D)}
                          +w^2|D|^2
                   \ll_R w^2 mn\log p .
$$
Here $|D|\ll_R w$ and $w^2\le mn$. The normalized norm of a block with entries $\chi(t+i-j)$ is bounded by
$$
 Z(t)=L^{-1}\max_{0\le h<2L-1}
      \left|\sum_{v=1-L}^{L-1}\chi(t+v)e^{2\pi i hv/(2L-1)}\right|.
$$
Indeed the block is a compression of the cyclic convolution matrix of length $2L-1$, diagonalized by its Fourier basis. Expansion at each frequency and summation over the frequencies give
$$
                \sum_t Z(t)^{4k}\ll_k L(p L^{-2k}+\sqrt p).
$$
All-even tuples contribute the first term and the complete tuple bound gives the second, since the coefficients have modulus one. Raise (9) to power $k$ and use Cauchy on the $t$ sum. This gives
$$
     \mathcal D(P,Q)^{2k}\ll_{R,k}
        \frac{p^{1/4}L^{2R+1/2}\sqrt{\log p}}{\sqrt{mn}},
$$
which saves a fixed power by the choice of $\ell$.

## One bounded-doubling set below the cube-root threshold

Take $\rho_0=1/12$, $\ell_0=\rho_0/(100(R+1))$, $k_0=\lceil1/\ell_0\rceil$ and $d_0=1/(100k_0)$. Set
$$
          \eta=d_0/4,\quad \kappa=\eta/100,\quad
          M=\lfloor p^{1/3-\kappa}\rfloor .
$$
Tile the progression covering $A$ into proper boxes $P$ of size comparable with $M$ and partition $B$ into sets of comparable size at most $M$. It suffices to bound each block relative to $M$, including any further subsets of its columns. In what follows $B$ denotes such a block. Write $X=P+P-P$.

**Remove concentrations.** The small-difference proof applies to $P$ and $P+z$ for every $z$ because $|P-P-z|\ll_R M$. With the parameters $\rho_0,\ell_0,k_0$ the exponent before taking the $2k_0$th root is at most $-\rho_0/2+(2R+1/2)\ell_0$ up to logarithmic factors. Thus the operator norm is $O_R(Mp^{-d_0})$. The same estimate holds for any subset of columns of $X+z$, since $X$ is covered by boundedly many translates of $P$.

While some translate of $X$ contains at least $Mp^{-\eta}$ remaining columns, remove the whole intersection. There are at most $p^\eta$ removals. Their total norm is $O_R(Mp^{-d_0+\eta})$ even by the triangle inequality. The remaining set $B'$ satisfies $q=\max_z|B'\cap(X+z)|\le Mp^{-\eta}$.

**Estimate the remaining pair count.** Use a fresh $\ell=\eta/(100(R+1))$, $k=\lceil1/\ell\rceil$ and the corresponding $D$. We claim
$$
                   \Gamma_*\ll_R M^5p^{-\eta/2}\log p.                 \tag{11}
$$
For each $c$, the equality of intercepts $x-b=c(x'-b')$ shows
$$
                     \sum_t r_X(c,t)r_{B'}(c,t)\ll_R M^2 q.
$$
For each $x',b'$ there are at most $q$ choices of $x,b$. Replacing $r_{B'}$ by its falling factorial costs at most $M$. Since $\sum_c d_c^2\ll_R M^2\log p$, slopes with $d_c>Mp^{-\eta/2}$ have total $d_c$ at most $O_R(Mp^{\eta/2}\log p)$. Their contribution in (6) satisfies (11).

For the other slopes pull out $Mp^{-\eta/2}$. The sum of $r_X r_{B'}(r_{B'}-1)$ over $c,t$ is $O_R(M^4\log p)$. For $r_X,r_{B'}\ge2$ apply Hölder with exponents $3,3/2$ and (1) on both sets. For $r_X=1$ use the bound $M^4$ for the sum of the falling factorial alone. This proves (11).

Finally $|X||D|\gg_R M^2L^{-R}$. Substituting (11) into (5) with normalization $M$ on the columns bounds the $4k$th power of the normalized norm for $B'$ by
$$
        O_{R,k}\left(M^{-1}
          +p^{3\kappa/2-\eta/4+R\ell}\sqrt{\log p}\right).
$$
The exponent is strictly negative. Combining the removed and remaining columns proves the claim with an arbitrary partner.

## Different projective charts

After putting the first set in its additive chart, the second is, up to an affine change, $Y=1/B$ with $B$ of bounded doubling and zero removed. Apply (7) to $Y$. We only need an energy bound for this partner. We may cap its size at order $\sqrt p$ by tiling the containing progression, as above. In fact if either original size exceeds $\sqrt p$ and both have bounded doubling, the first criterion already works by taking the larger one in its additive chart.

### Reciprocal progressions

For $Y=\{(s+i)^{-1}:1\le i\le n,\ s+i\ne0\}$, each sum $t\ne0$ has $n^{o(1)}$ representations provided $n\le c p^{1/3}$ for a sufficiently small absolute $c$. Indeed
$$
                ij+(s-t^{-1})(i+j)+s^2-2st^{-1}=0
                       \quad\text{in }\mathbb F_p.
$$
The integer points $(i+j,ij)$ are collinear modulo $p$. Every three-point determinant has size $O(n^3)<p$, so they are collinear over the rationals. A single point gives at most two representations. Otherwise a line through two distinct points gives $aij+b(i+j)+d=0$ with integer coefficients $O(n^3)$ and $0<|a|\le2n$ since distinct points have distinct sums modulo $p$. Reduction gives the same line, so $b^2-ad\ne0$ by the nonzero modular value $a^2/t^2$. The integer factorization
$$
                      (ai+b)(aj+b)=b^2-ad
$$
and the divisor bound prove the assertion. The zero sum contributes at most $n^2$ to the energy. Thus $E_+(Y)\le n^{2+o(1)}$.

Use the shorter progression as the reciprocal partner when the two points at infinity differ. If its length exceeds $cp^{1/3}$ subdivide it into comparable intervals of order $cp^{1/3}$. Each block still has product of sizes at least $p^{1/2+\epsilon'}$ for some $\epsilon'>0$. This proves the progression result by (7). Coincident points at infinity use the common-chart argument.

### Reciprocal sets of bounded doubling

For any set $V$ of size $v>0$ put $\Omega_r=\{x:r_{Y+V}(x)\ge r\}$. Each representation $x=b^{-1}+z$ with $b\in B,z\in V$ produces, for every $u\in B$, the incidence of $(b+u,x)$ with
$$
                              (t-u)(x-z)=1.
$$
These incidences determine their generating data. There are at most $Kn|\Omega_r|$ points and $nv$ distinct curves. By [Le Quang-Ham, Theorem 1.2](https://arxiv.org/pdf/2609.33327#page=3), for $r>C_K(1+nv/p)$,
$$
                    |\Omega_r|\ll_K nv^2/r^3+v/r .
$$
Indeed the incidence lower bound is $rn|\Omega_r|$, so the term linear in the point count and the characteristic term can both be absorbed. Since $r^2\le nv$ whenever $\Omega_r$ is nonempty, dyadic summation and the first moment at low multiplicities give
$$
              \sum_x r_{Y+V}(x)^3\ll_K nv^2\log p,
$$
using $(1+nv/p)^2\ll v$ for $n\ll\sqrt p$, $v\le p$. This is control $O_K(n^{-1}\log p)$ in [Bloom, Definition 1 and Theorem 1](https://arxiv.org/pdf/2501.09470#page=2). His energy estimate gives $E_+(Y)\ll_{K,\tau}n^{123/50+\tau}$ for any $\tau>0$. Take $\tau$ smaller than the available margin in (7) and transpose if necessary. This proves the final row.

## Checks and boundary

Lean verifies [the exchange of the pair counts and the relative affine overlap formula](../../../ArkLib/Research/ProximityGap/Frontier/PaleyAffineCollisions.lean). The [finite verifier](../../../scripts/probes/probe_paley_affine_collisions.py) checks the two replication identities with weights, the complete and off-diagonal versions of (6), the independent-step multiplicities and the pair orbit. It includes every three-element partner at primes 5, 7, 11 and 13. The estimates, analytic deductions and applications of external results are written proofs.

For an unrestricted $A$ one can still choose shifts and a short interval in (4), but $|A-DI|/|A|$ may consume the entire saving. The proof needs a dense supply of steps and a small enlargement on at least one side. No such supply is established for arbitrary small sets.
