# All projective maps and simultaneous affine changes at a pole

Let $p$ be an odd prime, $X,Y\subseteq\mathbb P^1(\mathbb F_p)$ of sizes $m,n\ge p^\beta$ for fixed $0<\beta\le1$. Use fixed homogeneous lifts and write $P(x,z)=\chi([\widetilde x,\widetilde z])$. Let $H$ be any fixed complex matrix on $X\times Y$ with $|H|\le1$, independent of the map. Put $N=\max(m,n)$ and
$$
                 R_H(T)=\frac{\|(H(x,y)P(x,T(y)))_{x,y}\|_{\rm op}}{\sqrt{mn}}.
$$
The signed discrepancy with freely chosen bounded vertex weights is at most this quantity.

**Written theorem.** For every fixed $\xi>0$ there is $a>0$ depending only on $\beta,\xi$ such that for all sufficiently large $p$,
$$
 \begin{aligned}
 \#\{T\in{\rm PGL}_2:R_1(T)\ge p^{-a}\}&\le p^{3/2+\xi}/N^2,\\
 \#\{T\in{\rm PGL}_2:R_H(T)\ge p^{-a}\}&\le p^\xi\max(1,p^{3/2}/N^2).
 \end{aligned}                                                        \tag{1}
$$
Here $R_1$ uses the all-ones mask. In the second bound the maximum with one is necessary for general masks. In fact for $N\ge p^{1/2+\epsilon}$ the unmasked exceptional set is empty and the masked count is $\le p^\xi$ after choosing $a$ also depending on $\epsilon$.

Consequently, if $N\ge p^{1/4+\epsilon}$ for fixed $\epsilon>0$, then outside $O(p^{1-\kappa})$ poles **all nonidentity affine changes simultaneously** give a signed power saving after common inversion, for some $\kappa>0$. This includes all multipliers and shifts, with arbitrary vertex weights chosen after all parameters. The [previous all-map estimate](paley-masked-surface.md) had only one power of $N$ in the denominator. The new count uses the [rich-projectivity estimate](paley-rich-projectivities.md) on arbitrary input-output pairs. It does not need a surface incidence theorem.

## A rich-map bound with thinning

Consider $L$ projective input-output pairs. For $Q=p^b$, $0<b<\min(\beta,1)/10$, suppose $L\ll n\sqrt p\,Q$. The number of maps meeting at least $n/Q$ pairs is
$$
                   \ll Q^5 L^3/n^5+QL/n+Q^5 L^5/(p^2 n^5).             \tag{2}
$$
At most two hits per map have an infinite coordinate. Remove those points and work at threshold $n/(2Q)$. For at most $p$ points the cited theorem and its large-occupancy extension give $O(L^3/k^5+L/k)$ maps at threshold $k>140$, proving the first two terms. Round thresholds up when applying an integer bound.

If there are $L'>p$ finite points, sample a uniform $p$-subset of them. Every originally counted map has expected occupancy at least $pn/(2QL')\gg\sqrt p/Q^2$, which tends to infinity. The hypergeometric variance is at most the mean, so with probability at least $1/2$ it has at least $k=pn/(4QL')$ hits. Sum these probabilities and apply the same theorem to the sampled set. The resulting $O(p^3/k^5+p/k)$ is absorbed by the last two terms of (2).

## Applying (2) to the masked estimate

Transpose the mask and invert $T$ if necessary to suppose $n=N$. This preserves the normalized norm, up to row and column phases in the matrices. We spell out the inputs from [the projected tensor argument](paley-masked-surface.md#the-energy-of-projected-tensors). Use any $0<\zeta\le1$ and choose
$$
 b=\min(\beta,\zeta,1)/1000,\quad Q=p^b,\quad
 J=\lceil4/b\rceil,\quad q=\lceil10/b\rceil,\quad
 \alpha_i=b^2q^{i-J},\quad a_0=\alpha_0/8 .
$$
Until the last incidence step that argument is independent of the surface. For the maps with $R_H(T)\ge p^{-a_0}$ it gives $O_{\beta,\zeta}(\log p)$ groups, each with a mark count $M$, a cutoff $D_*$, a threshold $t$ and tensor order $k$ common to the group. Its precise properties used here are the following.

1. Each map $T$ marks a set $L_T$ of $M$ input-output labels. There are common vectors $g_\ell$ indexed by all labels with
$$
 \sum_{\ell,\ell'}|\langle g_\ell,g_{\ell'}\rangle|^2\ll_{\beta,\zeta} pnD_*,
 \qquad
 \sum_{\ell,\ell'\in L_T}|\langle g_\ell,g_{\ell'}\rangle|^2
               \ge M^2t^{8k}/16 .
$$
These are (4) and (7) of the masked proof with $m^{2k}\ge p^2$, $D_*\ge1$, and $n\le p+1$. Also $t^{-8k}\le Q^2$, $D_*\le n$, $D_*\ll Q^3 M/n$.

2. For each fixed mark the [multiplicity argument before (8)](paley-masked-surface.md#multiplicity-of-a-marked-label) gives at most $2/t^2$ sets of input-output pairs. Each has size $L\le2QM$, $L\ll_{\beta,\zeta} n\sqrt p\,Q$. Every map bearing this mark has at least $n/Q$ graph hits in one of these sets. In particular $M\ll_{\beta,\zeta} n\sqrt p\,Q$, also directly from the complete moment bound on $S_t(v_T)$ in that proof. These targets may depend on the mark.

By (2) and $t^{-2}\le Q$, the multiplicity of any mark, hence of any pair of marks, is at most
$$
                  O_{\beta,\zeta}\left(Q^{11}
                 (M^3/n^5+M/n+M^5/(p^2 n^5))\right).
$$
For $U$ maps in the group, sum the marked energies over them. The two bounds of item 1 then give
$$
 U\ll_{\beta,\zeta} Q^{13}
        \frac{pnD_*}{M^2}\left(\frac{M^3}{n^5}+\frac{M}{n}
                                  +\frac{M^5}{p^2 n^5}\right)
  \ll_{\beta,\zeta} Q^{16}
             \left(\frac{p^{3/2}}{n^2}+\frac p n+\sqrt p\right).         \tag{3}
$$
For the first and third terms use $D_*\le n$, then $M\ll n\sqrt p\,Q$. For the middle term use $D_*\ll Q^3 M/n$. Summing the groups costs only $O_{\beta,\zeta}(\log p)$, so
$$
       \#\{T:R_H(T)\ge p^{-a_0}\}
                   \le p^\zeta\max(p^{3/2}/n^2,\sqrt p).               \tag{4}
$$
This already proves the desired estimate below the square-root scale.

## Large sides and pairwise orthogonality

We give a different argument for $n\ge p^{1/2+\epsilon}$. Let $T,R$ be distinct. For arbitrary complex $|f|\le1$ on $X$, put
$$
              h(y)=\mathbb E_{x\in X} f(x)P(x,T(y))P(x,R(y)).
$$
For any fixed integer $j\ge1$,
$$
                   \sum_{y\in\mathbb P^1}|h(y)|^{2j}
                      \ll_j p m^{-j}+\sqrt p.                         \tag{5}
$$
In the expansion, each site $x$ contributes the two linear factors with roots $T^{-1}(x),R^{-1}(x)$. Homogeneous lift choices on the outputs occur $2j$ times each and cancel. An all-even product requires the set of odd-multiplicity sites in the tuple from $X^{2j}$ to be invariant under $RT^{-1}$. The permutation has at most two fixed points. If the tuple has $s$ odd sites, its nontrivial cycles there use at least two sites each. There are $O_j(m^{s/2})$ choices of the odd set, by specifying at most $s/2$ representatives and their lengths and choosing any fixed sites among at most two. The remaining distinct sites number at most $(2j-s)/2$, giving $O_j(m^j)$ tuples in total. These cost $O_j(pm^{-j})$ after normalization. Every other product costs $O_j(\sqrt p)$ by the same complete split character estimate as in the masked argument, including any root at infinity. This proves (5).

Use $j=\lceil1/(2\beta)\rceil$ in (5). By Hölder
$$
                         \mathbb E_{y\in Y}|h(y)|
                              \ll_j p^{-\epsilon/(2j)}.              \tag{6}
$$
For a single map with just one factor $P(x,T(y))$, (5) holds too, since all-even tuples simply have even multiplicities.

Write $\delta=p^{-a}$. If $R_H(T)\ge\delta$, unit vectors in probability $L^2$ witness inner product at least $\delta$ against the masked matrix. Truncating both vectors above $4/\delta$ in magnitude costs at most $\delta/2$ in total by Cauchy, since the entries are bounded by one. Rescale both by $\delta/4$. Thus there are vertex weights $f_T,g_T$ of modulus at most one for which the array
$$
                       F_T(x,y)=f_T(x)g_T(y)P(x,T(y))
$$
has $|\langle F_T,H\rangle|\ge\delta^3/32$ in probability $L^2(X\times Y)$. Conjugate the vertex weights as needed. In the unmasked case (6) with one factor precludes even one such map for $3a<\epsilon/(2j)$.

For general $H$ and distinct maps, (6) gives $|\langle F_T,F_R\rangle|\ll_j p^{-\epsilon/(2j)}$. Rotate each array so its inner product with $H$ is real and positive. If there are $U$ such arrays, Cauchy and $\|H\|_2\le1$ give
$$
                  U^2\delta^6/1024\le U+O_j(U^2p^{-\epsilon/(2j)}).
$$
Taking $6a<\min(\epsilon/(2j),\xi)$ yields $U\le p^\xi$ for large $p$. This completes the large-side claim.

To combine the estimates take $\zeta=\min(\xi,1)/4$, $\epsilon=\zeta$, and a positive $a\le a_0$ small enough for the large-side claim. Below $p^{1/2+\epsilon}$ the right side of (4) is at most $p^{\zeta+2\epsilon}p^{3/2}/n^2$. Above this threshold use the large-side claim. This proves (1).

## Simultaneous affine changes

For a finite pole $r$ use $g_r(x)=1/(x-r)$ projectively. An affine map $z\mapsto\ell z+s$ with $\ell\ne0$ conjugates back to a projectivity fixing $r$. Conversely, a projectivity fixing $r$ determines the affine map uniquely. Every nonidentity projectivity fixes at most two poles. Thus if $N\ge p^{1/4+\epsilon}$ with $0<\epsilon\le1/4$, (1) with $\xi=\epsilon$ excludes at most $2p^{1-\epsilon}$ poles. At every remaining pole, **all** $(\ell,s)\ne(1,0)$ obey the power bound in the inverted chart, with normalization by the original sizes, even after omitting inputs at the pole. Indeed projective covariance changes only vertex signs, and removing rows or columns cannot increase the unnormalized operator norm. One can freely choose new bounded vertex weights. The mask must stay fixed on the original labels.

The identity occurs at every pole. It recovers the original discrepancy up to vertex signs and omitted inputs, so it is precisely the unresolved transformation in this argument. For general masks take $H(x,y)=P(x,y)$ on disjoint sets. At the identity the masked matrix is all ones.

The pole argument also works with the multiplier fixed and the chart
variable. Indeed for an affine conjugate $z\mapsto\ell z+s$ the invariant
$\operatorname{tr}^2/\det$ equals $(\ell+1)^2/\ell$. Each exceptional
projectivity therefore contributes at most two possible multipliers,
independently of the chart and shift. With the same size hypotheses,
outside at most $2p^{1-\epsilon}$ multipliers, all charts and all shifts
simultaneously satisfy the power bound. One can omit multiplier one to
exclude the identity.

## Formal scope

[PaleyAllMapGain](../../../ArkLib/Research/ProximityGap/Frontier/PaleyAllMapGain.lean)
checks the thinning arithmetic, the three-term inequality in (3) with
the constants supplied, and the final almost-orthogonality estimate.
The rich-map bound, tensor construction and character moments in (1)
remain written arguments.

A [modified translation-invariant kernel](paley-planted-identity.md)
can have a positive rectangle at the identity and power cancellation
at every other projectivity on the same rectangle. The example
preserves several complete sum estimates but changes the character.
It does not give a counterexample to Paley.
