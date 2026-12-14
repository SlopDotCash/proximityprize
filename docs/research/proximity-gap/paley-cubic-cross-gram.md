# Two independent histograms save a factor of the partner size

The positive [cubic covariance](paley-cubic-covariance.md) needs $Tn$ larger than $p$ by a power for a power saving. Comparing two independent histograms on each row lowers the sufficient sampling scale to
$$
                              T n^2\ge p^{1+\epsilon}.
$$
The comparison uses the same prescribed partner for both samples. The resulting matrix is observable from polynomial equalities with no character evaluations. All but one singular value are power-small after a specified deletion of a power-small fraction of columns. The remaining one is within power-small error of the original even Paley moment. This is a written reduction, with no bound on that moment.

For pairs this applies to arbitrary sets of sizes $m,n\ge p^\beta$ as soon as $mn\ge p^{1/2+\epsilon}$, in particular at balanced sizes above $p^{1/4+\epsilon}$. Every ordered pair requires just one independent cubic following its two-site projective coordinate. All smaller polynomial sizes are covered with fixed longer tuples.

## Construction and statement

Take the notation of the [positive covariance calculation](paley-cubic-covariance.md), including $D,L,e$, with $r$ fixed and even. From each reversal pair of ordered distinct tuples choose one representative. Here $T=(m)_r/2$ counts representatives. Assume $m,n\ge p^\beta$ and $Tn^2\ge p^{1+\epsilon}$ for fixed $\beta,\epsilon>0$. Put $a=\min(\beta,\epsilon,1)/8$ and $u=p^{-a}$.

For every representative $i$, obtain two histograms $h_i,h'_i$ using the tuple and its reversal respectively, with independent random coefficients as in the positive covariance calculation. All $2T$ samples are independent. Either construction there works, including the rational coordinate followed by a cubic when $r=2$. Write $d_i=\sum_x h_i(x)$ and $d'_j=\sum_x h'_j(x)$. Form the real $T\times T$ matrix
$$
 G_{ij}=\frac{q\sum_{x\ne0}h_i(x)h'_j(x)-d_i d'_j}{T},\qquad q=p-1.
$$
The sum is the proportion of cross-sample pairs of partner inputs giving equal nonzero outputs, normalized by $n^2$. Erase the columns with squared Euclidean norm greater than $u^2$, replacing them by zero. Write $J$ for the retained indices and $G_J$ for the result.

With probability $1-O_r(u^2)$ for all sufficiently large $p$,
$$
 |J|\ge (1-u^2)T,\qquad
 |\sigma_1(G_J)-L|\ll_r u\sqrt{\log p},\qquad
 \sigma_2(G_J)\ll_r u\sqrt{\log p}.                              \tag{1}
$$
In particular $D^{2r}\le \sigma_1(G_J)+O_r(u\sqrt{\log p})$ and $\sigma_1(G_J)\le D^2+O_r(u\sqrt{\log p})$ on this event. The probability is for each fixed rectangle, without simultaneous control of all rectangles. Equivalently a power saving for the expectation of $\min(1,\sigma_1(G_J))$ suffices, and follows from a power saving for $D$ by (1).

## Separating the quadratic direction

Write $v=\chi/\sqrt q$, let $P$ project off constants and $Q=P-vv^*$. Let $X,Y$ be the $T\times q$ matrices with rows $\sqrt q(Qh_i)^*$ and $\sqrt q(Qh'_i)^*$, respectively, and put
$$
 \alpha_i=\sum_x\chi(x)h_i(x),\qquad
 \gamma_i=\sum_x\chi(x)h'_i(x).
$$
By orthogonality
$$
              G=\alpha\gamma^*/T+Z,\qquad Z=XY^*/T.                  \tag{2}
$$
All entries of $\alpha,\gamma$ have modulus at most one. The unmasked tuple product $c_i$ of the positive covariance proof is invariant under reversal. Consequently the mean of $c_i^2$ over representatives equals its mean over all ordered distinct tuples. Therefore
$$
  \left|\|\alpha\|^2/T-L\right|\le e,\qquad
  \left|\|\gamma\|^2/T-L\right|\le e,\qquad
  e=\binom r2/m+2/n.
$$
Whenever at most $u^2T$ columns have been removed, the remaining rank-one term has norm within $e+u^2$ of $L$, since the geometric mean is between the two normalized squared norms after the deletion on the second vector.

## A first moment suffices to choose the columns

The independent rows $x_i^*,y_j^*$ of $X,Y$ satisfy, by (3) of the positive covariance proof,
$$
 \mathbb E x_i x_i^*,\ \mathbb E y_j y_j^*\preceq I/n,\qquad
 \|x_i\|^2,\ \|y_j\|^2\le K=q(r+2)/n .
$$
In particular, denoting column $j$ of $Z$ by $z_j$,
$$
       \mathbb E\|z_j\|^2\le K/(Tn)\ll_r u^8.
$$
Each column of the rank-one term has norm at most $1/\sqrt T\ll u^4$ since $T\ge m/2$. Thus any erased column has $\|z_j\|>u/2$ for large $p$. By Markov twice, the probability that more than $u^2T$ columns are erased is $O_r(u^4)$.

## Operator bound on the retained columns

With probability at least $1-p^{-4}$, the bound for the compression in the positive covariance proof gives
$$
 \frac{\|X\|^2}{T}\le H=2/n+3K\log(qp^4)/T.
$$
This estimate holds without $Tn\ge p$, and here it can be large. Its useful form is $H/n\ll_r u^8\log p$. Condition on any such first sample. The second-sample columns $z_j=Xy_j/T$ are independent and
$$
                \sum_j\mathbb E[z_jz_j^*\mid X]\preceq XX^*/(Tn).
$$
Truncate them for analysis by setting $U_j=z_jz_j^*\mathbf1_{\|z_j\|\le2u}$. Then $0\preceq U_j\preceq4u^2 I$ and the norm of the sum of their conditional expectations is at most $H/n$. The conditional variance parameter for the sum is at most $4u^2 H/n$ by $U_j^2\preceq4u^2U_j$. With $s=\log(Tp^4)$, [matrix Bernstein, Theorem 1.4](https://arxiv.org/pdf/1004.4389#page=4) gives, except with conditional probability at most $p^{-4}$,
$$
 \left\|\sum_j U_j\right\|\le H/n+\sqrt{8u^2(H/n)s}+8u^2s/3
                     \ll_r u^2\log p .
$$
Every column retained by the observable test has $\|z_j\|\le u+1/\sqrt T\le2u$, so the Gram matrix of the retained noise on the row space is dominated by this positive sum even though the actual deletion depends on the full data. Hence the operator norm of that noise is $O_r(u\sqrt{\log p})$. Equation (2) and the singular value perturbation inequality prove (1).

## Why centering alone fails below the new scale

Suppose instead that $T n^2=o(p)$, $r$ is fixed and $n,T\to\infty$. In each cross-sample cell the expected number of equal nonzero output pairs is at most $n^2/q$ by the independent multipliers $R$. Hence the expected proportion of columns containing even one equality is at most $Tn^2/q=o(1)$. With probability tending to one, all but $o(T)$ columns of $G$ are exactly $-d(d'_j)/T$. They have norm at most $1/\sqrt T$ and so survive any cutoff at least that large. Since every $d_i,d'_j\ge1-(r+1)/n$, their submatrix alone has norm at least $1-o(1)$. Thus a spurious large centered singular value occurs below the sampling scale regardless of the Paley moment. This is a limitation of this particular test.

Above the sampling scale, controlling only the other singular values still permits full bias over a square field with disjoint subfield subsets. The missing prime-field estimate concerns the leading singular value itself.

## Keeping every column by raising the degree in one sample

The deletion can be avoided with bounded degree depending on the margins. Keep the first sample as before. In the second sample only, replace the linear factor $s b+t$ by a random polynomial of degree less than $2k$ with all $2k$ coefficients independent uniform field elements. Use the analogous substitution in the projective coordinate when using the two-site version. Choose the fixed integer $k$ with $6ak\ge r+6$. Then with probability $1-O_r(p^{-4})$ the two singular value conclusions (1) hold for **the full matrix**, with constants allowed to depend on $k$.

Indeed the chance of any identically zero polynomial is at most $Tp^{-2k}$. Outside this event the second quadratic score loses at most $(2k-1)/n$ in each row before squaring. We do not condition on this event when computing expectations. Distinct inputs give pairwise independent field values, so $\mathbb E y_j y_j^*\preceq I/n$ still holds. The only new task is to show $\max_j\|z_j\|\le 2u$ with high probability.

First, except with probability $O(p^{-5})$, simultaneously on all nonzero labels $l$,
$$
 \sum_i h_i(l)\ll_r T/q+(\log p)/n,
 \qquad
 \max_l\|X e_l\|^2\ll_r T/n+q(\log p)/n^2 .                         \tag{3}
$$
For the first inequality each summand is bounded by $(r+2)/n$, has mean at most $1/q$, and is independent across rows. Apply scalar Bernstein with deviation parameter $7\log p$ and take the union bound. For the second, $|(Qh_i)(l)|\le h_i(l)+2/q$ by the two projections, and $h_i(l)^2\le (r+2)h_i(l)/n$. Sum the squares and use $n\le p$.

Fix such a first sample, fix a second row $j$, and condition also on its multiplier $R'_j$. The vector $z_j$ is a sum of $n$ real vectors
$$
        Z_b=\frac{\sqrt q}{Tn}X e_{f'_j(b)}\qquad (e_0=0).
$$
They are centered, since $X$ kills the sum on either square class. They are $2k$-wise independent by polynomial interpolation on distinct inputs. Omitted inputs simply give zero vectors. Equation (3) gives the squared bound
$$
 M^2=\max_b\sup\|Z_b\|^2\ll_r
      \frac{q}{Tn^3}+\frac{q^2\log p}{T^2 n^4}\ll_r u^8 .
$$
Each nonzero label has probability at most $2/q$ for each draw, hence
$$
 V=\sum_b\mathbb E\|Z_b\|^2\le 2\|X\|_F^2/(T^2n)\le2K/(Tn)\ll_r u^8.
$$
Expanding $\|\sum_b Z_b\|^{2k}$ as a product of $k$ inner products, contributions with a singleton input vanish. For each partition of the positions with $l$ blocks of sizes at least two, bound the inner products by the products of norms. Independence and the uniform bound on all but two factors per block give a total at most $V^l M^{2k-2l}$ after summing the input labels. Thus the moment is $O_k((V+M^2)^k)$. Markov and a union bound over $T\le p^r$ columns cost $O_{r,k}(p^r u^{6k})=O_{r,k}(p^{-6})$. The truncated operator proof now controls the entire matrix. This variant trades the observable cutoff for a degree increase on just one side of the comparison.
