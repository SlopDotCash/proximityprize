# The cost of selecting a neighbor in the Paley pencil

Use the [pencil graph](paley-pencil-variance.md) of disjoint $N$-sets $A,B$ in $𝔽_p$, $2≤N≤√p$, with $p$ odd. For a uniform plane point $R=(s,t)$ write $L_a(R)=a^2-as+t$ and $v_a=χ(L_a)$. The graph gives a weighted vote for $v_a$ from other colors. Under large rectangle bias, even selecting one incident neighbor can predict the sign on average when $N$ is large enough. The selection rule itself must do substantial work.

## Weighted votes

Consider any scores
$$
 P_a(R)=\frac1{N-1}∑_{b∈A\setminus\{a\}} v_b(R) f_{ab}(R),
 \qquad |f_{ab}|≤H,\qquad E_{a≠b,R}|f_{ab}|≤1 .
$$
Suppose each $f_{ab}$ is an arbitrary real function of at most $k$ polynomial characters in $R$ with total degree summed over the inputs at most $D$, $1≤D≤N$. Polynomials, functions and signs may depend on $a,b,A,B$. The only exclusion is that the square class of $L_a L_b$ modulo constants must be outside the binary span of the input square classes. For example this holds if each input polynomial avoids the factor $L_a$. Remove identically zero inputs by fixing those arguments. Then
$$
 |E_{a,R}v_a P_a|\ll X+X^2,\qquad X=D\sqrt{2^k H/p}.            \tag{1}
$$
Random mixtures independent of $R$ satisfy the same estimate under the same bounds. This is a statement about a different weight function for **each ordered pair**. In particular a rule that chooses at most one neighbor per vertex and returns its color, possibly negated, uses $H=N-1$ by taking weights $0,±(N-1)$. To achieve $p^{-o(1)}$ correlation at $D=p^{o(1)}$, such a rule must have
$$
 k≥\log_2(p/N)-o(\log p).
$$
The condition on classes matters. A weight directly using $χ(L_a L_b)$ predicts nearly perfectly.

To prove (1) assume $H>0$ and fix $a,b$. Put $g=f_{ab}/H$, $m=E_R|g|$. Clip the defining function to $[-1,1]$ also on unrealized inputs. As in the [twist calculation](paley-pencil-twists.md), replace each normalized irreducible factor by an independent formal sign, retaining scalar characters. Write $q$ for the formal expectation of $|g|$. Both $g$ and $|g|$ have Walsh expansions on the formal sign cube supported on the binary span of the input classes. Thus each has at most $2^k$ coefficients and sum of squared coefficients at most $q$, by Parseval. This argument allows algebraic dependencies between inputs.

Outside input zeros the expansions evaluate correctly upon substituting actual factor characters. Each nonconstant formal character is represented by a nonsquare squarefree product of degree at most $D$. With the additional factor $L_aL_b$ all characters remain nonsquare up to constants by hypothesis. Their plane means are $O(D/√p)$ by the radial derivative and univariate Weil argument in the twist calculation, with the two extra factors costing only an absolute constant. One can set characters of zero factors to $+1$ temporarily to stay on the sign cube, since the union of all input and target zeros has probability at most $(D+2)/p$. Cauchy gives
$$
 |m-q|,\ |E_R v_a v_b g|\ll D\sqrt{2^k q/p}+D/p .
$$
Hence $q≤2m+O(D^2 2^k/p)$ by the arithmetic-geometric mean inequality. Substituting, multiplying by $H$ and averaging using $E_{a≠b}m≤1/H$ proves (1). This step avoids any lower bound on eigenvalues of a matrix of actual character correlations.

## Why the incidence condition matters

Fix $a$. Homogenize $L_x$ as $x^2 z-xs+t$ on the projective pair plane with coordinates $[z:s:t]$. In the chart $L_a=1$ take a uniform point and put $U_b=L_b/L_a$ for $b≠a$. Each $U_b$ is uniform and they are pairwise independent by the three-row Vandermonde determinant. In this chart a point is incident to $P_{ab}P_{cd}$ exactly when
$$
 U_b=u_b(c)u_b(d),\qquad u_b(y)=(y-b)/(y-a),
$$
by evaluating the two forms at $P_{cd}$ and noting they vanish at $P_{ab}$. Write $r_{ab}(u)$ for the number of ordered distinct $c,d∈B$ giving this product. The support size is at most $N(N-1)/2$. In particular inspecting $j$ predetermined neighbors hits an incident one with probability at most $jN(N-1)/(2p)$. The same holds for an adaptive search whose only responses before the first hit are misses, since the all-miss path is fixed once any independent random seed is fixed.

Write $w_{ab}(u)=p r_{ab}(u)/(N(N-1))$. With the chart distribution the normalized degree and the signed agreement are
$$
 G_a=E_{b≠a}w_{ab}(U_b),\qquad
 S_a=E_{b≠a}χ(U_b) w_{ab}(U_b).
$$
The values $χ(U_b)$ agree with $v_a v_b$ on the common part of the two charts. We have $E G_a=1$, $|S_a|≤G_a$, and $E_{a,R} S_a$ is the distinct box mean, at least $δ^4-O(1/N)$ for absolute rectangle bias $δ$. Each variance is bounded by
$$
 (N-1)^{-2}∑_{b≠a} E_u w_{ab}(u)^2,
$$
by pairwise independence. Averaged over $a$ this is $O(p\log(2N)/N^3)$ by the [paired-product energy bound (2)](paley-paired-products.md), since inversion relabels ratios and requiring distinct partners costs at most four in normalized energy.

Choose an incident neighbor proportionally to its multiplicity and return its color, abstaining at zero degree. Its conditional signed agreement is $S_a/G_a$ with value zero at zero degree. This differs from $S_a$ by at most $|1-G_a|$. Thus in the original affine plane the mean signed agreement is at least
$$
 δ^4-O\left(N^{-1}+\sqrt{p\log(2N)/N^3}\right).
$$
Indeed each chart excludes exactly a fraction $1/p$ of its own points from their common part, and the returned agreement is bounded by one. At $N≥p^{1/3+ε}$ and $δ=p^{-o(1)}$ this gives a successful randomized vote. Fixing a seed gives a deterministic one. Inequality (1) rules out implementing any equally successful single-neighbor vote with fewer than the indicated bits per pair in this model, including the test for which neighbor is returned. It places no restriction on a selector given the entire graph for free.

A separate consequence applies to a diffuse vote at **all** polynomial $N≤√p$. In the original affine plane take $f_{ab}=w_{ab}(L_b/L_a)$ when $L_a≠0$, zero otherwise. Here $L_a,L_b$ are independent uniform variables, so the average absolute weight is at most one and the signed score is exactly $(1-1/p)$ times the distinct box mean. Truncate to zero when $r_{ab}>K$. This costs $O(1/K)$ in average absolute weight and score by the [multiplicity tail (2)](paley-paired-products.md). Now $H=pK/(N(N-1))$. For $δ=p^{-o(1)}$ choose $K=p^{o(1)}$ with $Kδ^4→∞$. Any weights in the model of (1) with this cap, $D=p^{o(1)}$ and comparable positive score must satisfy
$$
 k≥2\log_2 N-o(\log p).
$$
This includes approximations to the truncated weights in mean absolute error $o(δ^4)$ after clipping to the same cap and rescaling by $1+o(1)$ if necessary. The actual incidence functions use arbitrary lookup tables in the ratio. Bounding their signed score remains the missing discrepancy estimate.

## An upper limit on this obstruction

There is an allowed implementation of the diffuse lookup with $k=\log_2 p+o(\log p)$ bits per pair and mean absolute error $o(δ^4)$ when $δ=p^{-o(1)}$. Thus at $N=p^{1/2-o(1)}$ the bit requirement is sharp to leading order.

Choose independent uniform nonzero $t_0,t_1,\ldots,t_k$ and use the $k$ bits
$$
 χ((L_b-t_i L_a)(L_b-t_0 L_a)),\qquad 1≤i≤k .
$$
None of these polynomials has the own factor. When $L_a≠0$ the result is a code for $u=L_b/L_a$, with symbols $χ((u-t_i)(u-t_0))$. Assign zero to the all-positive code, which also handles $L_a=0$ except when $L_b=0$. Assign zero to the all-zero code and to any code shared by distinct field elements. On other codes output the exact truncated value associated with the unique element, or zero if there is none.

Fix $u$ and pay probability at most $1/(p-1)$ for $t_0=u$. Otherwise, conditional on $t_0$, for any $u'≠u,t_0$ a coordinate agrees with that of $u'$ with probability at most $1/2+O(1/p)$. Indeed agreement requires $χ((u-t_i)(u'-t_i))$ to equal a prescribed nonzero sign, and the complete sum is $-1$ by the bijection $t↦(u-t)/(u'-t)$ away from $u'$. The all-positive code has the same upper bound per coordinate by the linear character sum, and all-zero needs $t_i=u$ for every $i$, also covering $u'=t_0$. By independence and the union bound the probability of losing the value at fixed $u$ is $O(p^{-1}+p2^{-k})$ for $k=O(\log p)$. There are no false positives. Weighting by the nonnegative original lookup with mean at most one and averaging proves the claim by choosing $k$ so that $p2^{-k}=o(δ^4)$. The code uses an unrestricted table after the bits are computed, as allowed in (1).
