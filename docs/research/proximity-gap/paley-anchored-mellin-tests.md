# What two anchored sites can detect about Paley discrepancy

For a set of $k$ sites in $\mathbb P^1(\mathbb F_p)$, fix two sites, prescribe whether each is inside or outside the set, and form the moment matrix of the constant and all the remaining site indicators. Requiring this matrix to be positive semidefinite for **every** choice of anchors and both membership bits tests many inequalities at once. After projective averaging they are equivalent to two explicit bounds on each multiplicative Fourier coefficient of the cross-ratio distribution.

The motivation is that cancellation of quadratic characters over prescribed rectangles is equivalent to a uniform law for the fraction of singular four-site Paley minors over $\mathbb F_3$. The quadratic coefficient of the cross-ratio distribution measures exactly the deviation in this law. The other characters offer additional inequalities on the same distribution. They include a constraint from the conference matrix norm and its multiplicative-character analogues. [Rank criterion and rectangle reduction](paley-four-site-rank.md) · [Mellin–Jacobi background](paley-character-averages-and-all-genus-mellin.md)

The two-anchor tests admit the following extreme or biased values, including **integer counts of four-set orbits** and nonnegative local probabilities on every four sites. Fix $\epsilon>0$ and a constant $C>0$. The claims hold for all sufficiently large primes and integers $p^\epsilon\le k\le C\sqrt p$.

* For $p\equiv1\bmod4$ and $C<1/2$ they admit singular fraction **one**.
* For $p\equiv3\bmod4$ and $C<3/2$ they admit singular fraction **zero**.
* For every fixed $C$ they admit a deviation from $1/4$ of at least a positive constant depending only on $C$, in the direction that increases the fourth moment.

These conclusions concern the relaxation. At $(p,k)=(89,7)$ and $(23,7)$ the two respective extreme tables pass all the tests but cannot come from any seven sites. The [full degree-four sum-of-squares test](paley-quartic-design-relaxation.md) also checks squares of arbitrary linear combinations of pairs, coupling different anchors. Its known obstruction up to $c p^{3/8}$ uses a separate operator estimate.

The obstruction to conditional tests persists even when one conditions on logarithmically many sites. The [many-anchor construction](#conditioning-on-logarithmically-many-sites) gives rational moments with exact cardinality whenever $s\ge2$, $s+2\le k$ and $k s 2^s\le c_0\sqrt p$ for an absolute constant $c_0>0$.

## Cross-ratios as four-site moments

Write $v=p+1$, $4\le k\le v/2$, $u_j=(k)_j/(v)_j$ with falling factorials, and $D=\mathbb F_p\setminus\{0,1\}$. For an ordered quadruple of distinct points, use the image $\lambda$ of the last point under the projectivity sending the first three to $\infty,0,1$ in order. Let $\nu$ be the law of $\lambda$ for a random ordered quadruple of the proposed set. It is invariant under $\lambda\mapsto1-\lambda$ and $\lambda\mapsto1/\lambda$, since permutations of the four sites act by these six transformations with multiplicities. We require this invariance and $\nu\ge0$, $\sum_D\nu=1$.

Averaging a genuine set uniformly under projectivities preserves the objective and every semidefinite test in the family, because it permutes the tests. The group acts sharply transitively on ordered triples of distinct sites. Thus the moments $y_U$ for products of distinct site indicators are
$$
 y_U=u_{|U|}\quad(|U|\le3),\qquad
 y_U=u_4(p-2)\nu(\lambda_U)\quad(|U|=4).
$$
Indeed each $\lambda$ has $(v)_3$ ordered quadruples on the full line. Conversely any law as above defines moments by these formulas. They satisfy every size contraction $\sum_{i\notin U}y_{U\cup\{i\}}=(k-|U|)y_U$ for $|U|\le3$, since at a fixed triple each possible cross-ratio occurs exactly once. On four sites of ratio $\lambda$, the mass of a specific assignment with $j$ sites on and $4-j$ off is
$$
  q_j(\lambda)=\frac{(k)_j(v-k)_{4-j}}{(v)_4}
      +(-1)^{4-j}u_4\big((p-2)\nu(\lambda)-1\big).               \tag{1}
$$
This follows by Boolean inclusion–exclusion. We require $q_j(\lambda)\ge0$ throughout.

Put $e=\chi(-1)$ and $B=\{\lambda\in D:\chi(\lambda)=\chi(1-\lambda)=e\}$. This is the singular type, with $|B|=(p-2-3e)/4$. Define $\gamma_\psi=\sum_D\nu(\lambda)\psi(\lambda)$ for a multiplicative character $\psi$ of $\mathbb F_p^\times$. Inversion invariance makes every $\gamma_\psi$ real. The rank identity, or averaging over the six transformations, gives
$$
             \gamma_\chi=e(4\nu(B)-1)/3 .
$$

## Exact diagonalization of the anchored tests

Fix two anchors and condition on any particular two-bit pattern with $c$ ones, $0\le c\le2$. Its probability is $P_c=(k)_c(v-k)_{2-c}/(v)_2$. Send the anchors to $\infty,0$, so the other coordinates are $z\in\mathbb F_p^\times$. The conditional singleton moment is $t_c=(k-c)/(p-1)$. The matrix of conditional second moments has diagonal $t_c$ and, for $z\ne w$, off-diagonal entry
$$
 \frac{(k-c)_2}{(p-1)_2}
   +(-1)^{2-c}\frac{u_4}{P_c}\big((p-2)\nu(w/z)-1\big).
$$
Indeed the numerator is (1) with $j=c+2$. Each row sums to $(k-c)t_c$. The constant row of the full matrix is the sum of its singleton rows divided by $k-c$, so it suffices to check this second-moment block. Its constant eigenvalue is positive. On a nonprincipal multiplicative character the eigenvalue is
$$
 \frac{(k-c)(p-1-k+c)}{(p-1)(p-2)}
 +(-1)^{2-c}\frac{u_4}{P_c}\big(1+(p-2)\gamma_\psi\big).
$$
For $c=2$ this is $t_2(1+(k-3)\gamma_\psi)$. For $c=1$ it is
$$
 \frac{k-1}{(p-1)(p+1-k)}
        \left(p+3-2k-(k-2)(k-3)\gamma_\psi\right).
$$
For $c=0$ the perturbation relative to the positive first term is the $c=2$ relative perturbation multiplied by $(k-1)(k-2)/((p-k)(p-1-k))\le1$. Thus the full list of anchored PSD conditions is exactly
$$
 \boxed{\quad -\frac1{k-3}\ \le\ \gamma_\psi\
       \le\ \frac{p+3-2k}{(k-2)(k-3)}
       \qquad(\psi\ne1).\quad}                                  \tag{2}
$$

Lean proves positivity of a finite abelian ratio kernel equivalent to nonnegativity of its full character spectrum. It specializes this equivalence to the $c=2$ and $c=1$ matrices after scaling by $1/t_2$ and $(p+1-k)/t_1$ respectively. The indexing group uses additive notation for $\mathbb F_p^\times$, with the ratio law extended by zero at the identity. The conditional counting formulas, the redundancy of $c=0$ and the constructions below are written arguments. [Lean spectral reduction](../../../ArkLib/Research/ProximityGap/Frontier/PaleyAnchoredMellin.lean)

To see the upper bound directly, choose one nonzero homogeneous lift $v_x$ of every point and form $U_{xy}=\psi(\det[v_x,v_y])$ with $\psi(0)=0$. Then $UU^*=pI$ by summing $\psi$ over determinant ratios for two distinct rows. On the principal $k$-site block $M$,
$$
 \operatorname{tr}((MM^*)^2)
   = k(k-1)(2k-3)+(k)_4\gamma_\psi \le p k(k-1).
$$
The row-diagonal terms give $k(k-1)^2$ and the repeated column in the other terms gives $k(k-1)(k-2)$. The remaining terms give the cross-ratio sum. This recovers the upper inequality in (2) for every genuine set.

## An extreme law and its Jacobi sums

Choose $F=B$ if $e=1$, and $F=D\setminus B$ if $e=-1$. Let $\nu_F$ be uniform on $F$. Then $\gamma_\chi$ is $1$ and $1/3$, respectively. For $\psi\ne1,\chi$ write $J=\sum_{\lambda\in D}\psi(\lambda)\chi(1-\lambda)$. On $D$ we have
$$
 4\mathbf1_B=(1+e\chi(\lambda))(1+e\chi(1-\lambda)).
$$
Substitution of the reciprocal gives $J(\psi\chi,\chi)=e\overline J$. Since $\sum_D\psi=\sum_D\psi\chi=-1$ this yields
$$
 \gamma_\psi(\nu_F)=
 \begin{cases}
 (-2+2\operatorname{Re}J)/(p-5),& e=1,\\
 (-4+2\operatorname{Re}J)/(3(p-3)),& e=-1 .
 \end{cases}                                                     \tag{3}
$$
Here $|J|=\sqrt p$. Indeed for a nonprincipal character $\omega$ the additive Gauss sum $G(\omega)$ has squared norm $p$ by grouping the double sum by the ratio of its two variables. Grouping $G(\psi)G(\chi)$ by their sum gives $G(\psi\chi)J$, with zero contribution from zero sum because $\psi\chi$ is nonprincipal.

Consequently the lower bound in (2) holds if
$$
 k-3\le
 \begin{cases}
 (p-5)/(2+2\sqrt p),&e=1,\\
 3(p-3)/(4+2\sqrt p),&e=-1 .
 \end{cases}
$$
In the stated strict asymptotic ranges there is slack at least a fixed positive multiple of $1/k$. The upper bound has constant slack, since its right side is at least $1/C^2-o(1)$ and $1<4$, $1/3<4/9$. For any larger fixed $C$ one can use
$$
 \nu=(1-a)\operatorname{Unif}(D)+a\nu_F,\qquad
 a=\frac1{8(1+C)^2}.
$$
Every nonprincipal coefficient of the uniform law is $-1/(p-2)$. Formula (3) now gives the same two slack estimates in either prime class for $k\le C\sqrt p$, with a limiting signed deviation $e(\nu(B)-1/4)$ at least $a/4$. In these continuous models every mass in (1) is nonnegative for large $p$, since $\nu(\lambda)=O(1/p)$ and the correction is $O(k/p)$ relative to the first term for $j\le3$.

## Conditioning on logarithmically many sites

The obstruction persists when the number of anchors grows with the prime. Let $s\ge2$ and $d=s+2$. For all sufficiently large $p$ and integers satisfying
$$
                 d\le k,\qquad k s 2^s \le c_0\sqrt p
$$
with a sufficiently small **absolute** constant $c_0>0$, there are exact-size Boolean moments through degree $d$ with the harmful extreme fourth objective, nonnegative probabilities on any $d$ sites, and a PSD moment matrix of the constant and singleton indicators conditional on every positive-mass assignment to at most $s$ sites. In particular, for $k=\lceil p^\epsilon\rceil$ and fixed $\epsilon,\delta>0$ with $\epsilon+\delta<1/2$, one can take $s=\lfloor(1/2-\epsilon-\delta)\log_2 p\rfloor$. This version uses rational moments. The integer orbit argument in the next section applies to the two-anchor test.

The construction builds on the block-diagonal relaxation method for Paley cliques. Here the prescribed size enters every contraction, and the same argument covers the skew case by ordering points in a tournament. [Wang, Shen and Kobzar, Theorem 3.3](https://people.math.osu.edu/kobzar.1/papers/paley.pdf#page=9)

Call a set compatible if each four-subset has ratio in $F$. For a nonempty set send one pivot to infinity. In the symmetric case compatibility means the finite part is monochromatic, since every triangle with the pivot adjoined must be monochromatic on its three remaining edges. Conversely the constant-sign matrix on four finite sites also has singular determinant modulo three. In the skew case the finite part must have no cyclic triple, hence is transitively ordered. Conversely a four-subset in a transitive order has Pfaffian $\pm1$, and adjoining the pivot to a triple gives the same conclusion. [Pivot criterion](paley-tournament-cuts.md#sorting-at-a-pivot)

For each compatible $t$-set with $t<d$, the number of ways to add a site compatibly is $h_t p(1+O((t+1)2^t/\sqrt p))$, uniformly in the set with an absolute implied constant. Here $h_0=h_1=h_2=1$. For $t\ge3$ we have $h_t=2^{1-t}$ in the symmetric case and $h_t=t2^{1-t}$ in the skew case. Indeed the signs to the $t-1$ finite sites must be one specified pattern in the first case. In the second they are one of the $t$ insertion positions in the transitive order. Expanding the sign indicators and summing over the new point gives $p/2^{t-1}+O(t\sqrt p)$ per pattern, by the squarefree polynomial character bound. The excluded sites cost at most $t$ per pattern. [General-degree bound in Lean](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean)

Let $Q(U)$ count the compatible $d$-sets containing $U$, and set
$$
 y_U=\frac{\binom{k}{d}}{Q(\varnothing)}
                 \frac{Q(U)}{\binom{k-|U|}{d-|U|}} .
$$
The extension estimates imply $Q(\varnothing)>0$. The moments satisfy all size contractions by double counting extensions. Put $\eta=d2^d/\sqrt p\le 8c_0/k$. For compatible $U$ of size $t\le d$,
$$
 y_U=b_t(1+O(\eta)),\qquad
 b_t=\frac{(k)_t}{p^t\prod_{i<t}h_i},\qquad\frac{b_{t+1}}{b_t}=\frac{k-t}{p h_t}\quad(t<d),
$$
by multiplying the uniform extension counts and dividing out orderings. The sum of the relative errors at every stage is $O(\sum_{i<d}(i+1)2^i/\sqrt p)=O(\eta)$, so the product estimate is uniform even for growing $d$. All moments on incompatible sets vanish. For a compatible on-set $U$ of size $t$, inclusion–exclusion over at most $d-t$ additional off-sites changes its mass by at most
$$
 (1+O(\eta))b_t \left[(1+k2^d/p)^d-1\right]=O(\eta)b_t ,
$$
since $h_i\ge2^{-d}$ and $d k2^d/p=\eta k/\sqrt p\le\eta$. Thus all local probabilities are nonnegative. An incompatible on-set already has zero mass and all its extensions have zero mass. Contractions give total fourth mass $\binom{k}{4}$, supported on the desired type.

Now fix a compatible on-set $U$ of size $t\le s$ and an off-set of size at most $s-t$. Use the unnormalized conditional matrix, omitting the fixed sites and any site that cannot extend $U$, whose row is zero. The constant row is the sum of the remaining singleton rows divided by $k-t$, by contraction and inclusion–exclusion. Each diagonal entry is at least $b_{t+1}/2$ for large $p$. Off the diagonal the matrix is $b_{t+2}A$ up to entrywise error $O(\eta b_{t+2})$, where $A$ is the adjacency matrix for extending $U$ by a compatible pair. There are at most $2p h_t$ eligible rows by the extension estimate. Thus the error has norm $O(\eta b_{t+2} p h_t)$ by row sums.

In every case $A\succeq-O((t+1)\sqrt p)I$.

* For $t\le1$ the graph is complete. For $t=2$, before excluding the off-sites, adjacency is the ratio kernel $\mathbf1_F(w/z)$. Its least eigenvalue is at least $-O(\sqrt p)$ by (3) and the nonnegative quadratic coefficient.
* For $t\ge3$ in the symmetric case, the adjacency on eligible sites is $(J-I\pm P)/2$, where $J$ is the all-ones matrix and $P$ the corresponding Paley sign block of norm at most $\sqrt p$.
* For $t\ge3$ in the skew case, partition the eligible sites by their $t$ insertion positions. Sites in the same position always form a compatible pair. Across two positions the edge must point in the prescribed direction. Subtract the PSD matrix $(J+\bigoplus_i J_i)/2$, where $J_i$ is all ones within position $i$. The remainder has diagonal $-1$, zero off-diagonal within each position and cross blocks equal to signed halves of submatrices of $P$. Its norm is $O(t\sqrt p)$ by bounding each of the $t^2$ blocks by the conference norm and summing their squared norms before taking the square root.

The total possible negative contribution divided by $b_{t+1}$ is therefore
$$
 O\left(\frac{k}{p h_{t+1}}\big((t+1)\sqrt p + \eta p h_t\big)\right)
      =O(k\eta)=O(c_0),
$$
using $1/h_{t+1}\le2^d$ and $h_t/h_{t+1}\le4$. All constants are absolute, so a small enough $c_0$ leaves this below the diagonal lower bound $1/2$. This tests degree-one polynomials after fixing sites. Positivity of squares that involve many different pairs simultaneously is a further condition.

## Integer orbits and sparse support

Averaging over all of $F$ may give fractional orbit counts. To produce counts of exactly $N=\binom{k}{4}$ four-sets, independently sample $N$ cross-ratios from the chosen invariant law. For each sample insert all 24 permutations of its quadruple, with multiplicity, and divide the resulting histogram by $24N$. Call the result $\nu'$. This puts mass on at most $6N$ ratios and gives an integer number of four-sets in each orbit. Repeated transforms at special ratios retain the correct stabilizer multiplicity.

The contribution of a single orbit to any Mellin coefficient before averaging the $N$ samples lies in $[-1,1]$ by inversion symmetry and has the intended expectation. Hoeffding's inequality and a union bound over the $p-1$ coefficients and the $p-2$ single-ratio indicators give a realization with
$$
 \max_\psi|\gamma_\psi(\nu')-\gamma_\psi(\nu)|
   +\max_{\lambda\in D}|\nu'(\lambda)-\nu(\lambda)|
       =O(\sqrt{\log p}/k^2)=o(1/k).
$$
This preserves (2) by its slack. For (1), $q_4\ge0$ automatically. For $j\le3$, the absolute perturbation divided by the first term is at most
$$
 O\left(\frac{k}{p}\big(1+p\max_\lambda\nu'(\lambda)\big)\right)=o(1).
$$
Thus every four-site assignment has nonnegative mass. In fact $(v)_3 q_j(\lambda)$ also counts an integer number of ordered quadruples. By inclusion–exclusion all contributions from monomials of size $i\le3$ become integers $(k)_i(v-i)_{3-i}$ after scaling, and the size-four contribution becomes $\pm(k)_4\nu'(\lambda)$. For an extreme law every sampled orbit has exactly the desired type. For the mixture the quadratic coefficient controls the singular fraction, so the claimed fixed deviation persists.

## Separation from actual tournament constraints

For $p\equiv3\bmod4$ and $k/\sqrt p\to c$ with $\sqrt2<c<3/2$, the anchored tests admit zero singular mass by taking $c<C<3/2$. Yet every actual set has positive lower limiting singular density. In a projective chart at a pivot, a singular block through that pivot is a cyclic triangle. A small number of cyclic triangles forces the outdegree order to have few backward edges. This creates a biased cut to which the signed determinant estimate applies. In particular, at $c=\sqrt{15/7}$, taking $y=5/8$ and $z=1/8$ in (2) of the tournament estimate gives
$$
 \liminf\frac{N(X)}{\binom{k}{4}}
 \ \ge\ \frac{3}{20}\left(\frac14-\frac7{30}-\frac1{192}\right)
 \ =\ \frac{11}{6400}.
$$
This separates the anchored moment tests from the actual four-site counts on an entire asymptotic interval. [Tournament cuts and the determinant estimate](paley-tournament-cuts.md#finite-theorem)

## Finite verification

At $p=23$ and $p=89$, respectively, $F$ has 15 and 21 elements. The uniform laws at $k=7$ assign 56 and 40 ordered quadruples per supported ratio. The [integer verifier](../../../scripts/probes/probe_paley_anchored_mellin_tests.py) checks the 24-fold permutation multiplicities, all local masses and each full conditional matrix by fraction-free elimination. It also places an ordered triple at $\infty,0,1$ and tests all possible completions. In both cases six sites attain the desired extreme and seven cannot. This finite separation concerns actual projective sets, and therefore also applies to affine ones since a proper set can be moved off infinity.

The verifier also constructs the three-anchor moments for $p=83$ and $k=10$ from the compatible five-sets. Projective symmetry allows the three anchors to be fixed and leaves four possible counts of on-sites among them. Every conditional matrix is PSD and all five-site assignment masses are nonnegative. The true largest projective set with zero singular blocks has nine sites. To check that number, remove a pivot, order a transitive tournament, and normalize its first directed edge to $1\to0$ by translation and a square dilation. For each next vertex the remaining candidates are its out-neighbors within the current candidate set. Exhausting this recursion certifies the maximum.

~~~sh
python3 -B scripts/probes/probe_paley_anchored_mellin_tests.py
~~~
