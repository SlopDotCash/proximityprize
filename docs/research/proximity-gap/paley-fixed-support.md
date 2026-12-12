# Sparse Paley thresholds on an arbitrary fixed generating set

Here **none of the field labels are sampled**. Fix an arbitrary set of translated quadratic characters, choose their coefficient signs independently, and retain the rows above a high threshold. The resulting set has power-saving discrepancy against every polynomial-sized partner with high probability, even when the expected size is a small power of the prime. The result concerns the random signs. It does not imply the same claim for the all-positive coefficient vector.

## Statement

Fix $η,β∈(0,1)$. Let $p$ tend to infinity through odd primes, $χ(0)=0$, and choose an arbitrary set $T⊆\mathbb F_p$ with $t=|T|$ satisfying
$$
       \log\log p=o(\log t),\qquad \log t=o(\log p).
$$
Let $e_j$ for $j∈T$ be independent uniform signs. For $0≤θ≤1$ put
$$
 X=\{x:∑_{j∈T}e_j χ(x-j)≥θt\},\qquad
 q=\Pr(∑_{j∈T}e_j≥θt),\qquad N=pq≥p^η.
$$
Then some $c=c(η,β)>0$ gives, with probability at least $1-p^{-c}$,
$$
 |X|=(1+O(p^{-c}))N,\qquad
 \max_{|D|≥p^β}\frac{|∑_{x∈X,y∈D}χ(x-y)|}{|X||D|}≤p^{-c}.          \tag{1}
$$

The argument uses the signed-moment method of [the population sample note](paley-central-threshold.md). With fixed labels the joint probabilities no longer have a hypergeometric expansion. A tilted Fourier integral gives a substitute with a separate term for each lattice peak. These are written proofs. See
[the uniformity estimates and a second variance argument](paley-threshold-audit.md)
and [the effect of biasing the signs](paley-heat-threshold.md).

## Size and pruning

Write $s_x(j)=χ(x-j)$ with the zero replaced by $1$ and let $X^*$ be the threshold set using $s_x$. The symmetric difference has size at most $t$. Put $f(v)=\mathbf1_{∑ v_j≥θt}$ on the sign cube, with Walsh coefficients $\hat f(S)=E_v f(v)∏_{j∈S}v_j$. By orthogonality,
$$
 E|X^*|=N,\qquad
 \operatorname{Var}(|X^*|)
   =∑_{S≠∅}\hat f(S)^2\Big|∑_x∏_{j∈S}s_x(j)\Big|²
   ≤4pt² q .
$$
Indeed the complete sum has magnitude at most $(|S|-1)\sqrt p+|S|$ by Weil and the correction of the zeros, and $∑_S\hat f(S)^2=q$. The relative variance is at most $p^{-η+o(1)}$.

Take $r=⌈4/η⌉$, $m=2r$, $τ=\min(η,β)/8$, $ν=τ/32$, $b=t^{-ν}$ and $R=⌈2\log p/\log t⌉$. For $h≥2$ fixed let
$$
       a(x_1,\ldots,x_h)=t^{-1}∑_{j∈T}∏_{i=1}^h s_{x_i}(j).
$$
Then for independent uniform $x_i$,
$$
 E|a|^{2R}≤(2R-1)!!/t^R+(2R/\sqrt p+2R/p)^h
            ≤p^{-1+o(1)}.                                      \tag{2}
$$
As in the population note, expand into $2R$ independent generator draws and pair off the all-even terms. Otherwise the complete sum over each independent row is bounded by Weil after dropping repeated even factors and correcting at most $2R$ zeros. The pairing term is $p^{-2+o(1)}$ since $R\log(2R)=o(\log p)$. Thus $|a|>b$ holds on a fraction at most $p^{-1+4ν+o(1)}$.

Call $x,z$ related if $|a(x,z)|>b$ and remove rows with more than $p^τ$ related neighbors. The retained set $U$ omits at most $p^{1-τ+4ν+o(1)}$ points by (2). Since each is selected into $X^*$ with probability exactly $q$, Markov bounds the omitted selected count by $Np^{-τ/4}$ with failure probability at most $p^{-τ/2}$ for large $p$. Set $V=X^*∩U$.

## Polynomial approximation to the joint tail

The elementary binomial bounds from the population note give
$$
              tθ²=O(\log p),\qquad q=\exp(-tθ²/2+o(\log p)).
$$
Indeed $θ=o(1)$ follows from the fair-sign Chernoff bound. For any fixed $h≤m$ and any $h$ labels with no related pair the simultaneous selection probability is at most $q^h p^{o(1)}$. Apply exponential Markov at $θ$ to their total score. The inequality $\log\cosh u≤u²/2$ bounds the log moment generating function by $(tθ²/2)(h+O_h(b))$, by expanding the square and using all pair bounds.

For an $m$-tuple let $a_S$ denote the empirical product $a$ on the coordinates in $S$. Call a tuple regular if $|a_S|≤b$ for all **even, nonempty** $S⊆[m]$. The excluded count is at most $p^{m-1+4ν+o(1)}$. We claim that the joint selection probability on regular tuples equals
$$
          q^m \sum_ℓ c_ℓ∏_{i=1}^m f_{ℓ,i}(x_i)+O(q^m p^{-2}),
          \qquad |f_{ℓ,i}|≤1,\qquad \sum_ℓ|c_ℓ|≤p^{o(1)},       \tag{3}
$$
for a single finite expansion independent of the tuple. Complex coefficients are allowed.

Write $v_j=(s_{x_1}(j),\ldots,s_{x_m}(j))$. By Fourier inversion on integer scores the probability is exactly the normalized integral on $(\mathbb R/2π\mathbb Z)^m$ of
$$
     ∏_{i=1}^m H(u_i)\;∏_{j∈T}\cosh\langle v_j,θ\mathbf1+iu\rangle,
     \qquad H(u)=∑_{d=⌈θt⌉}^{t}\exp(-(θ+iu)d).
$$
The dummy summation variable $d$ ranges over all integers in the interval. Absolute values of the first product are bounded by $(t+1)^m e^{-mtθ²}$.

The common peaks are the finite set $Λ$ of points $u$ where $v·u∈π\mathbb Z$ for every sign vector $v$. Equivalently $2u_i∈π\mathbb Z$ for all $i$ and $∑ u_i∈π\mathbb Z$. The frequency of each antipodal pair $\{v,-v\}$ among the $v_j$ is $2^{1-m}(1+O_m(b))$ on regular tuples, by expanding its indicator in even products. Therefore
$$
          ∑_j\sin²(v_j·u)≥c_m t\,\operatorname{dist}(u,Λ)^2.
$$
Indeed the equally weighted sum vanishes only at those peaks, is bounded below away from them by compactness and has a positive definite quadratic term near each, since the uniform sign vectors have identity second-moment matrix.

Now $|\cosh(a+iz)|²=\cosh² a-\sin² z$ for real arguments. As $|a|≤mθ=o(1)$ each factor is at most $\cosh a\exp(-\sin² z/4)$ in magnitude. The product of the $\cosh a$ is at most $\exp(mtθ²/2+O_m(btθ²))$ by the pair bounds. Thus outside balls of radius $C_m\sqrt{\log p/t}$ about $Λ$ the whole integral costs $O(q^m p^{-3})$ on taking $C_m$ sufficiently large.

In such a ball write $u=u_0+w$. Each $v_j·u_0$ is an integer multiple of $π$, so the product contributes a phase
$$
        ∏_j e^{i v_j·u_0}=∏_{k=1}^m \exp(i u_{0,k}∑_j s_{x_k}(j))
$$
which separates by rows. After extracting this phase take the analytic logarithm near $1$ of each remaining factor. The function
$$
       F(v)=\log\cosh\langle v,θ\mathbf1+iw\rangle
$$
is even under simultaneous negation and bounded by $O_m(\log p/t)$ since $\log\cosh z=O(|z|²)$ at zero. Its Walsh expansion gives
$$
      ∏_j\cosh\langle v_j,θ\mathbf1+iw\rangle
      =\exp(t\hat F(∅))\exp\Big(t∑_{S≠∅,\ |S|\text{ even}}\hat F(S)a_S\Big).
$$
The first factor has magnitude at most $\exp(mtθ²/2)$ by $|\cosh(a+iz)|≤\cosh a$ and averaging the quadratic bound over fair vectors. The second exponent is bounded in absolute value by $O_m(b\log p)≤t^{-ν/2}$ on regular tuples. Truncate its exponential at degree $L=⌈8\log p/(ν\log t)⌉$. The absolute Taylor error is $O(p^{-4})$, and the sum of absolute polynomial coefficients is at most
$$
        ∑_{k=0}^L (C'_m \log p)^k/k!≤p^{o(1)}
$$
since $L\log\log p=o(\log p)$. Integrate each coefficient on the ball after multiplication by the $H$ terms and the constant exponential. Their bound is $q^m p^{o(1)}$. The phase already separates and each monomial in the $a_S$ is an average of products of bounded functions of individual rows. This proves (3).

## Finishing the signed-moment argument

Write $W_y=∑_{x∈V}χ(x-y)$ and $G$ for the sum over $y$ and the ordered $m$-tuples in $V$ with no related pair of $∏_iχ(x_i-y)$. Equations (2), (3) give
$$
                       |E G|≤ N^m p^{4ν+o(1)}.
$$
Indeed the nonregular tuples without related pairs have probability at most $q^m p^{o(1)}$ each. On the rest extend the approximation to all $U^m$, costing the same order of error by its coefficient bound and the excluded count. Each product of bounded row functions has complete signed sum at most $p^m$, by Cauchy on two of the row transforms and the trivial bound on the others. The real Paley matrix has squared operator norm $p$ also for complex vectors, by its exact column inner products.

For clarity, the inclusion–exclusion step from the population note applies without any change of scale. At each $y$, a nonempty graph of relations on $v$ nonisolated positions bounds its contribution by $(p^τ\sqrt{|V|})^v |W_y|^{m-v}$ by choosing one root per component and traversing spanning trees. The sum of these errors is at most $|W_y|^m/2+O_m(p^{τm}|V|^r)$ by splitting according to whether $|W_y|>C_m p^τ\sqrt{|V|}$. Also $E|V|^r≤N^r p^{o(1)}$, since for $|V|≥2r²p^τ$ at least half the ordered $r$-tuples have no related pair, and their simultaneous probabilities were bounded above. Hence
$$
      E∑_y W_y^m≤N^m p^{4ν+o(1)}+N^r p^{1+τm+o(1)}
                   ≤N^m p^{β/8+o(1)} .
$$
Markov and Hölder give relative error at most $p^{-β/(2m)}$ normalized by $N|D|$ for all partners simultaneously outside an event of probability $p^{-3β/8+o(1)}$ or smaller. Restoring the removed rows and the true zeros proves (1).

## Extension to every larger support, including the full field

In fact (1) holds throughout
$$
              (\log p)^A≤ t ≤p,\qquad A=16/ν²
$$
with the same choice $ν=\min(η,β)/256$ as above. This section records all changes to the proof.

First, $tθ²=O(\log p)$ as before. An improved binomial estimate is
$$
       \exp(-tθ²/2-O(\log\log p))≤q≤\exp(-tθ²/2).
$$
For details put $k=⌈(1+θ)t/2⌉$, $u=2k/t-1$ and $L_0=⌊1/(θ+t^{-1/2})⌋$. For large $p$ one has $k+L_0<t$. The fair binomial mass at $k$ is at least $c t^{-1/2} e^{-tI(u)}$, with $I$ as in the population note. Indeed the binomial of parameter $k/t$ has mode $k$ and Chebyshev places at least $3/4$ of its mass within $\sqrt t$ of the mean. The likelihood ratio at $k$ gives the stated bound. Each of the next $L_0$ masses is at least a constant times the mass at $k$, since the successive ratios $(t-j)/(j+1)$ have logarithms $O(θ+t^{-1/2})$ on that range. Also $tI(u)=tθ²/2+O(1)$ because $tθ^4=o(1)$. Summation yields the lower estimate. In particular the masses at $k$ and $k-1$ are both $O((θ+t^{-1/2})q)$.

For any $x∈T$ the replacement of the zero by a sign can change selection only if the completed sign sum has its number of positive signs equal to $k$ or $k-1$. Consequently
$$
       E|X\mathbin{\triangle} X^*|≤O(tq(θ+t^{-1/2}))≤Np^{-1/2+o(1)}
$$
even for $t=p$. Markov suffices for the transfer. The pairing bound (2) continues to hold, since $R\log(2R)≤(2/A+o(1))\log p$. The factor $b^{-2R}$ is at most $p^{6ν}$, using $R≤2\log p/\log t+1$. Replace $4ν$ by $6ν$ in the exceptional counts and pruning bounds.

In the Fourier proof use
$$
       |H(u)|≤ e^{-θ²t}\min(t+1,C/\operatorname{dist}(u,2π\mathbb Z)).
$$
This follows by summing the geometric series, using $|1-e^{-θ-iu}|²=(1-e^{-θ})²+4e^{-θ}\sin²(u/2)$. Its normalized integral is $O(\log(t+1))e^{-θ²t}$. Integrate this bound against the uniform estimates for the product of the other factors, including the Taylor error and coefficient estimates. Thus all uses of $(t+1)^m$ in integrated bounds may be replaced by $O_m(\log(t+1)^m)$. The exponent in the second exponential is still at most $t^{-ν/2}$, and the coefficient bound in (3) now becomes $p^{8/(ν A)+o(1)}≤p^{ν+o(1)}$. Thus (5) of the population argument, here the bound for $|EG|$, costs at most $N^m p^{7ν+o(1)}$. This is within the same $β/8$ budget and still proves the signed-moment bound. The argument estimating $E|V|^r$ requires no size concentration.

Finally for $t≤p^{η/4}$ the original Walsh variance proof still gives relative variance at most $4p^{-η/2}$. For larger $t$, compare the **two-row** regular-tuple Fourier integral with that for independent fair row scores. The latter replaces the product of the cosh factors by
$$
                    \cosh(θ+iu_1)^t\cosh(θ+iu_2)^t .
$$
It equals $q²$ after integration against $H(u_1)H(u_2)$. Both integrals outside the same peak balls are $O(q²p^{-3})$ by the earlier bounds, since the independent peaks form a subset. At the shared peaks $u_0∈(π\mathbb Z)^2$ the two phases agree because the sum of $t$ signs is congruent to $t$ modulo two. Writing $z_k=θ+iw_k$, the difference of the logarithms after removing the phases is
$$
              t a_{\{1,2\}} z_1 z_2+O(t(|z_1|+|z_2|)^4)
                 =O(b\log p+(\log p)^2/t)
$$
by $\log\cosh z=z²/2+O(|z|^4)$. Thus the integrated difference there is bounded by $q² p^{o(1)}(b+1/t)$, using the integral bound on $H$ and the quadratic bound on the independent product. At all remaining peaks at least one coordinate has distance $π/2$ from $π\mathbb Z$. In that coordinate the integral of $|H|$ on the ball is at most $O(\sqrt{\log p/t})e^{-θ²t}$ by the geometric bound. These balls therefore cost at most $q² t^{-1/2}p^{o(1)}$.

Regular pairs consequently have joint probability $q²(1+O(p^{-ην/4+o(1)}))$. The other pairs have probability at most $q$ and fraction $≤p^{-1+6ν+o(1)}$, so their contribution to the relative second moment is at most $p^{-η+6ν+o(1)}$. This proves power-saving size concentration and completes the extension.

## Choosing a threshold after observing the signs

The same result holds **simultaneously** over all thresholds with $N≥p^η$, at the expense of decreasing $c$. Partition the admissible probabilities into geometric intervals of ratio $1+p^{-c/3}$, where $c$ is the preceding single-threshold exponent. Among the finitely many integer cutoffs in each nonempty interval retain the smallest and largest. A union bound over $O(p^{c/3}\log p)$ tests still has a power-saving failure probability. The two retained sets sandwich every other set in that interval, by monotonicity. Their size difference is $O(N p^{-c/3})$ by the two size estimates. This also bounds the cost of replacing one set by the other after dividing a signed sum by the partner size, proving both conclusions.
