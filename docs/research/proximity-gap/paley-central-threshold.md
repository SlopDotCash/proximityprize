# Sparse Paley threshold sets with a power saving against every partner

This written argument treats samples from an arbitrary polynomial-sized population in a prime field. It retains only the rows whose original mean on the population is small. The distinction matters when the original population already has a large biased partner.

## Statement

Fix $ε,η,β∈(0,1)$. Work over odd primes tending to infinity. Put $K(x,j)=χ(x-j)$ with $χ(0)=0$. Take **any** population $B⊆\mathbb F_p$ of size $n≥p^ε$, any sign $σ$, and
$$
 t=p^{o(1)},\quad 0<θ=o(1),\quad
 q=\Pr(ξ_1+⋯+ξ_t≥θt),\quad N=pq≥p^η,
$$
where the $ξ_i$ are independent fair signs. Let $T$ be a uniform $t$-subset of $B$. Define
$$
 C=\{x: |∑_{j∈B} K(x,j)|≤n/(100t)\},\qquad
 X=\{x∈C: σ∑_{j∈T}K(x,j)≥θt\}.
$$

For some $c=c(ε,η,β)>0$, with probability at least $1-p^{-c}$ we have
$$
 |X|=(1+O(p^{-c}))N,\qquad
 \sup_{|D|≥p^β}\frac{|∑_{x∈X,j∈D}K(x,j)|}{|X||D|}≤p^{-c}.              \tag{1}
$$
This includes $N$ far below $\sqrt p$. A raw threshold without the intersection with $C$ inherits (1) if $|C^c|≤N p^{-a}$ for a fixed $a>0$, with $c$ also depending on $a$. For all populations we have $|C^c|≤p^{1/2+o(1)}$ by the complete high moment in [the threshold reduction](paley-threshold-compression.md). Thus the remaining difficulty for individual sparse threshold masks includes generation of an exceptional part from rows already biased against $B$.

The proof combines joint complete character moments, a polynomial expansion on typical tuples and inclusion–exclusion on pairs with large correlations. In particular bounding absolute values of all tuples containing one exceptional pair at the outset would lose the sparse range.

## Joint moments and pruning

In this proof replace the zero in $σK$ by $+1$, obtaining signs $s_x(j)$. This changes the final set on at most $t$ points. For every fixed $h≥1$ put
$$
 a(x_1,\ldots,x_h)=n^{-1}∑_{j∈B}∏_{i=1}^h s_{x_i}(j).
$$
For a positive integer $R$, expanding and averaging over independent uniform field labels gives
$$
 E_{\mathbf x}|a(\mathbf x)|^{2R}
 =E_{j_1,\ldots,j_{2R}∈B}(E_x ∏_{u=1}^{2R}s_x(j_u))^h
 \ll_{R,h} n^{-R}+p^{-h/2}.                                      \tag{2}
$$
Indeed, a label tuple with all even multiplicities has probability at most $(2R-1)!!n^{-R}$ under independent draws. Otherwise apply the complete quadratic Weil bound to the product over odd multiplicities and correct at most $2R$ sites. This argument also bounds the absolute values of the summands on the right.

Set $R=⌈2/ε⌉$, $τ=\min(η,β)/8$, $κ=τ/(8R)$, $b=p^{-κ}$. Remove from $C$ the points with $|a(x)|>b$ and those having more than $p^τ$ neighbors $z$ on the full field with $|a(x,z)|>b$. Denote the remaining set by $U$. By (2) the removed fraction of the field is
$$
 O(p^{-1/2+2Rκ}+p^{-τ+2Rκ})=O(p^{-3τ/4}).
$$
The relation $x\sim z$ meaning $|a(x,z)|>b$ on $U$ is symmetric, includes loops, and has maximum degree at most $p^τ$.

For each $x∈C$ the probability of selection is $O(q)$ by ordered sampling without replacement. Each conditional sign frequency is $1/2+O(1/t+t/n)$, with the mean bounded by $1/(100t)+1/n$. The ratio of probabilities of any sequence to the fair-sign probability is bounded. Hence Markov gives at most $Np^{-τ/4}$ selected points of $C∖U$ except with probability $O(p^{-τ/2})$. Let $V$ be the selected part of $U$ for the modified signs.

The joint second-moment estimate in [the threshold note](paley-threshold-compression.md#all-polynomial-background-counts-from-joint-complete-moments) gives
$$
 E[(|X|/N-1)^2]≤p^{-ε/2+o(1)}+p^{-η+o(1)}
$$
since $X$ there restricted to the good rows is precisely our original $X$. This proves the size assertion and allows transfer of any power saving for the sum over $V$ normalized by $N|D|$ back to $X$.

## Joint threshold probabilities

Fix $r=⌈4/η⌉$ and $m=2r$. For any fixed number $h≤m$ of labels in $U$ with no related pair, the probability that all are in $V$ is
$$
                             ≤q^h p^{o(1)}.                       \tag{3}
$$
Indeed the mean of $L(j)=∑_i s_{x_i}(j)$ is at most $hb$ in absolute value and its second moment is $h+O_h(b)$. Taylor expansion using $|L|≤h$ gives
$$
 \log E_{j∈B} e^{θL(j)}≤hθ²/2+O_h(θb+θ³).
$$
The expectation of a product without replacement of these positive weights is at most the $t$-th power of the mean, by the elementary symmetric inequality proved in the threshold note. Exponential Markov bounds the desired probability by $\exp(-htθ²/2+O_h(tθb+tθ³))$. The fair-sign Chernoff bound and $q≥p^{-1+η}$ give $tθ²=O(\log p)$. Conversely $\log q≥-tθ²/2-o(\log p)$ by taking the binomial mass at $⌈(1+θ)t/2⌉$, using the entropy function $I(u)=((1+u)\log(1+u)+(1-u)\log(1-u))/2=u²/2+O(u⁴)$ and the mode bound $1/(t+1)$. Bounded $t$ is immediate. This proves (3).

For an ordered $m$-tuple call it regular if every nonempty index subset $S$ satisfies $|a_S|≤b$, with $a_S=a((x_i)_{i∈S})$. Among tuples in $U^m$ the number failing regularity is $O_m(p^{m-1+2Rκ})$, since singletons are already small and (2) applies to the other subsets.

There is a polynomial $P$ in all the $a_S$, independent of the labels, with bounded degree depending only on the fixed parameters and coefficient absolute sum $≤p^{o(1)}$, such that on regular tuples
$$
              \Pr(x_1,\ldots,x_m∈V)=q^m(P((a_S)_S)+O(p^{-2})).   \tag{4}
$$
To see this, prescribe a length-$t$ sequence of sign vectors $v_d∈\{±1\}^m$ for the ordered draws. Its probability divided by $2^{-mt}$ is
$$
 ∏_{d=1}^t\frac{1-2^m h_d/n+∑_{S≠∅}a_S∏_{i∈S}v_{d,i}}{1-(d-1)/n},
$$
where $h_d$ is the previous count of $v_d$. This follows by expanding the sign-cell indicator and subtracting the previously used labels. For large $p$ the scalar product of the constant factors is bounded by $\exp(O_m(t²/n))$. After factoring them out, degree $k$ has coefficient absolute sum at most $\binom tk O_m(1)^k$ times this bound. Truncating at $⌈3/κ⌉$ gives error $O(p^{-2})$ on regular tuples by summing the geometric bound with ratio $O_m(tb)$. Average these truncated polynomials over the fair sequences achieving all thresholds. Their unconditioned mass is $q^m$, proving (4).

## Signed moments without related pairs

Let $G$ be the sum over $y∈\mathbb F_p$ and all ordered $m$-tuples in $V$ with no related pair, of $∏_i K(x_i,y)$. We claim
$$
                       |E_T G|≤N^m p^{2Rκ+o(1)} .                \tag{5}
$$
Tuples with no related pair that fail regularity cost at most this much by (3) and their count, even summed absolutely over $y$. Apply (4) on the rest and extend the polynomial sum to all $U^m$. Every tuple added fails regularity, and $|P|≤p^{o(1)}$ everywhere because $|a_S|≤1$. Thus this extension also costs at most the stated bound. The approximation error costs $O(N^m/p)$.

Each monomial in the $a_S$ is an average of products $∏_i f_i(x_i)$ with $|f_i|≤1$, by introducing one independent label of $B$ per factor. For each such product, putting $H_i(y)=∑_{x∈U} f_i(x) K(x,y)$ gives
$$
  |∑_y ∏_{i=1}^m H_i(y)|≤ p^{m-2}\|H_1\|_2\|H_2\|_2 ≤ p^m ,
$$
since exact Paley inner products give $∑_y H_i(y)^2≤p∑_{x∈U} f_i(x)^2≤p²$. Multiplication by $q^m$ and the coefficient bound proves (5).

## Restoring related pairs without losing the sparse scale

Write $W_y=∑_{x∈V}K(x,y)$. For fixed $T$ expand the unrestricted sum $∑_y W_y^m$ as $G$ plus the contribution of tuples with at least one related pair. By inclusion–exclusion the latter is a signed sum indexed by nonempty simple graphs on the $m$ positions. For a graph on $v$ nonisolated positions and $d≤v/2$ nontrivial connected components, the number of choices on those positions is at most $|V|^d p^{τ(v-d)}$ by traversing spanning trees. The remaining positions are unrestricted, yielding exactly $W_y^{m-v}$. Hence the absolute error at each $y$ is at most
$$
             O_m(1)∑_{v=2}^m (p^τ \sqrt{|V|})^v |W_y|^{m-v}
             ≤ |W_y|^m/2+O_m(1)p^{τm}|V|^{m/2}.
$$
For the inequality split at $|W_y|=C_m p^τ\sqrt{|V|}$ for a sufficiently large constant. Empty $V$ is immediate.

We have $E_T |V|^r≤N^r p^{o(1)}$. Indeed, when $|V|≥2r²p^τ$, at least half the ordered $r$-tuples have no related pair by the degree bound and a union bound. Their expected number is at most $p^r q^r p^{o(1)}$ by (3). Smaller sizes obey the estimate directly. Absorb the half moment, take expectations, and use (5) to obtain
$$
 E_T∑_y W_y^m≤N^m p^{2Rκ+o(1)}+N^r p^{1+τm+o(1)}
             ≤N^m p^{β/8+o(1)} .
$$
Here $1+2rτ-rη<0$. Markov gives $∑_y W_y^m≤N^m p^{β/2}$ except with probability $≤p^{-3β/8+o(1)}$. For every $|D|≥p^β$, Hölder now gives $|∑_{y∈D}W_y|/(N|D|)≤p^{-β/(2m)}$. The earlier pruning and size bounds prove (1).

This is a high-probability result for central threshold masks. It gives no power saving for the unpruned exceptional rows of an arbitrary population. A putative biased rectangle can concentrate precisely there.

## Allow all rows up to a fixed fraction of the threshold

One can replace $C$ in (1) by the larger set
$$
 C' = \{x:σ∑_{j∈B}K(x,j)/n≤\max(1/(100t),(1-1/\sqrt 2)θ)\}.
$$
This is a one-sided condition. It includes arbitrarily negative means. Indeed there are at most $p^{1/2+o(1)}$ extra labels. If $θ≤1/(100t)$, then $q=p^{-o(1)}$ by the binomial mode bound and the extra labels are negligible. Otherwise each extra row with mean $u≤(1-1/\sqrt2)θ$ is selected with probability at most
$$
            \exp(-t(θ-u)^2/2)≤ \exp(-tθ²/4)≤ q^{1/2}p^{o(1)}
$$
by the without-replacement concentration and the lower binomial bound used in (3). If instead the maximum in the definition is $1/(100t)$, all extra labels have negative mean since $C$ was two-sided, so the same bound holds. The expected number added is at most $N^{1/2}p^{o(1)}$. Markov and $N≥p^η$ prove (1) for $C'$ after decreasing $c$.

Consequently the same conclusion holds for the raw threshold when
$$
  |\{x: σ∑_{j∈B}K(x,j)/n>\max(1/(100t),(1-1/\sqrt 2)θ)\}|≤Np^{-a}
$$
for some fixed $a>0$. In this form the sufficient hypothesis only counts original rows biased in the preferred direction. At sizes $N≤\sqrt p$ it can still fail.

## Raw threshold sets from balanced signed samples

A consequence without **any** row exclusions holds for every population $B$ above. Use a uniformly ordered sample of $t$ distinct labels $(j_1,\ldots,j_t)$ from $B$ with prescribed signs $e_i∈\{±1\}$. With
$$
                  d=t^{-1}∑_{i=1}^t e_i,\qquad
                  t(d²-θ²/2)≤(η/2)\log p ,
$$
define the raw set
$$
          X_e=\{x∈\mathbb F_p:∑_{i=1}^t e_i K(x,j_i)≥θt\}.
$$
Then (1) holds for $X_e$, uniformly in these fixed signs. This includes equally many plus and minus generators, and also independent fair signs with probability $1-p^{-Ω(η)}$ by the ordinary fair-sign Chernoff bound on $d$. The uniformity is in the failure probability for each fixed choice, without a simultaneous assertion over sign choices after seeing the sample.

First apply the proof on $C$ with $σ=1$ and the prescribed signs multiplying the sample increments. In the ordered-pattern estimates, multiply each required vector at step $i$ by $e_i$ before counting previously used labels in its cell. The fair reference probabilities and polynomial coefficient bounds are unchanged. In (3) bound the joint event under independent sampling and divide by the probability of distinct draws, which is $1-O(t²/n)$. The expansion of the log moment generating function is unchanged in its upper bound since the linear term uses an absolute value. The same applies to the one- and two-row estimates giving the size. All graph and complete-moment estimates depend only on the unmodified underlying population.

For an arbitrary remaining row let $u=n^{-1}∑_{j∈B}K(x,j)$. Under independent draws, the variance of $e_i K(x,j_i)$ is at most $1-u²$. Taylor expansion of the log moment generating function at $θ$ bounds the log selection probability by
$$
 t[-θ²+θdu+θ²(1-u²)/2+O(θ³)]
 ≤-tθ²/2+td²/2+O(tθ³).
$$
This uses $θdu-θ²u²/2≤d²/2$ and a uniform cubic remainder since entries are bounded by one. Conditioning on distinctness costs a factor $1+O(t²/n)$. The assumed imbalance and the binomial lower bound give probability at most $q^{1/2}p^{η/4+o(1)}$ per row. Since $|C^c|≤p^{1/2+o(1)}$, the expected number selected outside $C$ is at most $N^{1/2}p^{η/4+o(1)}≤N p^{-η/4+o(1)}$. Markov proves the claim. Thus the random signed construction gives sparse sets with discrepancy saving against all large partners even if the original sampling population has arbitrary biases.

The [fixed-support argument](paley-fixed-support.md) instead takes arbitrary field labels and random coefficient signs.
