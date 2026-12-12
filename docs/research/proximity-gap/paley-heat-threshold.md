# How far noise interpolation reaches for Paley thresholds

Fix an odd finite field of order $P$. Fix $0<η<1/2$, $0<β<1$, and $ζ=1-η$. Let
$$
 \log\log P=o(\log t),\quad \log t=o(\log P),\quad
 θ=\sqrt{2ζ\log P/t},\quad q=\Pr(∑_{j=1}^t ξ_j≥θt),\quad N=Pq=P^{η+o(1)}
$$
with independent fair signs $ξ_j$. Choose **any** set $T$ of size $t$ and **any prescribed signs** $s_j$ on it. Apply product noise to these signs, obtaining independent signs $e_j$ with means $ρs_j$, and set
$$
 X=\{x:∑_{j∈T} e_j χ(x-j)≥θt\},\qquad ρ=uθ,\quad 0≤u≤1 .
$$
Here $u$ is a fixed constant. A factor $s_j$ can equivalently be included in each column of the matrix and then all random signs have mean $ρ$.

The following is a sharp transition for the **expected signed mass divided by $N$**, in an argument applicable uniformly to odd fields. The proof also gives a high-probability discrepancy bound below the transition.

* If $ζ(2u-u²)<1/2$, then some $c=c(η,β,u)>0$ gives
$$
   E\sup_{|D|≥P^β}\frac{|∑_{x∈X,y∈D}χ(x-y)|}{N|D|}≤P^{-c}.
$$
With probability $≥1-P^{-c}$, decreasing $c$ if needed, $|X|=(1+O(P^{-c}))N$ and all these relative discrepancies normalized by $|X||D|$ are $≤P^{-c}$.
* Over square fields for $β≤1/2$ there are examples with a fixed $D$ for which the absolute expected signed mass divided by $N|D|$ is at least $P^{-1/2+ζ(2u-u²)+o(1)}$. This prevents a power saving even at equality. At $u=1$ the high-probability conclusion also fails for these examples. The expected-mass obstruction by itself does not assert failure of a high-probability result at every $u<1$.

This written proof uses the [fixed-support argument](paley-fixed-support.md) and the [uniformity checks](paley-threshold-audit.md). The subpolynomial upper bound on $t$ is imposed here to simplify the comparison of first and second moments.

## Exceptional rows

Complete $χ(0)$ to $+1$, writing $v_x(j)=s_jχ(x-j)$ with the same column sign multiplying the completion. The cost of completion for any realization is at most $t=o(NP^{-η/2})$ labels. Set
$$
 Δ=1/2-ζ(2u-u²)>0,\quad
 τ=\min(η,β)/8,\quad 0<ν<\min(τ/32,Δ/16),\quad b=t^{-ν}.
$$
For a tuple define $a_S=t^{-1}∑_{j∈T}∏_{i∈S}v_{x_i}(j)$, allowing odd and even nonempty subsets. The same joint complete moment with $R=⌈2\log P/\log t⌉$ bounds the fraction with $|a_S|>b$ by $P^{-1+4ν+o(1)}$ for $|S|≥2$ and $P^{-1/2+4ν+o(1)}$ for singletons. The prescribed signs contribute factors of absolute value one in the expanded sum.

Remove all large singletons. By Hoeffding each row has selection probability at most $\exp(-t(θ-ρ)^2/2)=P^{-ζ(1-u)²}$, since the mean is at most $ρ$. The expected number removed, divided by $N$, is at most $P^{-Δ+4ν+o(1)}$. This is the step requiring a gap to the transition. For a retained row the probability is at most $\exp(-t(θ-ρ b)^2/2)=qP^{o(1)}$ with the field order understood as $P$. Remove further rows with more than $P^τ$ neighbors satisfying $|a_{\{1,2\}}|>b$. The expected relative cost is $P^{-τ+4ν+o(1)}$. Write $U$ for the remaining labels and $V$ for those selected within $U$.

## Tilted Fourier estimate

For $h≤m=2⌈4/η⌉$, tuples in $U$ with no related pair have joint selection probability at most $q^hP^{o(1)}$. Indeed exponential Markov at $θ$ uses
$$
    \log E e^{θ e L}≤θρ L+θ² L²/2,
$$
where $e$ is a random sign of mean $ρ$ and $L$ a sum of $h$ completed entries at one column. This inequality follows by bounding the second derivative of the log generating function by one for the single sign. Summing over columns uses the singleton and pair estimates to bound the error by $O_h(tθ² b)=o(1)$.

For regular tuples require $|a_S|≤b$ for every nonempty $S$. The Fourier integral for selection now replaces $\cosh z$ by
$$
       C_ρ(z)=\cosh z+ρ\sinh z.
$$
The common peaks and their phases are unchanged. Indeed $C_ρ(z+iπd)=(-1)^d C_ρ(z)$ for every integer $d$. The decay proof uses
$$
      |C_ρ(a+iw)|²=C_ρ(a)²-(1-ρ²)\sin² w.
$$
For real $|a|≤mθ$ the real factor tends uniformly to one and $1-ρ²$ tends to one. The product of real factors is at most $\exp(htθ²/2+O_h(tθ² b))$ by the preceding exponential bound. Near peaks $\log C_ρ(z)=O(|ρz|+|z|²)=O_h(\log P/t)$. Its Walsh expansion over the sign vector now includes odd products. The constant term has real part at most $hθ²/2$, by averaging the real quadratic upper bound and canceling the linear term. The other exponent on a regular tuple is still $O_h(b\log P)≤t^{-ν/2}$.

The identical truncation argument at degree $⌈8\log P/(ν\log t)⌉$ therefore yields a **single finite sum of products of Walsh characters**, with sum of absolute coefficients $P^{o(1)}$, approximating the joint probability divided by $q^h$ to $O(P^{-2})$ on regular tuples. To verify the stronger Walsh assertion, each monomial expands into products of signs $v_x(j)$ and the phase on one row is $∏_j e^{i u_0 v_x(j)}$. Since $u_0∈(π/2)\mathbb Z$, each phase factor is a constant of modulus one or such a constant times $v_x(j)$.

## Size and signed error

For $h=1,2$ average this polynomial over $h$ independent full-field rows. Compare with averaging over independent uniform sign vectors in $\{±1\}^T$. Each nonempty Walsh product on a single row has full-field mean $O(t/\sqrt P)$ by Weil. Empty products are identical. Thus the two polynomial averages differ by at most $P^{-1/2+o(1)}$. Under independent sign vectors, conditional on any generating signs the true joint probability is $q^h$. Their nonregular probability is at most $O_h(\exp(-tb²/2))$ by Hoeffding and a union bound, smaller than any power of $P^{-1}$. This justifies use of the polynomial on that comparison space.

On the field side the polynomial on omitted rows or nonregular tuples costs at most $P^{o(1)}$ times their **fraction**, when estimating the normalized moment. For $h=2$ the actual contributions of nonregular pairs within $U²$ cost at most $P^{-1+4ν+o(1)}/q=P^{-η+4ν+o(1)}$, using the single-row probability on $U$. For $h=1$ there are no such terms. Consequently the first and second moments of $|V|/N$ both equal $1+O(P^{-c_0})$ for some $c_0>0$. Chebyshev and Markov for the omitted rows give the claimed size bound.

For $h=m$ the signed-moment argument from the fixed-support note applies with $U$ as domain. Nonregular tuples in $U$ necessarily have a large product on at least two indices, so the exceptional fraction is at most $P^{-1+4ν+o(1)}$. Summing the polynomial over $U^m$ and then the partner label gains $P^{-1}$ from exact orthogonality, and inclusion–exclusion over related pairs gives
$$
 E∑_y |∑_{x∈V}χ(x-y)|^m ≤ N^m P^{β/8+o(1)} .
$$
By Hölder for each partner and then Jensen for the expectation, the expected supremum divided by $N|D|$ is at most $P^{-7β/(8m)+o(1)}$ for $V$. The expected relative cost of omitted and corrected rows is power-saving, proving the assertion for $X$ and its high-probability version.

## Matching square-field example

Take $P=ℓ²$ with $ℓ$ an odd prime, $D=\mathbb F_ℓ$ inside $\mathbb F_P$, all prescribed signs positive, and $T$ a uniform $t$-subset of $D$. For $x∈D∖T$ all entries are $+1$. For $x∉D$ the mean over $D$ is $-1/ℓ$: the quadratic character upstairs equals that of the norm downstairs, and $(x-j)(x^ℓ-j)$ is a monic irreducible quadratic in $j$ with complete quadratic-character sum $-1$. The latter identity follows by counting solutions of $Y²=X²-c$ via $(X-Y)(X+Y)=c$ for $c≠0$.

Averaging over both sample and random signs, each outside row is selected with probability at most $\exp(-tθ²/2+o(1))$. Indeed sampling with replacement and then conditioning on distinctness costs $1+O(t²/ℓ)$, and independent signed entries have mean $-ρ/ℓ$. Hence there is a fixed $T$ with expected outside count $≤P^{η+o(1)}$. For every such $T$ all $ℓ-t$ unpunctured subfield rows are simultaneously selected with probability
$$
            \Pr(∑_j e_j≥θt)≥P^{-ζ(1-u)²+o(1)}.
$$
Use the mass at $k=⌈(1+θ)t/2⌉$ and the binomial likelihood ratio, whose log cost is $t(θ-ρ)²/2+O(tθ³+1)=ζ(1-u)²\log P+o(\log P)$, with the mode bound costing $O(\log t)=o(\log P)$. At $u=1$ this tail is bounded below by an absolute constant. Sum the next $⌊\sqrt t⌋$ binomial masses above the mean, each comparable to the mode of size at least $c/\sqrt t$ by consecutive ratios and Chebyshev.

Since the mean over $D$ on the subfield itself is $1-1/ℓ$, the expected signed mass divided by $|D|$ is at least
$$
       (1-1/ℓ)(ℓ-t)P^{-ζ(1-u)²+o(1)}-P^{η-1/2+o(1)}.
$$
This proves the claimed lower bound after dividing by $N$. At $u=1$ the outside count is $o(ℓ)$ with probability tending to one, yielding a near-perfect biased rectangle with probability bounded below. This example obstructs field-independent interpolation. It gives no counterexample over prime fields.

## The interpolation needed over prime fields

For orientation, even a size estimate at a substantially higher noise correlation would imply the arbitrary-rectangle conjecture. Here the supports must be sampled from a polynomial-sized population. This is a reduction showing the remaining gap.

Precisely, over prime fields fix $a∈(0,1/2)$ and put $ρ=t^{-a}$. For every $0<ε<1$, put $η=ε/4$, $ζ=1-η$ and choose $θ$ as above. Suppose that along every sequence of populations $B$ with $|B|≥P^ε$ and lengths $t$ in the subpolynomial range of this note, for both global signs $s=±1$, a uniform $t$-subset $T⊆B$ and independent coefficient signs of means $ρs$ give $|X|≤2P^η$ with probability tending to one. Then the Paley discrepancy conjecture holds.

Otherwise there are rectangles $A,B$ with both sizes $≥P^ε$ and signed relative bias $δ=P^{-o(1)}$ along a subsequence. At least $δ|A|/2$ rows have signed mean on $B$ at least $δ/2$. Choose $t$ super-polylogarithmic and subpolynomial with $t^{1/2-a}δ/\sqrt{\log P}→∞$. This is possible since $a$ is fixed below $1/2$. Under independent draws from $B$ these rows have expected signed score per draw at least $ρδ/2≫θ$. Hoeffding and a union bound select all of them with probability tending to one. Conditioning on distinct draws preserves this event since $t²/|B|=o(1)$. The resulting size exceeds $2P^η$.

Conversely the conjecture implies the stated size estimate. Apart from at most $2P^{η/2}$ rows, all means on $B$ have magnitude $≤P^{-c}$ for a fixed $c>0$, by applying discrepancy separately to the positive and negative level sets. On such rows, with independent draws the signed variables are bounded by one with mean at most $P^{-c}$. Hoeffding and conditioning on distinctness bound their selection probability by $(1+o(1))P^{-ζ}$. To get probability tending to one rather than a constant upper bound by Markov, complete any zero to a sign, costing at most $t$ rows, and compare each ordered sign sequence to fair signs. The successive conditional probabilities are $1/2+O(P^{-c}+t/|B|)$ upon exposing the past draws, since removing at most $t$ sites perturbs each mean by $O(t/|B|)$. Hence the selection probability is at most $(1+o(1))q$. Here $q=o(P^{-ζ})$ by the usual upper tail ratio. Successive fair binomial masses from $k=⌈(1+θ)t/2⌉$ decay at ratio at most $(1-θ)/(1+θ)$, and Stirling bounds the initial mass by $O(t^{-1/2})e^{-tθ²/2}$. Since $θ\sqrt t→∞$, Markov proves the claim.

This sufficient regime has $ρ/θ=t^{1/2-a}/\sqrt{2ζ\log P}$, which can grow as a fixed power of $t$ up to logarithms. The square-field example already obstructs field-independent high-probability control at $ρ/θ=1$.

## Stronger range for high probability alone

The size and discrepancy bounds with failure probability $P^{-c}$ hold in the larger range $ζu²<1/2$. This assertion excludes the bound on expected normalized mass. Choose $v>u$ with $ζv²<1/2$ and $ν<\min(τ/32,(1/2-ζv²)/16)$. The proof for $U$ and its low-mean deleted neighbors is unchanged and uses no expected-mass gap there. Only the first deletion, of rows with large singleton means, needs another estimate.

Write $d_j=s_j e_j$, so the $d_j$ are independent signs of common mean $ρ$. With failure probability at most $2P^{-ζ(v-u)²}$, their sum has absolute value at most $vθt$. For any possible integer $k$ in that range, conditional on $∑ d_j=k$ the distribution is the fair sign law conditioned on the same sum. The fair probability of this conditioning event is at least $P^{-ζ v²+o(1)}$ by the uniform binomial likelihood ratio, since $\log t=o(\log P)$. For every completed row the fair probability of selection is exactly $q$. The conditional probability of selection is therefore at most $qP^{ζv²+o(1)}$, uniformly in the row and $k$. Summing over at most $P^{1/2+4ν+o(1)}$ deleted high-mean rows and dividing by $N$ gives a power saving. Markov on this typical event and the original argument on the retained rows complete the proof.

## High-probability obstruction from mixed supports in square fields

There is also a square-field obstruction below $u=1$. Take $P=ℓ²$, $D=\mathbb F_ℓ$ as before, all prescribed signs positive and $β≤1/2$. Suppose
$$
        (1+1/\sqrt{2ζ})/2<u<1.
$$
Put $d=2-1/u∈(0,1)$, $t_1=⌊dt⌋$ and $t_2=t-t_1$. Choose independently a uniform ordered sample of $t_1$ distinct labels in $D$ and one of $t_2$ distinct labels in its complement. Assign independent signs of common mean $ρ=uθ$ to the sampled positions. We will fix the support after averaging over these choices.

For $x∈D$ temporarily replace the zero in the first block by $+1$. Every such row then gets the same contribution $H$ from the first block, the sum of its $t_1$ signs. For every fixed $λ>0$, with failure probability $P^{-Ω_{λ,d,ζ}(1)}$,
$$
                       H≥(du-λ)θt
$$
by Hoeffding, using $t_1=dt+O(1)$. Condition on both blocks of signs satisfying this event. For a row in $D$ it suffices to exceed $(1-du+λ)θt$ in the second block.

For distinct $x,z∈D$, the means of $χ(x-j)$ and $χ(z-j)$ over $j∉D$ are $O(1/ℓ)$, and so is the mean of their product. Indeed subtract the at most $ℓ$ removed terms from the complete sums $0,0,-1$. There are no zeros in this second block. Its single and joint sign frequencies are therefore $1/2+O(1/ℓ)$ and $1/4+O(1/ℓ)$. In ordered sampling the previously used sites perturb each frequency by at most $O(t/P)$. Thus regardless of the fixed signs, each ordered single or joint sequence has relative error $O(t/ℓ)$ compared with independent fair signs. If $q_2$ denotes the fair probability of reaching the sufficient second-block threshold, the expected count in $D$ is $(1+O(t/ℓ))ℓq_2$ and its relative variance is $O(t/ℓ+1/(ℓq_2))$. By the same binomial estimate,
$$
        ℓq_2=P^{1/2-ζ(1-du+λ)^2/(1-d)+o(1)}.
$$
At $λ=0$, $(1-du)^2/(1-d)=4u(1-u)$ and the exponent exceeds $η$ by $ζ(2u-1)^2-1/2>0$. Choose a fixed sufficiently small $λ>0$ and then $g>0$ so the exponent exceeds $η+3g$. Chebyshev and restoration of the at most $t$ true zero sites give at least $P^{η+2g}$ selected rows in $D$ with failure probability $P^{-Ω(1)}$.

For $x∉D$, its row has mean $-1/ℓ$ on $D$ and $1/(P-ℓ)$ on the complement, by its complete sum zero. In the independent-draw model including the random signs, the expected score is at most $t/(P-ℓ)$. Hoeffding and conditioning on distinctness within each block give probability at most $P^{-ζ+o(1)}$ of selection. The expected outside count is at most $P^{η+o(1)}$, so with failure probability $P^{-g+o(1)}$ it is at most $P^{η+g}$. Both bounds therefore hold together with probability $1-P^{-Ω(1)}$ over supports and signs. Some fixed support attains at least this probability over signs. On the resulting event the relative discrepancy against $D$ is $1-o(1)$ by the two exact row means on $D$. The high-probability sufficient condition and this obstruction leave an interval of $u$ unresolved.

**Prime-field caveat.** Both obstructions use a proper subfield. They rule out an interpolation based solely on estimates valid over all odd fields. The prime-field case could still admit stronger interpolation through arithmetic specific to primes.
