# Compressing Paley discrepancy to one set of generating labels

Let $K(x,y)=χ(x-y)$ over an odd prime field with $χ(0)=0$. Write $S(A,B)=∑_{A×B}K$. All logarithms are natural unless marked otherwise. The first reduction is finite and uses only bounded entries. The estimates on the size and limitations of its tests use the arithmetic of the Paley matrix. The deterministic construction below has a
[Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/PaleyThresholdCompression.lean)
and a [prime-field specialization](../../../ArkLib/Research/ProximityGap/Frontier/PaleyThresholdCharacter.lean).
The probability, counting and obstruction estimates are written arguments.
See also [random thresholds on a prescribed population](paley-central-threshold.md).

For the estimates below, the external arithmetic input is the
[complete Weil bound for a multiplicative character](https://arxiv.org/pdf/2610.27510#page=7).
In the quadratic case, a product of $d$ distinct linear factors has
complete character sum of magnitude at most $(d-1)\sqrt p$. Repetitions
are handled by removing squares and accounting for their zeros.
All arguments concerning sums on restricted sets are given below or
in the linked notes.

## A single short sample and two deterministic thresholds

Fix a sign $σ$ and $0<δ≤1$. For a nonempty set $T$ put
$$
 X(T)=\{x:σ∑_{y∈T}K(x,y)≥(5δ/8)|T|\},\qquad
 Y(T)=\{y∉T:σ∑_{x∈X(T)}K(x,y)≥(δ/4)|X(T)|\}.
$$
Take $Y=∅$ if $X=∅$. The second step uses the transpose, including for tournament primes.

Suppose $σ S(A,B)≥δmn$ where $|A|=m, |B|=n$. Let
$$
 t=⌈128δ^{-2}\log(4p)⌉,\qquad t≤δn/8 .
$$
Then a fraction at least $1-1/(8p)$ of **all** $t$-subsets $T⊂B$ satisfy
$$
 |A∩X(T)|≥δm/4,\qquad |B∩Y(T)|≥δn/8.                 \tag{1}
$$
Conversely, $|X(T)|≥a>0$, $|Y(T)|≥b>0$ immediately give a rectangle of these minimum sizes with relative bias at least $δ/4$. None of the counted columns are generators.

Indeed a uniform $t$-sample without replacement approximates $σ K(x,·)$ averaged on $B$ to within $δ/8$ simultaneously at all $p$ labels except with probability at most $2p\exp(-tδ²/128)$. To see the concentration directly, for nonnegative $z_y$ the mean of $∏_{y∈T}z_y$ is bounded by $(∑_B z_y/n)^t$. At fixed sum, replacing two values by their common mean increases or preserves the elementary symmetric sum, so a maximum of least squared norm is constant. Apply this with $z_y$ the exponential of $λ$ times the centered entry. The log moment generating function vanishes with its first derivative at zero and has second derivative at most one by the variance bound for any distribution on an interval of length two. Apply exponential Markov in both directions with $|λ|=δ/8$ and take the union bound.

At least $δm/4$ rows of $A$ have signed mean on $B$ at least $3δ/4$, since all means are at most one. They belong to $X$. Every row of $X$ has signed mean on $B$ at least $δ/2$, so at least $δn/4$ columns in $B$ have signed mean on $X$ at least $δ/4$. Deleting $T$ proves (1).

For a power-saving formulation, the arbitrary-rectangle conjecture is equivalent to the following test. For each $0<ε<1$, some $0<γ<ε/4$ works for every sufficiently large prime. Set $δ=p^{-γ}$ and $t$ as above. For both signs and every $t$-set $T$,
$$
                    \min(|X(T)|, |Y(T)|)<p^{ε/2}.
$$
Apply the conjecture at scale $ε/2$ and choose $γ$ below its saving exponent for one direction. In the other direction (1) contradicts the test if $m,n≥p^ε$. This reduces the search to at most $2\binom pt$ tests with no choices beyond $T$ and $σ$. Along a hypothetical sequence of relative biases $p^{-o(1)}$ both the sample length and the log of the number of tests are $p^{o(1)}$. If two short threshold descriptions are desired, sample again from $X$ at accuracy $δ/16$ and threshold the signed column means at $5δ/16$. This captures at least $δn/8$ columns of $B$ before deleting generators, and all captured columns have signed mean on $X$ at least $δ/4$, provided $|X|$ exceeds the new sample size. Otherwise use $X$ itself.

## Why sublogarithmic samples cannot work in this format

For any $t$ distinct generating labels, a prescribed nonzero sign pattern occurs at
$$
                   p2^{-t}+O(t\sqrt p+t)
$$
points off the labels. Expand the product of the $t$ signed indicators $(1±χ)/2$, apply the complete Weil bound to the squarefree products and remove the poles. Thus every nonempty union of such cells for $t≤(1/2-c)\log_2p$, $c>0$ fixed, has size at least $p^{1/2+c}/2$ for large $p$. Arbitrary Boolean functions of ternary signs add at most $t$ points unless they select a nonzero cell. This includes weighted thresholds of any weights. The same calculation for an extra label gives mean $O(t2^t/\sqrt p)$ on any such union against any column outside the generating set. The underlying prescribed-adjacency estimate also occurs in [the support-rank note](paley-support-ranks.md).

In fact any set $X$ of size $≥p^{1/2+c}/2$ has a power saving against **every** set $B$ of size $≥p^ε$. To check this, for $r≥1$ expand the complete $2r$-moment of the mean on $B$. Tuples with only even multiplicities have fraction at most $(2r-1)!!/|B|^r$ by pairing. Every other tuple contributes at most $(2r-1)\sqrt p+2r$ in absolute value to the unnormalized complete sum, using Weil after discarding repeated even factors and correcting the zeros. Thus for arbitrary $B$,
$$
 \sum_x\left|\frac1{|B|}\sum_{y∈B}K(x,y)\right|^{2r}
 ≤ M_r(|B|):=p(2r-1)!!/|B|^r+(2r-1)\sqrt p+2r.       \tag{2}
$$
Jensen gives relative bias at most $(M_r(|B|)/|X|)^{1/(2r)}$. Fix $r≥1/(2ε)$. Therefore a large first threshold set precludes a large second one for $δ=p^{-o(1)}$.

## A stronger obstruction at shrinking thresholds

Take distinct generators, arbitrary individual signs $s_y=±1$, and let $W(x)=t^{-1}∑_{y∈T}s_yK(x,y)$. Suppose $0<θ≤1/8$, $k=⌈16θ²t⌉$ and
$$
                       k\log(8t/k)≤(\log p)/8.                    \tag{3}
$$
For sufficiently large $p$, uniformly in all these parameters,
$$
             |\{x:W(x)>θ\}|≥p^{13/16}/32 .                       \tag{4}
$$
Consequently the obstruction extends well beyond logarithmic sample lengths. In particular if $θ=p^{-o(1)}$ and $tθ²\log(2/θ)=o(\log p)$, (3) holds eventually. For $16θ²t≥1$ use $k≤32θ²t$ and $8t/k≤1/(2θ²)$. Otherwise use $k=1$ and $t<1/(16θ²)$. For the first threshold $θ=5δ/8$ this leaves a factor of order $\log(2/δ)$ between the necessary and sufficient sample lengths at small $δ$. The result concerns this format, without ruling out different kinds of compression.

For a proof write $E$ for uniform average on the field and $L=(k/(8t))^k$. We have $1≤k≤t$, $k≤t/2$ for $t≥2$, $L≥p^{-1/8}$ and $8t≤p^{1/8}$ by monotonicity of $u\log(8t/u)$ for $1≤u≤t$. In the expansion of $E W^{2k}$, all-even terms are nonnegative. Terms with exactly $k$ distinct labels each used twice contribute at least
$$
 (1-k/p)\frac{(t)_k(2k-1)!!}{t^{2k}}
 ≥(1-k/p)\left(\frac{k}{2et}\right)^k ,
$$
where $(t)_k$ is falling factorial and $(2k-1)!!≥k!≥(k/e)^k$. The bound also holds at $t=k=1$. By (2)'s off-diagonal argument the total absolute error from the other multiplicity patterns with an odd part is at most $2k/\sqrt p+2k/p$. Hence $E W^{2k}≥L$. The same argument gives $|E W^{2k+1}|≤2k/\sqrt p+(2k+1)/p$.

Put $a=\sqrt{k/(16t)}≥θ$. Monotonicity of power means gives $2a² E W^{2k-2}≤E W^{2k}$, including $k=1$ with zeroth moment one. The odd moment is $o(aL)$ since $t≤p^{1/8}$ and $a≥p^{-1/16}/4$. It follows that
$$
 E[(W-a)(W+2a)^2 W^{2k-2}]
 =E W^{2k+1}+3a E W^{2k}-4a³ E W^{2k-2}≥aL/2 .
$$
The integrand is nonpositive below $a$ and at most four above it. This proves (4) on each side by changing all signs. Together with (2), this excludes a polynomial-sized second threshold set for $δ=p^{-o(1)}$ under (3).

## Counting exceptional inputs, even with the partner chosen afterwards

Fix $0<ε<1$, $m,n≥p^ε$, any $δ=p^{-o(1)}$ with $0<δ≤1$ and $A$ uniform on the $m$-subsets. Then
$$
 \Pr(∃B,\ |B|≥n,\ |S(A,B)|≥δm|B|)≤p^{-(1/2-o(1))δm}.      \tag{5}
$$
This strengthens the exponential tail in [the random-domain estimate](paley-domain-tails.md) at these levels. It uses a list of possible row sets derived from small samples, with no union bound over partners.

Put $τ=δ/\log p$ and $t=⌈128τ^{-2}\log(4p)⌉$. Take every signed row threshold set at level $3τ/4$ from $t$-subsets of the field, retaining only sets of size at most
$$
             L=(2/τ)^{2r} M_r(n),\qquad r=⌈1/(2ε)⌉ .
$$
There are at most $2p^t$ sets in this fixed list, each of size at most $p^{1/2+o(1)}$. For any witnessing $B$, the earlier sampling argument gives a threshold set containing all rows of signed mean at least $τ$ on $B$, with every included row of mean at least $τ/2$. Thus (2) puts it in the list. It covers at least $j=⌈(δ-τ)m⌉$ labels of $A$. For any fixed set of size at most $L$ the probability of this event is at most $\binom mj(L/p)^j$, by sampling $A$ in order. Multiplying by $2p^t$ and using $\binom mj≤(em/j)^j$ proves (5).

## Counting exceptional one-set scores

Use the ordered distinct-triple scores in [the one-set reduction](paley-one-set.md). On graph primes $D$ sums majority signs and on tournament primes it sums one minus four times the cyclic indicator. Let $U$ be a uniform $n$-subset with $n≥p^ε$. With $δ$ as above and $g(z)=(3z²-z³)/2$ on $[0,1]$,
$$
 \Pr(|D(U)|≥δ(n)_3)≤p^{-(1/2-o(1))g^{-1}(δ)n}
                   \qquad (p≡1\bmod4),                     \tag{6}
$$
$$
 \Pr(D(U)≥δ(n)_3)≤p^{-(1/2-o(1))δ^{1/3}n}
                   \qquad (p≡3\bmod4).                     \tag{7}
$$
Here $g^{-1}(δ)∼\sqrt{2δ/3}$ as $δ→0$. Both exponents come from the maximum score that can be supported on a smaller principal submatrix.

Indeed with $τ,t$ as in (5), make a fixed list using signed row thresholds $3τ/8$, retaining sets of size at most $(4/τ)^{2r}M_r(⌈τn⌉)$ where $r=⌈1/ε⌉$. This is again $p^{1/2+o(1)}$. Start with $H=∅$. If $R⊆U∖H$, $C⊆U$ satisfy $|S(R,C)|>τn²$, choose the appropriate sign and approximate the means on $C$ to within $τ/8$ using a sample of size $t$. This is possible since $|C|>τn$. More than $τn/2$ members of $R$ have signed mean exceeding $τ/2$ on $C$, as otherwise the signed sum is at most $(τn/2)|C|+n(τ/2)|C|$. The selected threshold set captures them, and belongs to the list since every included row has signed mean at least $τ/4$. Add its intersection with $U$ to $H$. After at most $⌈2/τ⌉$ steps, every such rectangle has discrepancy at most $τn²$.

Let $M$ denote the restriction of $K$ to $U×U$, and $N$ its restriction to $H×H$ padded with zeros. Then $E=M-N$ has every rectangle sum bounded by $2τn²$. Split the rectangle by rows outside $H$ and by rows in $H$ against columns outside, and use $K^T=±K$. Therefore $|f^TEg|≤8τn²$ for any two functions bounded by one, by decomposing each into a difference of two averages of indicator functions. Also $∑_i |(E\mathbf 1)_i|≤4τn²$ by splitting rows by sign.

For graph primes $D(U)=3(n-2)∑_{ij}M_{ij}/2-\operatorname{tr}(M³)/2$ by the majority formula. Substitution of $N$ costs at most $15τn³$. The linear term costs $3τn³$, and telescoping the three factors in the trace costs at most $3·8τn³$ before multiplying by $1/2$, by fixing the third index in each term. With $h=|H|$ the new expression equals $D(H)+3(n-h)S(H,H)/2$. Its absolute value is at most $(h)_3+3(n-h)(h)_2/2≤g(h/n)n³$. For tournament primes $D(U)=3∑_i (M\mathbf 1)_i²-3n(n-1)$, so the substitution costs at most $24τn³$ and the new expression is $D(H)-3(n(n-1)-h(h-1))≤h³$.

Consequently the event in (6) or (7) forces $h/n$ at least $(1-o(1))g^{-1}(δ)$ or $(1-o(1))δ^{1/3}$ respectively. For the former use that $g(z)/z$ is increasing on $(0,1]$. There are at most $(1+2p^t)^{⌈2/τ⌉}$ possible unions of list members, each of size $≤p^{1/2+o(1)}$. The same ordered-sampling bound used in (5) proves (6) and (7).

These estimates do not exclude individual exceptional sets. The complete-moment estimate (2) reaches a square-root error, so the list can still have members much larger than the sparse sets in the conjecture.

## Deterministic sample construction

The Lean proof uses a slightly larger numerical constant and chooses one good sample without replacement. For $λ=δ/64$ write $z_x=λ∑_{j∈T}(σK(x,j)-μ_x)$ where $μ_x$ is the true signed mean over $B$. Start at $T=∅$ and always choose an unused label minimizing the new value of $∑_x(e^{z_x}+e^{-z_x})$. Each scaled increment $w$ satisfies $|w|≤2λ≤1$, so $e^{±w}≤e^{4λ²}±w$. The sum of remaining increments is $-z_x$, giving a nonpositive correction $-z_x(e^{z_x}-e^{-z_x})$. The potential grows by a factor at most $e^{4λ²}$ per step. At size $t$ every $|z_x|$ is therefore at most $\log(2p)+4tλ²$. If $1024\log(2p)≤tδ²$, division by $λt$ gives the required $δ/8$ uniform approximation. This proof gives existence and a deterministic selection rule. The fraction of successful samples uses the sampling estimate at the beginning.

## Sharp obstruction for random samples from any supplied partner

The logarithmic factor gap in (3) can be removed for the **high-probability** version of compression. Fix any $B$ with $n=|B|$, a uniform $t$-subset $T⊆B$, and any $0<θ≤1$ and sign $σ$. Let
$$
 q=\Pr(ξ_1+⋯+ξ_t≥θt),\qquad
 X_θ=\{x:σ∑_{j∈T}K(x,j)≥θt\}
$$
for independent fair signs $ξ_i$. Whenever $t²=o(nq)$,
$$
                  |X_θ|=(1+o(1))pq
$$
in probability, uniformly in the original partner. More precisely, except on an event of probability $O(t/\sqrt n+t²/(nq))$ we have $|X_θ|≥pq/2$.

Here is the proof. Write $s_x(j)=σK(x,j)$, $μ_x=n^{-1}∑_{j∈B}s_x(j)$ and $ρ_{xz}=n^{-1}∑_{j∈B}s_x(j)s_z(j)$. The exact column inner products $p\mathbf 1_{j=k}-1$ give
$$
      E_x μ_x²=(p-n)/(pn),\qquad
      E_{x,z}ρ_{xz}²=((p-1)²+n-1)/(p²n)≤1/n,                  \tag{8}
$$
where labels are independent uniform on the field. Call a row good when $|μ_x|≤1/(100t)$, and two good rows a good pair when $|ρ_{xz}|≤1/(100t)$. The respective excluded fractions are $O(t²/n)$.

For a good row the probability of membership in $X_θ$ is
$$
 q(1+O(t|μ_x|+t²/n)).
$$
For a good pair the joint probability is
$$
 q²(1+O(t(|μ_x|+|μ_z|+|ρ_{xz}|)+t²/n)).
$$
To see this, replace every zero by $-1$ for a lower bound and $+1$ for an upper bound. This changes each mean by at most $1/n$ and each product mean by at most $2/n$. On a row the two sign frequencies are $(1±μ'_x)/2$, where primes refer to modified signs. On a pair the frequency of $(a,b)$ is $(1+aμ'_x+bμ'_z+abρ'_{xz})/4$. In ordered sampling without replacement, conditional on any previous draws, the next frequency differs from the original one by $O(t/n)$. Relative to the corresponding uniform frequency every step therefore has error at most $|μ_x|+|μ_z|+|ρ_{xz}|+O(t/n)$ on pairs, and $|μ_x|+O(t/n)$ on rows. The sum of the error bounds over steps is bounded by an absolute constant and each is eventually below $1/2$. Multiplying the conditional probabilities gives the displayed relative errors for each ordered pattern, hence also for the threshold events.

Restrict the count to good rows and divide by $p$, obtaining $Z$. By (8) and Cauchy, $E Z=q(1+O(t/\sqrt n+t²/n))$. Good pairs contribute at most $q²(1+O(t/\sqrt n+t²/n))$ to $E Z²$. On the remaining pairs of good rows the joint event is contained in one row event, so their contribution is $O(qt²/n)$. Thus $E[(Z/q-1)²]=O(t/\sqrt n+t²/(nq))$. The omitted fraction of rows divided by $q$ is $O(t²/(nq))$. This proves both assertions.

In particular let $n≥p^ε$, $δ=p^{-o(1)}$, $θ=5δ/8$ and $tδ²=o(\log p)$. Then $t=p^{o(1)}$ and $q=p^{-o(1)}$. For the latter bound use the single binomial mass at $k=⌈(1+θ)t/2⌉$. With $u=k/t$, the mode of the binomial law of parameter $u$ has mass at least $1/(t+1)$ at $k$. Hence
$$
 q≥(t+1)^{-1}\exp(-t[u\log(2u)+(1-u)\log(2(1-u))])
   ≥(t+1)^{-1}\exp(-t(θ+2/t)²),
$$
using $\log v≤v-1$ and the continuous convention at zero. Thus with probability $1-p^{-ε/2+o(1)}$ or greater we have $|X(T)|≥p^{1-o(1)}$, and $|Y(T)|≤16p/(δ²|X(T)|)=p^{o(1)}$ by the exact second moment. This is incompatible with (1). It does not forbid a specially chosen rare sample in the interval left open by (3).

The comparison with [typical extrema](paley-typical-extremum.md) is useful. There the initial population is the entire field, so the two-row sign frequencies are uniform up to $O(1/p)$ individually. Here the population is an arbitrary sparse $B$. Equation (8) allows exceptions among the row pairs while still proving a lower bound for most samples from that particular $B$.

### All polynomial background counts from joint complete moments

There is a stronger lower bound when $n≥p^ε$, $t=p^{o(1)}$, and $pq≥p^η$ for fixed $ε,η>0$. For a uniform sample from any such $B$, with probability tending to one,
$$
             |X_θ|≥(1-o(1))pq .
$$
In fact this many rows already occur among those with $|μ_x|≤1/(100t)$. Exceptional rows with large means on the original partner need not obey the fair-sign prediction.

For any fixed positive integer $r$, expansion gives
$$
 E_{x,z}ρ_{xz}^{2r}=E_{j_1,\ldots,j_{2r}∈B}
   \big(E_x∏_{a=1}^{2r}χ(x-j_a)\big)^2
 ≤ (2r-1)!!/n^r+((2r-1)/\sqrt p+2r/p)^2 .
$$
Here the generator draws are independent with replacement. With $r≥1/ε$, the fraction of pairs with $|ρ_{xz}|>1/(100t)$ is $p^{-1+o(1)}$ or less. In the preceding second moment of $Z$, this replaces the error $O(qt²/n)$ by $q p^{-1+o(1)}$. Consequently
$$
              E[(Z/q-1)²]≤p^{-ε/2+o(1)}+p^{-η+o(1)} .
$$
If $pq≥p^{1/2+c}$ for fixed $c>0$, (2) precludes any second threshold of polynomial size at level $p^{-o(1)}$ for most samples. In the smaller regime the result controls the abundance of central rows and leaves open their signed correlation with another sparse partner.
