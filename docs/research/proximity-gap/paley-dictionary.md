# Approximating the second anchor after observing the generated row

The [paired-product test](paley-paired-products.md) allows cancellation against a partner set chosen before seeing the generated row. Here the partner law can be chosen **after** seeing the row, from a bounded list of candidates. The estimate is unconditional for arbitrary disjoint equal-sized sets in the stated range. A separate construction shows why averaging the row law or iterating the product with fixed anchors cannot by itself remove the dependence. The construction changes the partner set with the anchors and does not disprove Paley discrepancy.

## A finite approximation bound

Let $p$ be an odd prime and let $A,B⊂𝔽_p$ be disjoint sets of size $2≤n≤√p$. Draw an ordered uniform distinct pair $a,b∈A$ and independently draw $c,d∈B$ uniformly with replacement. Put
$$
 M_{ab}(x)=\frac{x-a}{x-b},\qquad
 Y=M_{ab}^{-1}(M_{ab}(c)M_{ab}(d)),\qquad
 δ=\left|n^{-2}∑_{a∈A,c∈B}χ(c-a)\right|.
$$
The output is projective. Set $σ_{ab}(y)=χ((y-a)(y-b))$ for finite $y$ and $σ_{ab}(∞)=1$. By (1) and (3) of the paired-product test,
$$
 \frac{nδ^4-1}{n-1}≤Eσ_{ab}(Y),\qquad
 \Pr((a,b,Y)∈D)≤384\sqrt{|D|}/n^2                              \tag{1}
$$
for every set of triples $D$. These are the only two inputs from the paired-product argument.

For each $a$ fix $R≥1$ probability vectors $q_{a,i}$ on $A∖\{a\}$. They may use the original sets and all their signs. After observing $(a,Y)$ choose any one of them, indexed by $i(a,Y)$. Let $τ$ be the mean total variation distance between the conditional law of $b$ given $(a,Y)$ and this choice. Total variation is half the sum of absolute differences. Zero-probability observations need no specification.

For real $s≥1$ and integer $r≥2$ with $s^r≥√p$,
$$
 \boxed{\displaystyle
 \frac{nδ^4-1}{n-1}
 ≤ 2τ+384\sqrt{\frac{(p+1)s}{n^3}}
 +O_r\left(\left(\frac{R\sqrt p}{n^2}\right)^{1/(2r)}\right).}      \tag{2}
$$

First remove labels on which the chosen vector has mass greater than $1/s$. There are at most $s$ such labels per observation, so the removed true probability is bounded by (1) on at most $n(p+1)s$ triples. On the remaining labels replace the true conditional probabilities by the chosen vector. This costs at most $2τ$ since the signed test with the mask has absolute value at most one.

For a candidate $q=q_{a,i}$ put $u_b=q(b)\mathbf1_{q(b)≤1/s}$ and $F_{a,i}(y)=∑_b u_bσ_{ab}(y)$. These weights need no renormalization. Uniformly in the candidate,
$$
 ∑_{y∈ℙ^1(𝔽_p)}|F_{a,i}(y)|^{2r}\ll_r 1+p/s^r+√p\ll_r √p .
$$
Indeed infinity costs at most one. At finite points drop the common factor $χ(y-a)$ in absolute value. In the expanded moment the tuples with even label multiplicities have total weight at most $(2r-1)!!(∑u_b^2)^r≤(2r-1)!!/s^r$ by pairing. For other tuples apply the complete quadratic character bound of Weil, as in the [paired-product moment](paley-paired-products.md#cancellation-against-independent-partners-after-revealing-both-anchors), to the nonconstant squarefree odd part, correcting at most $2r$ roots. Their total weight is at most one. For a related application with an extra character factor see [the mixed sum estimate on page 7](https://arxiv.org/pdf/2610.27510#page=7).

At fixed $a$, at most $O_r(R√p/t^{2r})$ labels $y$ have $\max_i|F_{a,i}(y)|>t$ for $t>0$. Allowing every second anchor and applying (1) gives
$$
 \Pr(\max_i|F_{a,i}(Y)|>t)
 ≤\min\left(1,C_r\left(\frac{R√p}{n^2}\right)^{1/2}t^{-r}\right).
$$
Integrate from zero to one. For $x>0$, $∫_0^1\min(1,xt^{-r})\,dt≤r x^{1/r}/(r-1)$ by splitting at $x^{1/r}$ when $x≤1$. This proves (2).

For $n=p^{α+o(1)}$, $1/3<α≤1/2$, take $s=p^β$ with $0<β<3α-1$ and $r≥\max(2,1/(2β))$ fixed. If $R≤p^{2α-1/2-ε}$ for fixed $ε>0$, both errors besides $2τ$ save a power. Thus $δ=p^{-o(1)}$ forces $τ≥(1/2-o(1))δ^4$ at these list sizes. The missing step is a sufficiently accurate approximation with few candidates for the actual common set $B$.

## An obstruction with exact multiplicative convolutions

Here only, let $n≥5$ be prime and $p>8n^2+1$ prime. Fix any $n$ anchors $A$. For each unordered pair choose one orientation $(a,b)$ and take a partner set specific to that pair. Let $g$ generate $𝔽_p^×$, $m=(p-1)/2$, and
$$
 s_i=2ni+(i^2\bmod n),\qquad
 H=\{g^{2(s_i+1)}:0≤i<n\},\qquad B_{ab}=M_{ab}^{-1}(H).
$$
The remainders are in $[0,n-1]$. All exponents $s_i+1$ are positive and less than $2n^2$. Thus $H$ has $n$ elements, all squares, and avoids $0,1$. The partners are finite and avoid both anchors. They need not avoid other anchors. Use the same partners on reversing the pair, so the transformed set becomes $H^{-1}$.

Every product of two elements of $H$ determines the unordered pair. Indeed equality means the sums of the two exponents $s_i+1$ agree modulo $m$ and hence as integers since they are less than $4n^2<m$. Division by $2n$ with remainder gives $i+j$ and the sum of the two remainders. Modulo $n$ we recover $i+j,i^2+j^2$ and hence $ij$ because $n$ is odd prime. The two roots are determined with multiplicity. The same property holds for $H^{-1}$.

For $h≥2$ take $h$ independent uniform partners from $B_{ab}$ and apply $M_{ab}^{-1}$ to the product of their transformed labels, calling the result $Y_h$. The two-factor product has multiplicities at most two. Each further multiplication averages translates of the preceding law, so
$$
 \max_y\Pr(Y_h=y\mid a,b)≤2/n^2,\qquad σ_{ab}(Y_h)=1 .
$$
The conditional collision probability is at most $2/n^2$. A set of $L$ triples captures at most $\min(1,4L/n^4)$ mass, which implies the deletion estimate in (1). Thus the preceding independent-partner and bounded-list upper estimates on the signed expectation hold with this model as well. Its paired sign stays positive even through arbitrarily many multiplications using the same two anchors. It has no common rectangle bias parameter $δ$.

## The limit leaks at most about one bit

For fixed $n,p$ let $h$ tend to infinity. In the cyclic group of squares with generator $g^2$, the successive exponent differences $s_1-s_0=2n+1$ and $s_2-s_1=2n+3$ are coprime. Every nontrivial character is therefore nonconstant on the support. Its mean has modulus strictly less than one, and the mean on the product law is the $h$-th power. Finite Fourier inversion gives convergence to the uniform law on the squares, also for the inverse orientation. Write $Y_*$ for the limiting output. Its law given $a,b$ is uniform on the $(p-1)/2$ projective labels with $σ_{ab}=1$.

Fix $a$, write $N=n-1$, and regard the $N$ sign vectors $σ_{ab}$ as real vectors indexed by the projective line. Their Gram matrix is $pI-ww^T$ with $w_b=χ(a-b)$. The diagonal is $p-1$. For $b≠b'$ the finite sum of $χ((y-b)(y-b'))$ equals $-1$ by the bijection $y↦(y-b)/(y-b')$ from the finite line minus $b'$ onto the finite line minus $1$. Remove the term at $a$ and add one for infinity. This gives the off-diagonal entries. Consequently the average vector $\bar σ=N^{-1}∑_bσ_{ab}$ has squared norm at most $p/N$.

At each projective label the conditional mass given both anchors is
$$
 \frac{1+σ_{ab}(y)-\mathbf1_{y=a}-\mathbf1_{y=b}}{p-1}.
$$
Average over $b$ and compare to the uniform mass $1/(p+1)$. The difference of the constant terms costs $2/(p-1)$ in absolute sum, and the two point corrections cost the same. Cauchy on $\bar σ$ gives
$$
 d_{\rm TV}(\mathcal L(Y_*\mid a),\operatorname{Unif}(ℙ^1))
 ≤\frac{\sqrt{p(p+1)/N}+4}{2(p-1)} .
$$
In bits the conditional mutual information satisfies
$$
 I(b;Y_*\mid a)=H(Y_*\mid a)-H(Y_*\mid a,b)
 ≤\log_2\frac{2(p+1)}{p-1}.
$$
This uses only the entropy bound by the logarithm of support size and exact conditional uniformity. Thus even a nearly uniform averaged output and at most $1+o(1)$ bits of conditional information coexist with unit paired sign as $n$ grows. Those properties alone cannot replace the approximation required by (2).

The limiting model gives a sharp approximation obstruction. For any fixed integer $r≥2$, if $R=o(\min(√p,n^r))$ as $n$ grows, then **every** such list has $τ≥1/2-o(1)$ in the limit law. Indeed repeat the proof of (2) using instead the exact probability cap $2/(p-1)$ for each label given $a,b$. Removing at most $s$ second anchors per observation costs at most $2(p+1)s/((p-1)N)$. The maximum over the $R$ truncated tests has expected absolute value at most
$$
 O_r\left(\big(R/s^r+R/√p\big)^{1/(2r)}\right)
$$
by bounding its $2r$-th moment under the averaged output law using that same cap. Take $s=ηN$ for fixed $0<η<1$, then send $η$ to zero after taking the limit in $n$. The signed expectation is one. Conversely the single uniform vector has $τ=1/2+o(1)$. For fixed $a$ its mean conditional distance is the total variation between the joint law of $(b,Y_*)$ and the product of its marginals. Replacing the output marginal in this product by uniform costs $o(1)$ by the Gram estimate. The distance to that product with uniform output is exactly $1-(p-1)/(2(p+1))$, by conditional uniformity on $(p-1)/2$ labels.

## The finite estimate checked in Lean

The [posterior inequalities](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPosterior.lean)
give a version using collision probability. Take the observation $x=(a,y)$
with law $w$, posterior $P_x$, score $σ$ and selected entry $d_{i(x),x}$.
Use a zero weight at the excluded anchor to keep the same label type.
If every dictionary score has complete $2r$-th moment at most $M$
summed over $x$, the formal conclusion is
$$
 \left(Eσ-E_x\|P_x-d_{i(x),x}\|_1\right)_+^{2r}
 ≤ R M \sum_x w(x)^2.
$$
It also applies to masked scores and truncated subprobabilities.
Use the mask on the posterior and the candidate, absorbing it into the
two weights. This costs only the original mean absolute difference on
retained labels. The earlier moment estimate gives $M=O_r(n√p)$.
Averaging (2) of [the paired-product proof](paley-paired-products.md)
and applying Cauchy in the second anchor gives
$\sum_x w(x)^2\ll\log(2n)/n^3$. This route loses a logarithm inside
the root compared to the written tail integration. The incidence bound,
the complete character moment and the asymptotic applications remain written.

The [finite replay](../../../scripts/probes/probe_paley_dictionary.py)
checks both orientations of the changing-partner construction,
the Gram formula and the common-set identities on 91,888 draws.
[Typical common sets](paley-common-posteriors.md) give a stronger
limitation for approximating a full posterior. They require nearly
as many candidate distributions as possible observations for any
fixed accuracy below total variation one.
