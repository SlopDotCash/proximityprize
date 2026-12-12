# Audit of the random threshold arguments

The [fixed support](paley-fixed-support.md) and
[random sampling](paley-central-threshold.md) arguments use a number of
uniform estimates. The checks below include a second derivation of the
two-row probability. These are written arguments.
The [finite regression](../../../scripts/probes/probe_paley_signed_threshold.py)
checks the exact two-row law and Walsh variance on four supports, and
the subfield identities in five quadratic extensions.

## Fixed support, uniform constants

Take $m=2⌈4/η⌉$, $τ=\min(η,β)/8$, $ν=τ/32$, $A=16/ν²$ and $t≥(\log p)^A$. From $p q≥p^η$ one gets $tθ²≤2(1-η)\log p$. The elementary binomial estimate in the extension is uniform, including $θ=0$ and parity changes. Indeed for $k=⌈t(1+θ)/2⌉$ and $j$ within $1/(θ+t^{-1/2})$ above $k$, the log ratio between consecutive masses is $O(θ+t^{-1/2})$. Under the binomial distribution with success probability $k/t$, the mode has mass at least $c/\sqrt t$ by Chebyshev on an interval of radius $\sqrt t$. Comparison at $k$ therefore gives
$$
 c(1+θ\sqrt t)^{-1}e^{-θ²t/2}≤q≤ e^{-θ²t/2},
$$
using $tθ^4=O((\log p)^2/t)=o(1)$. This justifies all passages from Gaussian estimates to powers of $q$, with at most fixed powers of $\log p$ lost. At a pole the number of positive signs in the completed score can only be $k-1$ or $k$ if changing the zero changes selection. Each mass is $O((θ+t^{-1/2})q)$. Thus the relative expected pole loss is at most $O(\sqrt{t\log p}/p)$, also valid at $t=p$.

The complete-product estimate for a fixed $h≥2$ and $R=⌈2\log p/\log t⌉$ has pairing error at most $(2R/t)^R≤p^{-2+2/A+o(1)}$ and remaining error $O_h((R/\sqrt p)^h)$. The use of Weil is on a squarefree polynomial of degree between one and $2R$, with at most $2R$ exceptional arguments. In the bound on $|a|>b=t^{-ν}$ the loss $t^{2Rν}≤p^{6ν}$ includes rounding $R$ to an integer. The relation graph deletes at most a fraction $p^{-τ+6ν+o(1)}$ of the rows, so the probability of missing $Np^{-τ/4}$ selected rows is at most $p^{-3τ/4+6ν+o(1)}≤p^{-τ/2}$ for large $p$.

## Fourier integral

For a regular tuple, let $V$ be a uniform random sign vector of length $m$. The empirical average of $\sin²(v_j·u)$ is at least half its fair average for large $p$, by the lower bound on each antipodal frequency. An explicit formula is
$$
 E\sin²(V·u)=\tfrac12(1-∏_k\cos(2u_k)).
$$
This vanishes exactly at the stated lattice peaks, with expansion $|w|²+O_m(|w|^4)$ at each peak in local torus coordinates. Hence the quadratic decay away from the peaks is uniform, with a constant depending just on $m$. The bound $|\cosh(a+iz)|≤\cosh(a)e^{-\sin² z/4}$ follows from $\cosh²(a)≤2$, valid uniformly since $mθ=o(1)$. The product of the real coshes is at most $e^{mtθ²/2+O_m(btθ²)}$ and $btθ²=O(t^{-ν}\log p)=o(1)$.

In the tail kernel the first power is $d=⌈θt⌉$, hence $|e^{-θd}|≤e^{-tθ²}$. The geometric bound is integrable after taking the minimum with $t+1$, giving normalized $L^1$ at most $O(\log(t+1))e^{-tθ²}$. Use the **product of the $L^1$ bounds** for every integral. For the exterior of all balls of radius $C_m\sqrt{(\log p)/t}$ this gives a bound
$$
 q^m(\log p)^{O_m(1)}p^{-c_m C_m²}.
$$
One can choose $C_m$ independent of $t,θ,p$. The peak balls then become disjoint for all sufficiently large $p$.

On each ball, after extraction of the separable phase, $|v·(θ\mathbf1+iw)|=O_m(\sqrt{(\log p)/t})$ ensures a single analytic logarithm near one. The exponent of the nonconstant Walsh products has magnitude $O_m(t^{-ν}\log p)≤t^{-ν/2}$ since $Aν/2>1$. At degree $L=⌈8\log p/(ν\log t)⌉$ the remainder is at most $e t^{-(L+1)ν/2}≤e p^{-4}$. The sum of absolute coefficients before integration is at most $(L+1)(1+C_m\log p)^L≤p^{8/(Aν)+o(1)}$. Normalizing by $q^m$ after integration adds at most $(\log p)^{O_m(1)}$. There are only $O_m(1)$ peaks. Thus the bound $p^{ν+o(1)}$ for the coefficient sum is sufficient. A phase depends on the tuple only through a product of one-row functions of modulus one. The monomials then expand into averages of products of bounded row functions. All expansions are finite and the integrated coefficients do not depend on which tuple is tested.

These checks yield the $p^{7ν+o(1)}$ bound for the error when extending from regular tuples to $U^m$. The other possible loss is the expectation of the contribution with a related pair. For each graph, leave isolated variables signed before taking absolute values. A graph with $v$ nonisolated positions contributes at most $(p^τ\sqrt{|V|})^v|W_y|^{m-v}$. Repeated labels and diagonal loops are covered by this count. Absorbing half of $|W_y|^m$ and using $E|V|^r≤N^r p^{o(1)}$ costs at most $N^m p^{1+2rτ-rη+o(1)}$ after summing over $y$. The exponent is at most $1-3rη/4≤-2$. No conditioning on a good size event is needed in the signed-moment expectation.

## Independent two-row check via binomial probabilities

For $t≤p^{η/4}$, the Walsh variance bound $4t²/N$ suffices. For larger $t$, the peak comparison is valid. The independent peaks are exactly $(π\mathbb Z)^2$, the common subset of the correlated peaks. On each such ball the extracted phases agree by parity, and the log-product difference is $O(b\log p+(\log p)^2/t)$ after removing phases. The remaining peaks have a coordinate at distance $π/2$ from $π\mathbb Z$, so the integral of $|H|$ in that coordinate gains the length of the projected ball, $O(\sqrt{(\log p)/t})$. This proves the claimed pair estimate.

A second derivation bypasses those lattice integrals in the variance proof. Fix rows with correlation $a$, $|a|≤b$. Absorb the first row signs into the independent random signs. Let $U,V$ be independent sign sums of lengths $n_±=t(1±a)/2$. The two scores are $U+V,U-V$. For $d,e≥θt$ of parity $t$ and at most $M=\sqrt{20t\log p}$, their joint probability is zero unless $(d+e)/2≡n_+\pmod 2$, in which case it is
$$
        P_{n_+}((d+e)/2) P_{n_-}((d-e)/2),\qquad
 P_n(k)=2^{-n}\binom n{(n+k)/2}.
$$
The other parity condition is automatic. For the correct parity and $n≥t/3$, the Stirling expansion uniformly for $|k|≤M$ gives
$$
 P_n(k)=\sqrt{2/(π n)}e^{-k²/(2n)}
             (1+O((\log p)^2/t)).
$$
This uses the logarithmic error $O(1/n+k²/n²+k^4/n³)$. Relative to $P_t(d)P_t(e)$ the joint mass on its permitted sublattice is
$$
      \frac{2}{\sqrt{1-a²}}
      \exp\Big(\frac{2ade-a²(d²+e²)}{2t(1-a²)}\Big)
           (1+O((\log p)^2/t))
      =2(1+O(b\log p+(\log p)^2/t)).
$$
Twice the sublattice indicator equals $1+(-1)^{(d+e)/2-n_+}$. The difference between the two parity classes of the one-dimensional tail is an alternating sum of decreasing binomial masses, bounded by the first mass $O((θ+t^{-1/2})q)$. The correction to the joint mass is consequently $O((θ²+1/t)q²)$. Removing scores above $M$ costs at most $2p^{-10}$ by marginal Chernoff, negligible relative to $q²$. This proves a uniform regular-pair relative error $O(b\log p+(\log p)^2/t)+O(p^{-8})$. For nonregular pairs the joint probability is at most $q$ and their fraction is $≤p^{-1+6ν+o(1)}$. The relative variance bound follows since $q≥p^{-1+η}$. This independent derivation accounts explicitly for the factor two in the local lattice probabilities.

## Random population proof

The singleton mean cutoff, pair pruning and characteristic cell probabilities in the population note use the same bounded-sign convention after completing the zero. For the one- and two-row size estimates, fixed prescribed signs can be handled after this completion. There are at most $t$ true zero sites in the sampled labels, a negligible deterministic loss since $t=p^{o(1)}$ and $N≥p^η$. With prescribed signs it is important that the previous count $h_d$ in the hypergeometric expansion counts previous occurrences of the **underlying** sign vector, so that a desired vector $v_d$ means cell $e_d v_d$ at step $d$. On every regular tuple each cell has frequency $2^{-m}(1+O_m(b))$, with $b=p^{-κ}$. Since $t/n=o(1)$ the constant factors are positive and the degree-$L$ truncation error is bounded by $O_m((C_mtb)^{L+1})$ for $L=⌈3/κ⌉$. The coefficient sum is $O_m((1+C_m t)^L)=p^{o(1)}$.

For the signed-sample extension, replacing sampling without replacement by independent draws in a probability upper bound costs at most $(1-O(t²/n))^{-1}$. The log generating function for a row of mean $u$ is at most $θ e_i u+θ²(1-u²)/2+O(θ³)$ per draw. Thus the exponent after thresholding is at most $-tθ²/2+td²/2+O(tθ³)$, where $d$ is the sign imbalance. Since $tθ³=o(\log p)$, the stated imbalance condition bounds this by $-tθ²/4+(η/4+o(1))\log p$. The exceptional-row loss is $O(N^{1/2}p^{η/4+o(1)})=O(Np^{-η/4+o(1)})$. The all-positive sample is generally outside this imbalance condition.
