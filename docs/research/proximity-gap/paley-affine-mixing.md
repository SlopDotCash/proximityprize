# Dispersion under independent affine interpolation

For an odd prime $p$ put $F(x,z,h)=x+h(z-x)$. The three inputs below are independent and their distributions can be chosen adversarially, including three draws from one prescribed set. We prove a power saving against **every polynomial-sized partner** for the distribution of $F$ with flat input sizes above $p^{2/7+ε}$. For every smaller fixed positive exponent a bounded-depth tree of the same operation suffices. This is a written argument. It gives an obstruction to transporting a large Paley bias through independent affine replication. It does not identify the sign of the interpolation with the signs at its endpoints.

## Finite concentration estimate

Suppose $X,Z,H$ are independent field variables, with atom bounds $1/n,1/n,1/l$ respectively, for integers $2≤n≤\sqrt p$ and $1≤l≤p$. For any $W⊆\mathbb F_p$ of size $m≥n$,
$$
 \Pr(F(X,Z,H)∈W)
 \ll \frac1n+\frac{1}{\sqrt l}
       \left(\frac mn\right)^{2/3}
       (1+m²/p)^{1/6}\sqrt{\log(2p)}.                    \tag{1}
$$
All constants are absolute. The interpolation parameter set need not be an interval or have bounded doubling.

It suffices to treat uniform distributions on $n,n,l$ points. A distribution with atoms at most $1/n$ is a convex combination of uniform $n$-point laws: whenever two coordinates are strictly between zero and the cap, vary them in opposite directions to split into distributions with more saturated coordinates; a single fractional coordinate is impossible. Apply this separately to each variable. Write $A$ for the union of the first two supports so $n≤|A|≤2n$, and $L$ for the third support. A coincidence $X=Z$ costs at most $1/n$.

Let $g$ run through affine maps of nonzero slope and $k_E(g)=|E∩g^{-1}E|$. By [Lewko, Theorem 1](https://arxiv.org/pdf/2609.27023#page=2), for $e=|E|$,
$$
             ∑_{g:k_E(g)≥2} k_E(g)^3
       \ll e^4 (\log(2p)+e²/p).                           \tag{2}
$$
Indeed $∑_g k_E(g)(k_E(g)-1)=e²(e-1)²$ by uniqueness of the affine map on two distinct points. Occupancies $2≤k≤2(1+e²/p)$ contribute $O(e⁴(1+e²/p))$. For $j>2(1+e²/p)$, if $M$ maps have occupancy $≥j$, the incidence bound on $E²$ gives $jM/2≤3(e² M)^{2/3}+e²$. For $M≥e$ this implies $M≤512 e⁴/j³$, and for $M<e$ the same follows from $j≤e$ whenever $M>0$. Summing over dyadic intervals gives (2).

Define $r(a)$ as the number of triples $(x,z,w)∈A²×W$ with $x≠z$ and $(w-x)/(z-x)=a$. Then
$$
 ∑_a r(a)^2=∑_g k_A(g)(k_A(g)-1) k_W(g)
   \ll n^{8/3}m^{4/3}(1+m²/p)^{1/3}\log(2p).            \tag{3}
$$
The equality is exact even at $a=0,1$. Given two triples of the same ratio, the unique affine map matching $x,z$ matches $w$ also. For the inequality use Hölder on the maps with $k_A≥2$, taking powers $3/2$ and $3$. On this domain the maps with $k_W=1$ contribute only $O(n^4)$ to the third moment of $k_W$, since their number is bounded by the second factorial moment of $k_A$. This is absorbed by $m^4$. Use (2) for the other terms. Now $∑_{a∈L}r(a)≤\sqrt{l∑ r(a)^2}$, and dividing by $n²l$ proves (1).

## One step at the balanced exponent $2/7$

Fix $0<α≤1/2$ and take $n=l=⌊p^α⌋$. At $m=⌈p^b⌉$, $α≤b≤1$, the second term of (1) is
$$
                p^{(2/3)b-(7/6)α+(2b-1)_+/6+o(1)}.       \tag{4}
$$
Thus whenever
$$
                   α≤b<\min(7α/4,\,1/6+7α/6),
$$
the output distribution puts at most $p^{-c}$ on **any** $m$ labels for some $c=c(α,b)>0$. Equivalently, deleting the $m$ largest atoms loses at most $p^{-c}$ mass and leaves all atoms at most $1/m$. The conclusion also holds for independent inputs with larger supports and the same atom bounds.

For $α>2/7$ choose $b>1/2$ in this interval. For arbitrary complex coefficients $d_y$ with $|d_y|≤1$ on an arbitrary $B$ of size $s≥p^β$, $β>0$, one has
$$
        E\left|s^{-1}∑_{y∈B} d_y χ(F(X,Z,H)-y)\right|\ll p^{-δ}        \tag{5}
$$
for some $δ=δ(α,β)>0$. Indeed the complete $2r$-moment of the normalized sum is at most $(2r-1)!!p/s^r+O_r(\sqrt p)$ by expansion. For even multiplicities use the pairing bound. For other terms use the [complete Weil bound](https://arxiv.org/pdf/2610.27510#page=7) on the squarefree odd part and correct the at most $2r$ roots. Taking $r≥1/(2β)$ makes the moment $O_r(\sqrt p)$. The deleted outputs cost at most $p^{-c}$, and Hölder bounds the remaining mean by $O_r((\sqrt p/m)^{1/(2r)})$. This also proves (5) after weighting each generating triple by any complex number of modulus at most one, including the original cubic test divided by three, and taking the absolute value outside.

## Iteration for all positive starting exponents

At a layer of independent inputs with atom bounds $p^{-α}$, $α≤2/7$, take $b=3α/2$ in (4), giving a loss $p^{-α/6+o(1)}$. One can truncate the output without renormalizing. To check this directly for measures of mass at most one, fill each up to total mass one without exceeding the input cap, then apply (1). Keep only the light output atoms of the subprobability measure. Their maximum mass is at most $p^{-b}$ and the extra lost mass is $p^{-α/6+o(1)}$. If each input has already lost mass at most $e$, the combined loss before the next deletion is at most $3e$.

Starting from $0<α≤2/7$, repeat until $α_j=(3/2)^j α>2/7$. Then $α_j≤3/7$. One last step and (5) work. All draws in distinct branches are independent. The depth is $1+j=O(1+\log(1/α))$ and all error exponents remain positive at fixed $α,β$. If the initial exponent exceeds $1/2$, use the bound at $1/2$. Thus any polynomial-sized $U$ yields a distribution on a bounded-depth affine expression in independent members of $U$ whose Paley discrepancy against every polynomial-sized partner, even with bounded weights, has a power saving.

For example, a transfer identity that retained bias $p^{-o(1)}$ across one such step from arbitrary $n=p^{α+o(1)}$ sets with $α>2/7$, or across this many steps from smaller polynomial sizes, would prove discrepancy. Multiplicativity alone does not give the identity. The difference to the partner is a sum of two terms, and holding a partner fixed in the interpolation eliminates independence. Over a square field three subfield inputs never leave the subfield and (1) fails at $n=l=m=\sqrt p$ with $p$ interpreted as field order.

## Conditioning on the positive cubic bit gives a threshold of $1/5$

Let $U$ have $n=p^{α+o(1)}$ labels, $1/5<α≤1/2$. Choose a uniform ordered distinct triple $(a,b,c)$ from any collection $\mathcal T$ with $|\mathcal T|≥n³p^{-o(1)}$. One relevant choice is the triples of **positive** genuine cubic-residue score. This collection always meets the size condition if the one-set score is at least $p^{-o(1)}(n)_3$, since each positive score is one. Take
$$
             H=(b-a)/(c-a)
$$
and use independent $X,Z$ from $U$, independent of the generating triple. This law of $H$ satisfies
$$
            \|\Pr(H=\cdot)\|_2≤p^{o(1)}/n
$$
by [ratio dispersion](paley-ratio-dispersion.md). Indeed each class count is bounded by the unrestricted count with sum of squares $O(n^4\log p)$. The endpoint law can also be taken from an arbitrary second set of the same size.

In (1) replace $1/\sqrt l$ by the actual $\ell²$ norm of this law, by applying Cauchy directly to $∑_a\Pr(H=a)r(a)$ in (3). At $m=p^{b+o(1)}$ the exponent in (4) becomes
$$
                        2b/3-5α/3+(2b-1)_+/6 .
$$
This is negative whenever $α≤b<\min(5α/2,1/6+5α/3)$. Hence for $α>1/5$ we can take $b>1/2$ and conclude (5). If $n$ exceeds $\sqrt p$ slightly at $α=1/2$, replace the triple estimate by (2)–(3) with $A=W=U$, costing $p^{o(1)}$ only. The same minor enlargement is permitted in the endpoint estimate. Conditioning on any prescribed event of probability $p^{-o(1)}$ in the **whole five-label draw** preserves the bound, since (5) controls a nonnegative integrand.

This gives a quantitative limit on identifying the image with an original biased point. For any coupling of $(a,b,c,X,Z)$ with density at most $p^{o(1)}$ relative to the displayed independent law, the image still satisfies (5). More generally if $r>1$ is fixed and the density has $L^r$ norm $p^{o(1)}$, Hölder against the integrand bounded by one preserves a power saving with exponent $δ(1-1/r)-o(1)$. The exact identity $F(a,c,H)=b$ is available under the coupling $X=a,Z=c$, but that event has probability $1/n²$ in the independent draw. Its conditional density has $L^r$ norm $n^{2(1-1/r)}$, outside this regime. This explicitly isolates a failed transfer of the positive one-set statistic.

## What survives when one endpoint is identified?

Take independent uniform $a,b,c,z∈U$, omitting coincidences with $a$ for the other three. Set
$$
      Y=a+(b-a)(z-a)/(c-a).
$$
This couples one endpoint to the ratio triple. For $n=p^{α+o(1)}$ with $1/3<α≤1/2$, for all but a power-saving fraction of $a∈U$, the conditional law of $Y$ given $a$ satisfies the same conclusion as (5), simultaneously for every polynomial-sized partner. The partner and its coefficients can be chosen after observing $a$.

Indeed let $s_a(h)$ count the pairs $b,c∈U∖\{a\}$ with $(b-a)/(c-a)=h$. For $h≠0,1$ the lines $y=h x+(1-h)a$ are distinct as $(a,h)$ varies. Each contributing line has occupancy at least two in $U²$ because it also contains $(a,a)$. Thus $∑_{a,h}s_a(h)^3≤n^{4+o(1)}$ by (2), including $h=1$ separately since $s_a(1)=n-1$. As $∑_{a,h}s_a(h)≤n³$, Cauchy gives $∑_{a,h}s_a(h)^2≤n^{7/2+o(1)}$. Thus the conditional law of $(b-a)/(c-a)$ has mean squared $\ell²$ norm over $a$ at most $n^{-3/2+o(1)}$. The conditional law of $Y$ is an average over $z$ of affine copies of that law, so its squared norm satisfies the same estimate. Choose $1/2<b_0<3α/2$. By Cauchy the expected maximal mass on any $p^{b_0}$ labels is at most $p^{b_0/2-3α/4+o(1)}$. Markov gives the required typical conditional smoothness; truncate and use the complete moment as before.

The transfer to the original problem fails in a specific place. We have
$$
 E[χ(Y-a)\mid a]=\left(\frac1{n-1}∑_{b∈U∖\{a\}}χ(b-a)\right)^3.
$$
Thus an original row of high bias retains it to the third power. But the partner is the singleton $a$ chosen by the conditioning. The two other exact identities in [the three-target construction](paley-four-target-rigidity.md#without-a-common-row-factor-three-is-sharp) use labels internal to the same draw. The averaged gain does not cover these correlations.
