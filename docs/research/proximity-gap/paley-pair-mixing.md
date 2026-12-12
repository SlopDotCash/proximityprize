# Paley cancellation from mixing ordered pairs

One side can have near-minimal additive energy **in every projective chart**, and the partner can be completely arbitrary. The sufficient hypothesis here is on a family of maps producing the first side. It does not require small doubling in any chart. All estimates concern the original Paley matrix including arbitrary vertex weights.

Let $p$ be an odd prime, $\Omega=\mathbb P^1(\mathbb F_p)$, and $P(a,b)=\chi([\tilde a,\tilde b])$ with fixed nonzero lifts. Write $X\subseteq\Omega$ with $x=|X|$ and let $g_1,\ldots,g_t$ be any list of projectivities. Put $A=\bigcup_i g_iX$. Let $\lambda$ be the Euclidean operator norm on the orthogonal complement of constants of the average of their permutation matrices on **ordered distinct pairs** of $\Omega$. For every $B\subseteq\Omega$ of size $n\ge1$ and every positive integer $k$ with $x^{2k}\ge p$,
$$
 \boxed{\displaystyle
       \left(\frac{\|P_{A,B}\|_{\mathrm{op}}}{\sqrt{txn}}\right)^{4k}
           \ll_k \frac1n+\frac1{\sqrt p}+\frac{\sqrt p\,\lambda}{n}.}    \tag{1}
$$
In particular, fix $\beta,\epsilon>0$. For $t$ independent uniform projectivities, with probability $1-o(1)$ this gives a power saving relative to $\sqrt{txn}$ **simultaneously** for all $X,B$ with
$$
              x,n\ge p^\beta,\qquad tn^2\ge p^{1+\epsilon}.             \tag{2}
$$
Whenever $|A|\gg tx$ this is a relative operator bound. One may choose a dense subset of $A$ and arbitrary bounded weights after all the maps are known.

Such families include the following sparse configurations for all sufficiently large primes, with sizes rounded down.

* Take $t=p^{1/5}$ and $x=p^{1/50}$. One can make $|A|=tx$ and in **every** projective chart delete $O(1)$ sites to make $A$ additively Sidon. The estimate holds against every partner of size at least $p^{41/100}$.
* Take $t=p^{7/20}$ and $x=p^{1/50}$. One can make $|A|=tx$ and in every projective chart have additive energy $2|A|^2+o(|A|^2)$ after omitting the pole. This includes the balanced problem against every partner of size $|A|$.

The Sidon assertion is for additive coordinates. A split or nonsplit multiplicative chart can align two maps by using the fixed points of their relative projectivity.

## Proof of the operator estimate

Use the complete Gram moment of [mixed participation](paley-mixed-participation.md#proof),
$$
     K(z,w)=x^{-1}\sum_{a\in X}P(a,z)P(a,w),\qquad
                     \sum_{z,w}|K(z,w)|^{4k}\ll_k p.
$$
For a set $Y$ of size $n$ put $D_Y=\|P_{X,Y}\|_{\mathrm{op}}/\sqrt{xn}$. Frobenius domination of the largest Gram eigenvalue and the power mean inequality give
$$
              D_Y^{4k}\le n^{-2}\sum_{z,w\in Y}|K(z,w)|^{2k}.
$$
Keep one row per label from the vertical stack of the matrices on $g_iX\times B$. Simultaneous projectivity changes only vertex signs. Thus the square of the normalized norm on the left of (1) is at most $t^{-1}\sum_i D_{g_i^{-1}B}^2$. Jensen and the last inequality bound the left side itself by
$$
             \frac1n+\frac1{n^2}\sum_{z\ne w} W(z,w)|K(z,w)|^{2k},
 \qquad
 W(z,w)=t^{-1}\sum_i \mathbf1_{z,w\in g_i^{-1}B}.
$$
Here $W$ is the adjoint averaging operator on the indicator of ordered distinct pairs from $B$. Its constant part has norm $n(n-1)/\sqrt{p(p+1)}$, and its orthogonal part has norm at most $\lambda n$. Cauchy gives (1).

For completeness let $U_i$ be the individual permutations restricted to the orthogonal complement of constants. They have mean zero by two-transitivity and norm one. Write $S=t^{-1}\sum U_i$. Expand $\mathbb E\operatorname{tr}((SS^*)^j)$ for a fixed positive integer $j$. Any index appearing exactly once kills the term by conditioning on the others. There are $O_j(t^j)$ remaining words and each trace is bounded by $p(p+1)$. Hence
$$
         \Pr(\lambda>p^\eta/\sqrt t)\ll_j p^{2-2j\eta}.
$$
Take $\eta=\epsilon/4$, $j>2/\eta$ and $k=\lceil1/(2\beta)\rceil$. This proves (2).

## The balanced example and simultaneous energy

Fix any $X$ and choose the maps independently and uniformly. If $M=tx\le p^{1/2-\sigma}$ for fixed $\sigma>0$, the images are disjoint with probability $1-O(M^2/p)$ by a union bound. Assume $M$ is polynomial in $p$. For any fixed projective chart $h$, count ordered nontrivial equalities of two sums of two labeled images, all finite in this chart. Cancel matching labels first. On disjoint images a nontrivial equality uses three or four distinct labels and all remaining coefficients are in $\{\pm1,\pm2\}$. We count these patterns even before enforcing disjointness. Denote the count by $Z_h$.

A prescribed equality using a fresh map has conditional probability $O(1/p)$ given all other maps. Indeed write this map followed by the chart as $R=h g_i$. Its pole is uniform. Except at the bounded number of poles at a specified input, the signed sum of its contributions is generically nonzero before postcomposition by a random affine map. More explicitly, if the sum of its coefficients is nonzero, a uniform output translation gives the estimate. If it is zero, choose coordinates making the participating inputs $a_j$ finite. The pole at infinity has probability $1/(p+1)$, and at finite pole $r$ the contributions sum to a uniform nonzero dilation times $\sum_j c_j/(a_j-r)$. This rational function is nonzero by distinct poles and has boundedly many zeros. The estimate follows even when the target sum from other maps is zero.

For a fixed integer $q\ge1$ this gives
$$
               \mathbb E Z_h^q\ll_q (M^4/p+x^3)^q.                    \tag{3}
$$
Indeed expose the equalities in order. A term using a new map costs at most $O(M^4/p)$ by the preceding estimate after conditioning on previously used maps and all but one new map. A term using only the $O_q(1)$ previous maps costs $O_q(x^3)$ pointwise since three labels and the map of the fourth determine that input uniquely. For three-site patterns the same argument uses two labels and the coefficient two is invertible. These conditional bounds are uniform in all earlier values, so iteration proves (3).

Whenever $x^3\le M^2 p^{-\sigma}$, Markov at $M^2p^{-\sigma/2}$ with $q>10/\sigma$ gives $Z_h=o(M^2)$ simultaneously over fewer than $p^3$ charts with probability $1-o(1)$. The trivial ordered coincidences contribute $2m^2-m$ for $m$ finite sites. This proves the second example on intersecting with the event of (2). In particular no positive-density subset in any additive chart can have bounded doubling, by Cauchy on the representation counts of its sumset.

## The smaller example and Sidon deletion

Now take $M=tx\le p^{1/4-\sigma}$ and choose $X$ independently as $x$ random finite input labels, initially with replacement. Repetitions have probability $O(x^2/p)$ and will be discarded. The labels of the final set are pairs of a map index and an input index.

Choose an integer $q>2/\sigma$. In any chart a sequence of $q$ nontrivial equalities each using a map not seen earlier has probability at most $(C M^4/p)^q$ of existing, by the preceding fresh-map estimate and a union bound, conditional on distinct inputs. This remains $o(1)$ after summing over the charts.

For the analogous assertion with fresh input indices, impose the following conditions on the maps.

1. No three distinct maps take some common source to one common image.
2. For two different maps $g_i,g_j$, at every rational fixed point of $g_jg_i^{-1}$ its multiplier is outside $\{\pm1,\pm2,\pm1/2\}$.

The first fails with probability $O(t^3/p)$ by counting sources and triples of maps. The second fails with probability $O(t^2/p)$ since for a uniform projectivity the probability of fixing a given point is $1/(p+1)$ and the derivative conditional on fixing it is uniform on the nonzero field elements, by an affine chart through infinity. Both errors are $o(1)$.

Fix such maps and any chart $h$. The contribution of a fresh input $z$ in an equality is a sum $\sum_i c_i h g_i(z)$ over distinct maps, with $c_i\in\{\pm1,\pm2\}$. It is a nonconstant rational function of bounded degree. Indeed at any pole at most two summands have a pole by condition 1. If two do, put $R=h g_i$. Then $h g_j$ is an affine function $aR+b$ since the relative map fixes infinity in this chart. The multiplier there is $1/a$, so condition 2 prevents cancellation of the two principal parts. This argument includes the pole at infinity. Consequently, conditional on the other inputs, a fresh input gives probability $O(1/p)$ for the equality. By the same union bound there is with high probability no sequence of $q$ equalities successively using fresh inputs in any chart.

Choose a maximal sequence successively using fresh map indices. In its chart every equality consequently uses only the at most $4q$ map indices seen. Independently choose a maximal sequence for fresh input indices. All equalities use only the at most $4q$ input indices seen. Delete the Cartesian product of these two index sets and the chart pole. This costs at most $16q^2+1$ sites per chart and kills every nontrivial equality. This proves the first example.

## Scope of the inverse implication

Under (2) and the stated spectral bound a rectangle of power-large bias cannot be dense in such a union. The [weighted replication obstruction](paley-weighted-replication.md#sample-inside-the-rectangle) explains why one cannot simply force this representation at all scales. In any hypothetical biased rectangle one may keep the bias up to negligible loss on sufficiently thin restrictions in which no polynomial-size template and polynomial-size family of projectivities cover a positive fraction at bounded average multiplicity. These restrictions can still have Sidon additive structure. Thus (1) certifies some sparse low-energy configurations and does not prove the unrestricted claim.

## A deterministic sparse family against every partner

Translations provide a distinct deterministic consequence. Let $T\subseteq\mathbb F_p$ have size $t$ and take the maps $x\mapsto x+a$ for $a\in T$. The averaging operator on ordered distinct pairs now has nonconstant invariants, so (1) itself is ineffective. Instead on pair differences use the exact identity
$$
      t^2\|W\|_2^2=\sum_{s}r_T(s)r_B(s)(r_B(s)-1),
      \qquad r_U(s)=|U\cap(U+s)|,
$$
for an affine partner $B$. If $r_T(s)\le D$ for every nonzero $s$, the right side is at most $tn^2+Dn^3$ by $\sum r_B=n^2$. The same Cauchy step thus gives
$$
    \left(\frac{\|P_{X+T,B}\|_{\mathrm{op}}}{\sqrt{txn}}\right)^{4k}
          \ll_k \frac1n+\sqrt{\frac p{tn^2}+\frac{pD}{t^2n}}.          \tag{4}
$$
For a different condition on $T$, let $F=\max_{\xi\ne0}|\widehat{\mathbf1_T}(\xi)|^2$ using unnormalized additive Fourier transforms. Then
$$
 t^2\|W\|_2^2\le\sum_s r_T(s)r_B(s)^2\le t^2 n^3/p + F n^2.
$$
Indeed $r_B^2$ has nonnegative Fourier transform by convolution, its zero coefficient is at most $n^3$ and the sum of its coefficients is $pn^2$. This gives the variant of (4) with radicand $1/n+pF/(t^2n^2)$.

Here is an explicit example for the original operator. For odd primes $q$ take
$$
     D_q=\{2qj+(j^2\bmod q):0\le j<q\}.
$$
As in the [sum of translates construction](paley-sums-of-translates.md), equality of nonzero integer differences first recovers the index difference, then the index sum modulo $q$, hence both indices. Take primes $r\asymp p^{1/50}$ and $s\asymp p^{7/20}$, put $X=D_r$, $T=4r^2 D_s$ and $A=X+T$ modulo $p$. All sums of two elements of $A$ lie below $16 r^2s^2<p$ before reduction, and their low digits from $X+X$ lie below $4r^2$. Consequently $|A|=rs$ and its additive energy is exactly $(2r^2-r)(2s^2-s)$. With $x=r,t=s,D=1$, (4) saves a power on this explicit low-energy $A$ against **every** partner of size at least $p^{1/3}$. The two denominators in the radicand have respective exponents at least $7/20+2/3>1$ and $7/10+1/3>1$. Unlike the two-template shift moment, this argument imposes no structure on the partner.
