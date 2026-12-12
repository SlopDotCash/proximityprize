# A biased rectangle forces two approximate eigenvectors in almost every pencil

The [paired-product lines](paley-paired-products.md) of a rectangle can be grouped by a **uniform point of the pair plane**, independently of the rectangle. Keep all lines through this point, a pencil. This gives two weighted graphs constructed by incidence alone. Their vertex signs come from a quadratic polynomial. Above size $p^{1/3+ε}$, a persistent bias yields a subrectangle of sizes $p^{α+o(1)}$ on which it forces those signs on **both graphs** to be nearly balanced approximate eigenvectors at a common positive eigenvalue. The relevant eigenspaces have dimension smaller than the vertex count by a power of $p$.

The [sampled-involution estimates](paley-paired-involutions.md) concern how one line acts on the whole rectangle. Here we keep the actual pairs incident to each line, transfer the signed sum and its **individual vertex contributions**, and only then ask for a spectral estimate. This is a necessary condition for an obstruction, with an open cancellation step. The variance and polynomial identities are in [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPencilVariance.lean) with the affine incidence counts as inputs to the variance. The [vertex calculation](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPencilVertices.lean) gives the matching cost and summed variance, local box Cauchy inequality and deletion step. The application of incidence bounds and the spectral conclusions are written arguments. The [finite probe](../../../scripts/probes/probe_paley_pencil_variance.py) checks the polynomial signs, direction corrections, local box counts and variance costs on 84 rectangles with 38,676 centers, including 133 vertical lines among 3,311 active lines.

## The graphs

Let $p$ be an odd prime and $A,B⊂𝔽_p$ disjoint of sizes $m,n≥2$, with $N=\max(m,n)≤√p$. Write $P_{ab}=(a+b,ab)$ and likewise for $P_{cd}$. For ordered $a≠b$ from $A$ and ordered $c≠d$ from $B$ let $ℓ$ be the line through $P_{ab},P_{cd}$ and put
$$
 η_{abcd}=χ((c-a)(d-a)(c-b)(d-b)).
$$
For a uniform $R=(s,t)∈𝔽_p^2$ define the symmetric matrix $G_A(R)$ with zero diagonal by
$$
 G_A(R)_{ab}=\#\{(c,d)∈B^2:c≠d,\ R∈P_{ab}P_{cd}\}\quad (a≠b),
 \qquad D_A=(m-1)n(n-1)/p .
$$
Define $G_B,D_B$ by exchanging the sides. Thus $D_A$ is the expected degree at each vertex. The matrices use no character evaluations. In matrix products below, restrict a vector to the vertices on the side in question. Set
$$
 Q_R(x)=x^2-sx+t,\qquad v_x=χ(Q_R(x)).
$$
For $R=(1-u)P_{ab}+uP_{cd}$, direct multiplication gives
$$
 Q_R(a)Q_R(b)=u^2(c-a)(d-a)(c-b)(d-b),\qquad
 Q_R(c)Q_R(d)=(1-u)^2(c-a)(d-a)(c-b)(d-b).
$$
These identities include vertical lines. Except when some vertex color is zero, every retained draw satisfies $v_av_b=v_cv_d=η_{abcd}$. The exceptional probability is at most $(m+n)/p$, since $Q_R(x)$ is uniform at each fixed $x$. For distinct vertices the two values are independent, because the two affine forms have independent linear parts. Hence the mean square of the average color on $A$ is at most $1/m$, and likewise on $B$.

## Signed transfer at every vertex

Let $g_a(R)$ be the degree of $a$ in $G_A$, and let $h_a(R)$ be the sum with each incident ordered draw weighted by $η_{abcd}$, keeping $a$ in the first position. Define
$$
 λ_a=\frac{∑_{b≠a,c≠d}η_{abcd}}{(m-1)n(n-1)}.
$$
Off the zero-color event, $h_a(R)=v_a(G_Av)_a$. With $C=4096$ and $L=\log_2(2N)$, each of the following mean squared errors is at most $8C N^4 L/(p m D_A^2)$.
$$
 E_R\frac1m∑_a (g_a(R)/D_A-1)^2,\qquad
 E_R\frac1m∑_a (h_a(R)/D_A-λ_a)^2.                           \tag{1}
$$
The same holds for $B$. In the balanced case these bounds are $O(p\log N/N^3)$.

Indeed for any real line weights $w_ℓ$ the exact identity is
$$
 E_R\left(∑_{ℓ∋R}w_ℓ-\frac1p∑_ℓ w_ℓ\right)^2
 =\frac1p∑_ℓ w_ℓ^2-\frac1{p^2}∑_{d}\left(∑_{ℓ∥d}w_ℓ\right)^2,            \tag{2}
$$
where $d$ ranges over directions, including the vertical direction. Distinct nonparallel lines intersect once, parallel distinct lines never, and a line contains $p$ points. Expanding the square gives (2). In particular dropping the direction term works even for signed weights.

Let $i_ℓ,j_ℓ$ be the numbers of **unordered distinct** pairs from $A,B$ with pair points on $ℓ$ and put $k_ℓ=i_ℓ+j_ℓ$. There are at most $N^2$ points in total and at most $2N$ on a line. For the latter, a vertical line fixes a sum and a nonvertical line $t=hs+k$ fixes $(a-h)(b-h)=k+h^2$. When the right side is zero, every pair contains $h$, so such a line cannot meet both pair sets. In particular each line meeting both sets is a matching within each side.

For clarity, [Lewko, Theorem 1, page 2](https://arxiv.org/pdf/2609.27023#page=2) bounds incidences of $M$ points with $H$ distinct affine lines over the prime field by $3(MH)^{2/3}+M+H+MH/p$. Thus the number $H$ with $k_ℓ≥z$, $z≥2$, is at most $512N^4/z^3$. For $z<4$ use point pairs. For $z≥4$ and $H≥N$, use $zH/2≤4(N^2H)^{2/3}$, since $N^2≤p$. For $0<H<N$ use $z≤2N$. Summing over $[z,2z)$ with $z=2,4,8,\ldots≤2N$ gives
$$
 ∑_{ℓ:k_ℓ≥2} k_ℓ^3 ≤ C N^4 L .
$$
For each vertex $a$ take as $w_ℓ$ its contribution from that line, signed or unsigned. Its magnitude is at most $2j_ℓ$ on the $2i_ℓ$ participating vertices and zero elsewhere. Thus $∑_a∑_ℓ w_ℓ^2≤8C N^4 L$, proving (1). Also, when $R$ avoids all pair points, each unordered pair $a,b$ is on just one line through $R$. Therefore
$$
 E_R\left[\mathbf1_{R\text{ avoids pair points}}\operatorname{tr}(G_A(R)^2)\right]
 ≤\frac{8}{p}∑_ℓ i_ℓ j_ℓ^2≤\frac{8C N^4 L}{p}.               \tag{3}
$$
The zero-color exclusion already removes all pair points.

### The total transfers below the vertex threshold

For $m=n=N$ let $W(R)=∑_a h_a(R)$ and $W_0=∑_{a≠b,c≠d}η_{abcd}$. For any cutoff $K≥2$,
$$
 E_R |pW(R)-W_0|/N^4 ≤2CL/K+\sqrt{CpKL}/N^2.             \tag{4}
$$
A line has at most $4i_ℓj_ℓ≤k_ℓ^2$ draws. Lines with $k_ℓ>K$ cost at most $CN^4L/K$ in absolute mass, both in the full sum and in the scaled pencil sum in expectation. For the rest the squared weights sum to at most $CKN^4L$. Apply (2) and Cauchy. This holds for real draw weights bounded by one in absolute value. For other bounded weights multiply the right side by their supremum norm. For $N≥p^{1/4+ε}$ take $K=(N^4/p)^{1/3}$ for a power saving. In this smaller range degrees can be too low for a meaningful expansion test.

## Forcing a common approximate eigenvalue

Suppose along a sequence of primes a disjoint $N_0$ by $N_0$ rectangle has absolute mean $δ=p^{-o(1)}$, with $N_0=p^{α+o(1)}≤√p$ and $1/3<α≤1/2$. Larger or overlapping input sets can be reduced to this setting when both sizes exceed $p^{1/3+ε}$ by [disjoint sampling](paley-paired-products.md#the-rectangle-and-the-row). The following selection uses no field estimates. Include repeats in the full box sum
$$
 T(A,B)=∑_{a,b∈A,c,d∈B}η_{abcd}
       =∑_{a,b∈A}\left(∑_{c∈B}χ((c-a)(c-b))\right)^2.
$$
Its normalized value on the original rectangle is at least $δ^4$ by two applications of Cauchy. Choose $0<θ<1$ tending to zero so slowly that $\log(1/δ)=o(θ\log p)$. Maximize $T/(mn)^{2-θ}$ over nonempty subrectangles. On a maximizing pair write $d_0=T/(mn)^2$. Then $d_0≥δ^4$ and $mn≥N_0^2 δ^{4/θ}$, so each side still has size $p^{α+o(1)}$.

Let $T_a$ denote the contribution with first vertex $a$ and $x_a=mT_a/T$. These numbers are nonnegative with mean one. For every $X⊆A$,
$$
 \frac{∑_{a∈X}T_a}{T}≤\sqrt{T(X,B)/T}≤(|X|/m)^{1-θ/2}.
$$
The first inequality is Cauchy on the two vectors indexed by $(c,d)$ of sums over $X$ and over $A$. The second is maximality. In decreasing order $x_{(i)}≤(m/i)^{θ/2}$, whence
$$
 \frac1m∑_a(x_a-1)^2≤\int_0^1 u^{-θ}\,du-1=\frac{θ}{1-θ}.
$$
Also $x_a≥1-θ/2$ for every vertex. Indeed deleting $a$ gives $T(A∖\{a\},B)=T-2T_a+n^2≤(1-1/m)^{2-θ}T$. Use $(1-z)^{2-θ}≤1-(2-θ)z+z^2$ on $[0,1]$ and $T≤m^2n^2$. The scalar inequality follows from $(1-z)^{1-θ}≤1-(1-θ)z$ by concavity and multiplication by $1-z$. Removing the repetitions from $d_0x_a$ changes the mean by at most $2/m+2/n$, so
$$
 \frac1m∑_a(λ_a-d_0)^2=o(d_0^2).
$$
All these statements hold simultaneously with the sides exchanged.

By (1) and Markov, with probability $1-o(1)$ over $R$ both graphs have relative root mean square degree error $p^{-Ω(1)}$ and both palettes are balanced to $p^{-Ω(1)}$ in mean. On the same event, writing $v_A$ for the restriction to $A$,
$$
 \frac{\|(G_A/D_A)v_A-d_0v_A\|_2}{√m}=o(d_0),
 \qquad
 \frac{\|(G_B/D_B)v_B-d_0v_B\|_2}{√n}=o(d_0).            \tag{5}
$$
Indeed the signed degree errors in (1) are power small and the colors are nonzero. At all but a power-saving proportion of vertices the fraction of incident edge weight going to the same color is at least $1/2+(1-o(1))d_0/2$ by the pointwise lower bound on $x_a$. These conclusions hold also after conditioning on either split or nonsplit quadratic $Q_R$ with distinct roots, since the discriminant $s^2-4t$ is uniform.

By (3), outside an additional event of probability $o(1)$, each normalized matrix has squared eigenvalues summing to at most $p^{1-2α+o(1)}$. Thus its eigenspace sum for eigenvalues in $[d_0/2,3d_0/2]$ has dimension at most $p^{1-2α+o(1)}$. Equation (5) puts all but $o(1)$ of the corresponding unit color vector's squared norm in this subspace by the spectral theorem. The dimension is a power smaller than either vertex count. The subspace is chosen from the incidence graph once $d_0$ is specified. Its dependence on $R$ matters, since a subspace fixed before $R$ would capture in expectation at most its dimension divided by the vertex count by pairwise independence.

## How much dependence on the pencil is necessary?

For any fixed rank-$k$ orthogonal projector $Π$ on the $m$ coordinates of $A$, with $k≤m/4$, we have
$$
 \Pr_R\big(s^2≠4t,\ v_A^TΠv_A≥m/2\big)≤64k/m^2 .         \tag{6}
$$
This improves the first-moment estimate by a factor of order $m$. The extra input is the [squarefree fourth moment and the sum of the two second moments](paley-parity-check.md#the-fourth-moment-for-signed-weights). Here are the details.

Use a uniform squarefree homogeneous binary quadratic up to scale, and let $z$ be its sign vector on the $p+1$ projective labels with fixed lifts. A change of representative only flips a global sign. There are $p^2$ classes, of which $p^2-p$ have a monic quadratic representative in the affine chart. Those representatives are exactly the $Q_R$ with $s^2≠4t$. Thus for this event the original probability is bounded by the full squarefree probability, since both denominators are $p^2$. Every such $z$ sums to zero. Extend any real symmetric matrix $W$ on $A$ by zero and set $C=HWH$ for $H=I-J_{p+1}/(p+1)$. Then $z^TWz=z^TCz$ and
$$
 E(z^TCz)=(1-p^{-2})\operatorname{tr}C,\quad
 E(z^TCz)^2=(\operatorname{tr}C)^2+2\operatorname{tr}(C^2)
 -\frac{(p+1)(2p+1)}{p^2}∑_x C_{xx}^2.                   \tag{7}
$$
For the second formula contract (4) of the linked calculation against $C_{ij}C_{kl}$ and divide by $p^2$. Every term with a free index vanishes by centering. The three pairings give the first two terms and equality of all four indices gives the diagonal subtraction. For the first formula diagonalize $C$ on the centered subspace and use the linked second moments.

At $W=Π$, the eigenvalues of $C$ are in $[0,1]$ and its rank is at most $k$. The variance in (7) is at most $2k+2k^2/p^2≤4k$. The mean is at most $k$. Chebyshev proves (6). Thus a list of projectors fixed before drawing $R$, each of rank at most $k=p^{1-2α+o(1)}$, needs at least $p^{4α-1-o(1)}$ entries to capture even half the squared norm on a positive fraction of pencils. This applies to approximating the spectral projectors in (5) to operator error at most $1/4$, with adaptive selection from the list.

There is a version testing **only the signed sum** above the lower threshold $α>1/4$. If $W$ has zero diagonal then $|\operatorname{tr}C|=|∑_{i,j}W_{ij}|/(p+1)≤m\|W\|_F/(p+1)$. By (7), $E(z^TWz)^2≤3\|W\|_F^2$. For $m=n=N$ and any fixed list of $q$ such matrices with $\|W\|_F^2≤F^2$, Cauchy therefore gives
$$
 \frac p{N^4}E_R\left[\mathbf1_{s^2≠4t}\max_W|v_A^TWv_A|\right]
 ≤\frac{p\sqrt{3q}F}{N^4}.                             \tag{8}
$$
By (3) actual graphs have $F^2≤p^{o(1)}N^4/p$ outside a vanishing fraction of pencils, taking a slowly growing factor in Markov. At this budget (8) saves a power for $q≤p^{4α-1-ε}$. But (4) and the box inequality give normalized signed sum at least $(1-o(1))δ^4$ on almost all pencils when $δ=p^{-o(1)}$, since removing repeated pairs costs at most $2/N$. Thus even approximation of this one scalar at error $o(δ^4)$ on a positive fraction of pencils would require $q≥p^{4α-1-o(1)}$.

A way to seek cancellation is to build a small list before $R$ and approximate only the quadratic test, allowing the full graphs to differ. Simply splitting the partner set into two independent samples does not give independent projectors. Both samples still query the same lines through $R$. Replacing $R$ by an independent center makes (6) applicable but destroys the two identities coupling the vertex signs to the incident edges.

The [resampling argument](paley-pencil-resampling.md) also treats averages over arbitrary partitions of the centers and low-degree rational changes of center.

## The missing bound

For $J_m$ the all-ones matrix, (5) and balance imply
$$
 \left\|G_A/D_A-J_m/m\right\|_{\rm op}≥(1-o(1))d_0
$$
and similarly on $B$. For example, it would suffice in this size range to bound one of the two centered norms by an inverse power of the field size on a fixed positive fraction of pencils for every pair of prescribed sets of these sizes. Indeed a failure of any power bound for rectangle discrepancy would supply a sequence with the stated subpower bias and hence (5). One can target the actual quadratic signs instead of the whole operator norm. The argument gives no independence between the colors and the graph of the same pencil. Neither (2) nor the small relative dimensions control this alignment. It also leaves the regime of both sizes below $p^{1/3}$ unresolved.

## Translation of the center and its exact Fourier energy

Here take $m=n=N$ and use all $M=N^2(N-1)^2$ ordered distinct-pair draws. Keep the graph at $R$ but use both colors at $R+w$ for a fixed translation $w∈𝔽_p^2$. Write
$$
 C(w)=\frac pM E_R∑_{a,b∈A}G_A(R)_{ab}Q^*_{R+w}(a)Q^*_{R+w}(b),
 \qquad Q^*_R(x)=χ(Q_R(x)).
$$
For each one-dimensional direction $D$ let $L_D=E_{\rm draw}\,η\mathbf1_{ℓ∥D}$ and $L=∑_D L_D$. Then
$$
 C(w)=∑_D L_D(\mathbf1_{w∈D}-1/p).                       \tag{9}
$$
Indeed each draw contributes its mean translated color product along $ℓ$. In the parameter $u$ above, both factors before applying $χ$ are linear with nonzero leading coefficients of product sign $η$. They have the same root exactly when the translated line still contains $P_{ab}$, equivalently $w∈D$. The complete sum is then $(p-1)η$. Otherwise it is $-η$, by changing variables to the ratio of the two linear factors, which takes every field value except the ratio of their leading coefficients exactly once off its pole. Thus $C(0)=(1-1/p)L$. For $w≠0$ we have $|C(w)|≤1/(N-1)+1/p$, because a direction specifies just one line through each first pair and at most $N$ ordered second pairs can lie on it by the matching property.

Use probability normalization for the Fourier transform on the translation plane. At $ξ≠0$ the coefficient is $L_{ξ^⊥}/p$ by orthogonality, and the constant coefficient vanishes. Consequently
$$
 E_w|C(w)|^2=\frac{p-1}{p^2}∑_D |L_D|^2
 \ll \frac{\log(2N)}{pN^2}.                               \tag{10}
$$
For each direction use $M|L_D|≤∑_{ℓ∥D,k_ℓ≥2}k_ℓ^2$. Its square is at most $N^2∑_{ℓ∥D,k_ℓ≥2}k_ℓ^3$ by Cauchy and the partition of all pair points by parallel lines. Sum the cubic estimate used in (1). Inverting at zero by Cauchy only gives $|L|\ll\sqrt{p\log(2N)}/N$. The energy controls off-center translations but still permits coherent signs across directions.
