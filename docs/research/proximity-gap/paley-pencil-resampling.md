# Resampling centers of the paired-product pencil

Two ways to make the sign test less dependent on the center have quantitative costs. Averaging the incidence graph inside arbitrary buckets requires at least $N^3p^{-1/2-o(1)}$ buckets to keep a subpower signal. Replacing the center of the colors by a nonidentity rational map of degree $d$ with nonzero Jacobian gives signed correlation $O(d/N)$. Both calculations hold for arbitrary input sets. They do not bound the original diagonal correlation.

## Notation

Use the [pencil graphs and vertex signs](paley-pencil-variance.md) for disjoint $N$-sets $A,B$ in $𝔽_p$, $2≤N≤√p$, $p$ odd. Write $R=(s,t)$ and $Q_R(x)=x^2-sx+t$. There are $M=N^2(N-1)^2$ ordered draws $a≠b$ in $A$, $c≠d$ in $B$. A draw selects the line $ℓ$ joining $P_{ab}=(a+b,ab)$ to $P_{cd}=(c+d,cd)$. Write $i_ℓ,j_ℓ$ for the unordered distinct pair counts from the two sides on this line and $k_ℓ=i_ℓ+j_ℓ$. The unsigned graph and the sign test, indexed by **unordered** first pairs $e=\{a,b\}$, are
$$
 F_{R,e}=∑_{ℓ∋P_{ab}}2j_ℓ\mathbf1_{R∈ℓ},
 \qquad W_{R,e}=χ(Q_R(a)Q_R(b)).
$$
The original signed scalar is $Z_R=(2p/M)∑_e W_{R,e}F_{R,e}$. Its expectation equals $(1-1/p)E_{\rm draw}η$ for the box sign $η=χ((c-a)(d-a)(c-b)(d-b))$. If the rectangle has absolute bias $δ$, then $E_{\rm draw}η≥δ^4-4/N$ by the full box inequality and deletion of repeats. For $N≥p^{1/4+ε}$, (4) of the pencil argument gives $Z_R≥(1-o(1))δ^4$ for almost all centers whenever $δ=p^{-o(1)}$.

## Arbitrary buckets of centers

Let $H$ be any doubly stochastic matrix on the $p^2$ centers with real rank at most $q$. It can be chosen after seeing the entire instance. In particular averaging separately within each part of an arbitrary partition into $q$ buckets qualifies. Replace the graph by $HF$ and put $Z_R(H)=(2p/M)∑_e W_{R,e}(HF)_{R,e}$. For $K≥2$,
$$
 E_R|Z_R(H)|\ll
 \frac1N+\frac{\log(2N)}K+\frac{q K\sqrt p}{N^3}.          \tag{1}
$$
It follows that if $N≥p^{1/4+ε}$ and $δ=p^{-o(1)}$, then agreement with $Z_R$ to $o(δ^4)$ on even a fixed positive fraction of centers requires $q≥N^3p^{-1/2-o(1)}$. Indeed if $q≤N^3p^{-1/2-κ}$ take $K=p^{κ/2}$. This strengthens the $N^4/p$ threshold for bounded lists in the pencil argument under the added restriction that the replacements are averages of the actual graphs.

We give the matrix details with counting norms. First $\|W\|_{\rm op}≤2p$. On squarefree monic centers this follows with $p$ by taking a row and column submatrix of the [stacked pair frame, equation (2)](paley-pair-energy.md). The $p$ remaining rows have squared Frobenius norm at most $pN^2≤p^2$.

Remove all lines with $k_ℓ>K$, calling the remaining matrix $F_0$. The removed contribution to (1) is at most
$$
 M^{-1}∑_{ℓ:k_ℓ>K}4i_ℓj_ℓ\ll\log(2N)/K ,
$$
by nonnegativity, the column sums of $H$, and the cubic occupancy bound in the pencil argument. This uses $4i_ℓj_ℓ≤k_ℓ^2$. The vector $f=E_R(F_0)_{R,\cdot}$ has each entry at most $N^2/p$, since each second pair determines exactly one line with the given first pair. The matrix with every row equal to $f$ is unchanged by $H$, and contributes at most
$$
 (2p/M)\|Wf\|_2/p\ll N^{-1}
$$
in expected absolute value.

Center $F_0$ by subtracting this constant-row matrix, calling the result $U$. For any vector $x$ on pairs, (2) of the pencil argument gives
$$
 \|Ux\|_2^2≤p∑_{ℓ:k_ℓ≤K}\left(2j_ℓ∑_{e:P_e∈ℓ} x_e\right)^2
 ≤4pK^2∑_e x_e^2∑_{ℓ∋P_e}j_ℓ≤ 2p K^2 N^2\|x\|_2^2.
$$
The middle inequality uses Cauchy on the $i_ℓ$ terms and $i_ℓj_ℓ≤K^2$. For the sum of the absolute row tests choose a diagonal sign matrix $D$ aligning their signs. The resulting sum is $\operatorname{tr}(W^T D H U)$. Its absolute value is at most $q\|W\|_{\rm op}\|U\|_{\rm op}$ since the product has rank at most $q$ and $H$ is a contraction by Jensen and its column sums. Multiply by $2/(pM)$ to obtain (1). The same proof allows the sum of singular values of $H$ in place of $q$.

## A rational change of center

Now replace **only** the colors by those at $f(R)=(S(R)/D(R),T(R)/D(R))$, where $D,S,T$ are polynomials in $s,t$ of total degree at most $1≤d≤N$, $D≠0$. At a pole declare all colors zero. Assume $f$ is not the identity as a rational map, and
$$
 J=\det\begin{pmatrix} D&S&T\\D_s&S_s&T_s\\D_t&S_t&T_t\end{pmatrix}≠0
$$
as a polynomial. For $Z_R[f]=(2p/M)∑_e W_{f(R),e}F_{R,e}$ we claim
$$
                        |E_R Z_R[f]|\ll d/N.                     \tag{2}
$$
This estimate is signed. It does not place the absolute value inside the average. The map may depend on the two sets. The Jacobian condition matters. A map into the locus of squares can force positive sign.

Work over an algebraic closure and cancel any common factor of $D,S,T$ for the algebraic classification below. Equivalently assume the triple primitive and allow the original pole polynomial of degree at most $d$ as an additional mask. Cancellation preserves nonvanishing of the determinant, since multiplication of all three entries in the top row by a polynomial scales the determinant by its cube. Write
$$
                  F_a=a^2D-aS+T,\qquad L_a=a^2-as+t
$$
with the primitive triple. Each $F_a$ is nonzero by independence of $D,S,T$. A repeated irreducible factor of $F_a$, or a common factor of two distinct $F_a,F_b$, divides $J$. For a repeated factor use the column combination $(F_a,\partial_sF_a,\partial_tF_a)$ in the determinant. For a common factor reduce modulo it. The first row annihilates the two independent vectors $(a^2,-a,1),(b^2,-b,1)$. The determinant vanishes there because the two derivative columns of $F_a,F_b$ are proportional modulo the factor, both gradients being multiples of the gradient of the common factor. Each irreducible factor of $J$ divides at most two $F_a$ by the Vandermonde determinant and primitivity. Since $\deg J≤3d$, delete at most $6d$ anchor labels to make all remaining polynomials squarefree and pairwise coprime.

At most one $F_a$ is constant by independence. At most three are proportional to their respective $L_a$. Indeed three such identities identify the spans of $(D,S,T)$ and $(1,s,t)$, and the resulting linear map on these forms has the indicated $L_a$ as eigenvectors. Any three distinct $L_a$ are independent, so four force a scalar map, contradicting the exclusion of the identity. Delete these exceptional labels too. The draws lost by all deletions on either anchor have probability $O(d/N)$.

For each remaining $a$ choose an irreducible factor $H_a$ of $F_a$ not proportional to $L_a$, possible by squarefreeness. For all but at most $d$ choices of $b$, $H_a(P_{ab})≠0$, by restriction to the line $L_a=0$. Fix such a pair, put $P=P_{ab}$ and $H=H_a$. All but $O(d^2)$ lines through $P$ have a simple root of $H$ which is not a root of $(F_aF_b)/H$ upon restriction. Three kinds of exceptions suffice.

* At most $\deg H$ directions kill the leading homogeneous term.
* A multiple root on a line lies in the intersection of $H=0$ with its radial derivative $(s-P_1)H_s+(t-P_2)H_t=0$. The derivative is nonzero because $\deg H<p$ and $H$ is nonconstant. It is not divisible by $H$ since it has degree at most $\deg H$, vanishes at $P$ and $H(P)≠0$. Bézout costs at most $(\deg H)^2$ points.
* Intersections with $(F_aF_b)/H$ cost at most $2d\deg H$ points by coprimality. Each counted point specifies just one line since $H(P)≠0$.

The exceptional lines may vary with the anchor pair. For each pair a line carrying a draw is precisely a single product label in the [paired-products argument](paley-paired-products.md). Its deletion estimate (3), with $O(N^2d^2)$ triples of anchor pair and forbidden label, charges only $O(d/N)$ probability in total. The deletion estimate allows repeated draws on the second side. Conditioning on $c≠d$ increases its bound by at most $N/(N-1)≤2$.

On every remaining line the original polynomial product before cancellation is nonsquare even up to a constant over the algebraic closure, provided the canceled common factor does not vanish identically on the line. If the original denominator vanishes identically, the tested sum is zero by convention. Otherwise all coefficients before cancellation are in the prime field, and at most $d$ parameter values are poles. Off the poles the tested sign is the character of the original product since the denominator is squared. The [complete quadratic character bound of Weil](https://link.springer.com/article/10.1007/s40879-021-00521-5) (Theorem A.1) on its squarefree odd part, correcting the deleted roots and poles, gives $O(d/√p)$ for its mean over the line. This is at most $O(d/N)$. Averaging over draws proves (2).

Thus randomizing over such fixed maps independently of the center also gives (2) for the signed mean at a common degree bound. A center-dependent choice of the map need not do so. The identity map, which retains the original signal, is expressly excluded.
