# Paley cancellation from two independent geometric directions

This is a written proof with an exact finite replay. It uses the existing written off-diagonal Gram theorem in [paley-geometric-gram.md, (1)](paley-geometric-gram.md) and [its projective extension](paley-geometric-adaptive.md#projective-form-and-nonsplit-tori). The asymptotic bounds have not been formalized in Lean.

Fix $0<\epsilon<1$ and let $p$ be an odd prime. Work in a split or nonsplit maximal torus $T$ of $\mathrm{PGL}_2(\mathbb F_p)$ acting freely and transitively on its regular orbit $\Omega$, of size $m=p\mp1$. Fix any origin $o$ and identify $\Omega$ with $T$. Write
$$
 P(x,b)=\chi(\det(\tilde x,\tilde b)),\quad
 D(A,B)=\|P_{A,B}\|_{\rm op}/\sqrt{|A||B|},
$$
with arbitrary nonzero lifts, and $\chi(0)=0$. In the standard split chart this is the usual difference matrix up to row and column signs.

Choose $g,h$ independently among generators of $T$. Set
$$
 H=\lfloor p^{\epsilon/3}\rfloor,\quad
 r=\lceil5/\epsilon\rceil,\quad \delta=\epsilon/(12r),\qquad
 Q=\{g^ih^j:0\le i,j<H\}.
$$
Outside a fraction $O_\epsilon(p^{-\epsilon/8})$ of ordered pairs, the following holds **simultaneously** for every row set $A\subseteq\mathbb P^1$ and column set $B\subseteq\Omega$:
$$
 |A|,|B|\ge p^\epsilon,\qquad |B Q^{-1}|\le p^\delta |B|
 \quad\Longrightarrow\quad D(A,B)\ll_\epsilon p^{-\delta}.       \tag{1}
$$

In particular, $B$ can be the ordinary set of distinct labels
$\{b g^i h^j:0\le i<L,0\le j<N\}$ for arbitrary starts and $L,N\ge p^\epsilon$ up to $m$. In fact $|B|\ge\max(L,N)$ and $BQ^{-1}$ is covered by four translates of $B$ by covering each expanded exponent interval by two intervals of its original length. This works with collisions and wraparound. Both sets, both vertex weights of modulus at most one, and the projective placement of the box may be chosen after $g,h$. To allow an arbitrary projective image of $B$, apply the inverse transformation to the rows. A common transformation preserves the norm by multiplying the matrix by vertex signs and a global sign. Dense subsets on either side retain a saving by compression.

The [one-direction result](paley-geometric-adaptive.md) requires $|A|N\ge p^{1/4+\epsilon}$ for arbitrary adaptive rows and weights. Here a second independently chosen generator removes any such product threshold. The [short-stride obstruction](paley-stride-obstruction.md) explains where independence enters. In particular this leaves the general Paley conjecture open.

## A uniform moment for a fixed row pair

For $x\ne y$ in $\Omega$ put $F_{x,y}(b)=P(x,b)P(y,b)$. For each $0\le d<H$ use the centered short sum
$$
 K_{u,d}(x,y)=H^{-1}\sum_{i=0}^{H-1} F_{x,y}(u^{i-d}o),\qquad
 M_d(x,y)=\mathbb E_{u\ \mathrm{generator}}|K_{u,d}(x,y)|^{2r}.
$$
We use both a total moment and a uniform bound for each row pair.
$$
 \sum_{x\ne y} M_d(x,y)\ll_r p^{1/2+o(1)}H,\qquad
 \max_{x\ne y} M_d(x,y)\ll_r p^{-1/2+o(1)}H.                   \tag{2}
$$
For clarity, the [projective argument](paley-geometric-adaptive.md#projective-form-and-nonsplit-tori)
before specialization gives
$$
 \sum_{\operatorname{ord}(u)\ge H}\sum_{x\ne y\in\Omega}|K_{u,0}(x,y)|^{2r}
 \ll_r p^{3/2}H+p^3H^{-r}
$$
for every fixed $r\ge2$ and $H\le\sqrt p$. The quadratic twist in
the nonsplit case preserves the endomorphism representation. Deleting
at most two fixed rows or a chart point from the complete row sums
changes each squared nonexceptional sum by $O_r(\sqrt p)$ by the
character bound. The exceptional tuples already have the trivial
$p^3H^{-r}$ allowance.

For the first bound in (2), moving both rows by $u^d$ changes the short sum only by a common sign. Apply the cited Gram theorem with $d=0$, restrict the nonnegative moment to generators, and divide by $\varphi(m)=p^{1-o(1)}$. Its $p^3H^{-r}$ term is harmless since $H^r\gg_r p^{5/3}$.

For the second, sum the nonnegative moment over all $u\in T$ before dividing by $\varphi(m)$. Expand in $2r$ exponents from $[-d,H-1-d]$. Let $J$ be the set occurring an odd number of times. Tuples with $J=-J$ number $O_r(H^r)$, since $|J|$ is even, so its elements come in opposite pairs with no zero, and the remaining positions pair at equal exponents.

Consider any other tuple. A zero exponent can make its product identically zero, in which case discard it. Otherwise we show that the product is a nonsquare geometrically. Parametrize the compactified torus by its projective multiplication matrices, a projective line over $\mathbb F_p$. For negative powers use the adjugate before taking positive powers. For each exponent $k$ the two brackets are a polynomial product homogeneous of degree $2|k|$ in the parameter. It gives the correct sign on $T$ since rescaling the column lift contributes a square. Over the algebraic closure the eigenratio coordinate $t$ identifies the torus with the multiplicative line. Write $X,Y$ for the distinct nonzero eigenratios of the two rows relative to $o$. On this line the only zeros from the exponent $k\ne0$ occur where
$$
             t^k=X\quad\text{or}\quad t^k=Y,
$$
each simple since $0<|k|<p$. This argument also works in the nonsplit case, where $X,Y$ belong to the norm-one group.

Write $U=\{X,Y\}$. At absolute exponent $s>0$ the target set for $t^s$ after parity cancellation is $U$ if only $s\in J$, $U^{-1}$ if only $-s\in J$, $U\mathbin\triangle U^{-1}$ if both occur, and empty otherwise. Select the largest $s$ with a nonempty target set. It exists by asymmetry. This set contains a target of order $a=\max(\mathrm{ord}\,X,\mathrm{ord}\,Y)$. Indeed a nonempty symmetric difference either loses no target or cancels a self-inverse element, leaving the other of order greater than two. When $X,Y$ are inverse partners both targets cancel together, which is why empty sets were skipped.

For that target choose a root of order $sa$. Such a root exists because the $s$th powers of primitive $(sa)$th roots run over all primitive $a$th roots. Equivalently, any unit modulo $a$ lifts to a unit modulo $sa$ by avoiding the additional prime factors of $s$ by the Chinese remainder theorem. The characteristic divides neither $s$ nor $a$. All roots from smaller absolute exponents have strictly smaller orders. Thus the chosen zero survives with odd multiplicity.

The resulting polynomial has degree $O_r(H)$ in an affine parameter and cannot be a constant times a square. A possible root at infinity causes no problem as the total homogeneous degree is even. The [univariate Weil bound, Theorem A.1](https://link.springer.com/article/10.1007/s40879-021-00521-5) bounds the complete sum by $O_r(H\sqrt p)$, allowing a bounded number of omitted points. Averaging the tuples and charging the exceptional ones trivially gives the second estimate in (2).

## Crossing at a common column

Define the nonnegative statistic
$$
 S(g,h)=\sum_{x\ne y\in\Omega}\mathbb E_{0\le d,e<H}
                  |K_{g,d}(x,y) K_{h,e}(x,y)|^{2r}.
$$
Independence and (2) give $\mathbb E S\ll_r p^{o(1)}H^2$. Markov therefore yields
$$
                    S(g,h)\le p^{7\epsilon/8}                         \tag{3}
$$
outside $O_\epsilon(p^{-5\epsilon/24+o(1)})$ of all pairs. This one test is independent of all later choices of sets and weights.

Fix distinct regular rows $x,y$. For each center $b\in\Omega$ use a labeled short box, and denote its Gram mean by
$$
 C_b(x,y)=\mathbb E_{0\le i,j<H} F_{x,y}(b g^i h^j).
$$
For each $d,e$ take the mean down the line $j=e$ and across the line $i=d$. Their product averaged over $d,e$ equals $C_b^2$, since the first depends only on $e$ and the second only on $d$. Move their intersection $b g^d h^e$ to $o$ by translation, moving the rows to $x',y'$ by the same transformation. The means become $K_{g,d}(x',y')$ and $K_{h,e}(x',y')$ up to the same sign. The column sign occurs twice and drops out, even for a repeated column. Jensen gives
$$
 |C_b(x,y)|^{4r}\le\mathbb E_{d,e}|K_{g,d}(x',y') K_{h,e}(x',y')|^{2r}.
$$
For fixed $d,e$ the map $b\mapsto(x',y')$ is injective by freeness. Hence
$$
                 \boxed{\sum_{b\in\Omega}|C_b(x,y)|^{4r}\le S(g,h).}     \tag{4}
$$
This simultaneously bounds all distinct regular pairs, including pairs selected after the bases.

One direct consequence gives a bound even for individual row correlations on a long **labeled** box. For fixed $d,e$ a shifted box average differs from the original by at most $2H/L+2H/N$. Average over $d,e$ and use (4) at the $LN$ centers. No center has multiplicity exceeding $\min(L,N)$ for generators and $L,N\le m$. Thus
$$
 \left|\mathbb E_{i<L,j<N} F_{x,y}(b g^i h^j)\right|
 \le 2H/L+2H/N+(S(g,h)/\max(L,N))^{1/(4r)}.
$$

## Ordinary sets, arbitrary weights and the net signed sum

Let $R=BQ^{-1}$ and use the matrix having the $|R| H^2$ labeled columns $b g^i h^j$ for $b\in R$, $0\le i,j<H$. Each element of $B$ occurs exactly $H^2$ times, one copy per index pair, since its center is forced and belongs to $R$. Other elements can be present. Consequently the labeled column Gram sum on the row space dominates $H^2 P_{A,B}P_{A,B}^*$ in positive semidefinite order.

Write $M=|A|$ and first keep only regular rows. We can sum (4) more efficiently over the restricted rows by going back to the pivot. For fixed $d,e$ each translated ordered pair $(x',y')$ has at most $M$ preimages $(x,y,b)$ with $x,y\in A\cap\Omega$ and $b\in R$. Indeed after choosing $x$, freeness forces $b$ and then $y$. Consequently
$$
 \sum_{x\ne y\in A\cap\Omega}\sum_{b\in R}|C_b(x,y)|^{4r}\le M S.
$$
The labeled row Gram matrix divided by $|R|H^2$ has diagonal at most one. Write $E$ for the matrix with its diagonal removed. By Jensen in $b$, $\sum |E_{xy}|^{4r}\le MS/|R|$. Its operator norm is at most its Frobenius norm, which is at most $M(S/(M|R|))^{1/(4r)}$ by power means on $M^2$ entries, padding with zeros. The normalized squared norm on regular rows with the original normalization therefore satisfies
$$
 \frac{\|P_{A\cap\Omega,B}\|_{\rm op}^2}{M|B|}\le\frac{|R|}{|B|}
                 \left(\frac1{|A|}+(S/(M|R|))^{1/(4r)}\right).            \tag{5}
$$
In the split case at most two additional rows outside $\Omega$ contribute at most $2/|A|$ to the normalized squared norm by stacking and Cauchy. Now (3) and $M|R|\ge p^{2\epsilon}$ make the second term inside parentheses at most $p^{-9\epsilon/(32r)}\le p^{-3\delta}$. This proves (1). In particular any counterexample with subpower discrepancy must expand by more than $p^\delta$ under every good pair.

For disjoint sets let $a,r'$ be ordered distinct rows and $b,s$ ordered distinct columns. Set $M=|A|, n=|B|$ and
$$
 X=\frac{[a,b][r',s]}{[a,s][r',b]},\qquad Y=1-X,
$$
where brackets denote determinants. No within-side repeats occur. The net Jacobi sum in this fixed orientation equals
$$
 \sum_\theta \frac{J(\chi,\bar\theta)}{p-1}\mathbb E\theta(Y)
  =\mathbb E\chi(X)
  =\frac{\mathrm{tr}((P_{A,B}P_{A,B}^*)^2)-Mn(M+n-1)}
              {M(M-1)n(n-1)} .
$$
The repeated-row and repeated-column terms each give one, with their intersection subtracted once. The trace is nonnegative and at most $D^2 M^2n^2$, so this gives **absolute net bias** at most
$$
 \frac{MnD^2+M+n-1}{(M-1)(n-1)}\ll_\epsilon p^{-2\delta}.
$$
Inverting $X$ leaves the same character value. The proof uses no representative selection among orientations or character orbits. The operator bound also controls arbitrary complex vertex weights of modulus at most one by Cauchy.

## Replay

Run `python3 -B scripts/probes/probe_paley_two_directions.py`. It checks 374,280 nonzero asymmetric branch cases in cyclic exponent notation, 75,112 ordered row-pair and pivot cases over the split and nonsplit tori at primes 5 through 19, and 16,368 support multiplicity tests at 11. These exact tests check finite algebra, including the shifted signs, collisions and powers in (4). They do not certify the external Gram or Weil estimates or the asymptotic conclusion.
