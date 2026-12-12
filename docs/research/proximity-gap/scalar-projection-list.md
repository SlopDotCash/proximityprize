# One scalar projection for an entire list

**Written theorem.** Let $Q=2^{128}$ and $B=\lfloor q/Q\rfloor$.
Consider a Reed–Solomon code over $\mathbf F_q$ of positive length $n$ and
dimension $k=n/a$, where $a\in\{2,4,8,16\}$ and $a\mid n$.
Let $L_m(t)$ be the largest number of distinct width-$m$ codewords
agreeing with one centre on at least $t$ columns. All rows must agree
in each such column. For every positive width and every integer $0\le t\le n$,

$$
                    L_m(t)\le B \iff L_1(t)\le B                 \tag{1}
$$

holds in each of the following ranges.

* On a smooth domain, a multiplicative coset of power-of-two size,
  it holds whenever $q\le 2^Q$.
* On any injective domain it holds whenever $q\le 2^{Q/2}$ or
  $n\le 4Q$.
* At $t=k+1$ on a smooth domain it holds for **every** field size.
  At $t\le k$ it holds on every injective domain for every field size.

There is no assumption on the characteristic. At a real closed-ball
radius $\delta\in[0,1]$, take $t=n-\lfloor n\delta\rfloor$. Thus
in either of the first two ranges the scalar and interleaved first
failing error counts coincide. Determining the scalar count remains
necessary. The statements concern crossing this budget. Equality of
the full list sizes would be a stronger assertion.

The earlier [projection argument](interleaved-list-projection.md)
and its [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/InterleavedListProjection.lean)
already cover $q<2^{256}$ or $n\le Q$ at every radius, including the
two named benchmarks. The extension here counts how many errors a
collision must erase. Near capacity the resulting estimate weakens,
but an explicit scalar list can then exceed the budget by itself.
The arguments below are written proofs. The links identify the parts
already formalized.

## 1. Counting erased errors

For this section take any linear code of minimum distance $D$ over
$\mathbf F_q$ and an integer budget $0\le B<q$. Write $M=B+1$ and
$e=n-t$. Repeating a scalar row proves $L_1(t)\le L_m(t)$.
Suppose the interleaved list contains $M$ distinct words $w_i$ at
one centre $y$. Apply the same linear functional $\ell$ on
$\mathbf F_q^m$ to every column of every word and to the centre.
Linearity keeps the projected words in the scalar code and preserves
every original agreement.

Choose $\ell$ uniformly among all linear functionals. For each
pair $(i,x)$ with $w_i(x)\ne y(x)$, the probability that the two
values become equal is $1/q$. The expected total number of such
erased errors is at most $Me/q$.

If distinct words $w_i,w_j$ have identical projections, consider the
columns on which they differ. There are at least $D$, since some row
of their difference is a nonzero scalar codeword. At most $e$ of
these columns are errors of $w_i$. On each of the other columns
$w_j$ has an error that the projection erases. Exchanging $i,j$
gives at least $D-e$ more erased errors, counted on the other word.
Every collision therefore costs at least $2(D-e)$ erased errors.
Consequently

$$
               Me<2q(D-e)\quad\Longrightarrow\quad (1).          \tag{2}
$$

Indeed some projection costs less than any collision and gives
$M$ distinct scalar words. This uses only the first moment.

Two variations will also be useful.

* Any fixed pair collides with probability at most $1/q$, by checking
  one column in which it differs. Thus $\binom M2<q$ suffices for (1).
  The [existing subspace lemma](../../../ArkLib/Research/ProximityGap/Frontier/InterleavedListProjection.lean)
  also permits equality. For the prize budget and $q<Q^2$ we have
  $M\le Q$ and $M(M-1)\le QB\le q$.
* Two independent projections make the pair collision probability
  at most $1/q^2$. Since $M\le q$, the union bound is strictly
  below one. Hence for any $B<q$ and any $m\ge2$,
  $L_m(t)\le B\iff L_2(t)\le B$. For the reverse construction,
  append zero rows to the width-two centre and its list.

## 2. The narrow range where projection might fail

Return to the prize parameters. If $t<k$, the $q$ scalar multiples
of a degree-$t$ polynomial vanishing at $t$ chosen sites already
agree there with zero. At $t=k$, every $k$-set of agreements
determines a word, including at positive width. The scalar centre
$X^k$ realizes all $\binom nk$ choices by subtracting the monic
vanishing polynomial of each $k$-set.
See [the dimension endpoint](../../../ArkLib/Research/ProximityGap/Frontier/ListInterpolationBoundary.lean).

Suppose now that $L_1(t)\le B<L_m(t)$, and put $r=t-k\ge1$.
By the pair bound $q\ge Q^2$, hence $M/q\le(1+1/Q)/Q$.
Since $D=n-k+1$ and $e\le15n/16$, failure of (2) forces

$$
        2(r+1)\le\frac{Me}{q}
         \le\frac{15}{16}\left(1+\frac1Q\right)\frac nQ
         <\frac nQ.                                               \tag{3}
$$

In particular $n>4Q$, and $r+1<n/(2Q)$.

On every injective domain, group the monic vanishing polynomials of
the $t$-sets by their coefficients in degrees $k,\ldots,t-1$.
There are at most $q^r$ groups. Subtract each polynomial in a largest
group from their common terms of degree at least $k$. This yields
distinct codewords agreeing with that common centre on their respective
sets. This is the [coefficient counting argument](list-volume-obstruction.md).
By (3), $v=\min(t,n-t)$ lies in $[n/16,n/2]$. Therefore

$$
       L_1(t)\ge\frac{\binom nt}{q^r}
          \ge\frac{(n/v)^v}{q^r}
          \ge\frac{2^{n/4}}{q^r}.
$$

Indeed $\binom nt=\binom nv\ge(n/v)^v$ by multiplying
$(n-i)/(v-i)\ge n/v$ for $0\le i<v$. The concave function
$x\log_2(1/x)$ is at least $1/4$ at both endpoints of $[1/16,1/2]$,
so it is at least $1/4$ at $x=v/n$. If $q\le2^{Q/2}$,
then $q^{r+1}<2^{n/4}$ by (3), contradicting scalar safety.

## 3. A stronger field bound on smooth domains

Normalize the coset to the group of $n$th roots of unity by scaling
the argument. This preserves the degree bound. Set $h=4Q=2^{130}$.
By (3) and dyadicity, $n=hs$ for an integer $s\ge2$.
Write $j=h/a$, so $k=js$ and $t\le k+2s-1$.

We recall the [reserved-fibre construction](../../../ArkLib/Research/ProximityGap/Frontier/SmoothReservedProductList.lean).
The map $x\mapsto x^s$ has $h$ values, each with $s$ preimages.
Reserve the fibre of $1$. Among the $(j+1)$-subsets $T$ of the
remaining $h-1$ values choose a largest class with a common product.
There are at most $h$ products. The monic vanishing polynomials
$Z_T(Y)$ of these sets share a constant coefficient $c$. Then

$$
       f_T(Y)=\frac{Y^{j+1}+c-Z_T(Y)}{Y}
$$

are distinct polynomials of degree below $j$ agreeing with
$Y^j+c/Y$ on $T$. Choose a monic polynomial $H$ vanishing on
$s-1$ points of the reserved fibre and of degree $s-1$.
The words $H(X)f_T(X^s)$ have degree at most $js-1$. They are
distinct and match the common centre $H(X)(X^{sj}+c/X^s)$ on
$(j+1)s+s-1=k+2s-1$ or more sites. In particular

$$
                       L_1(t)\ge\frac1h\binom{h-1}{j+1}.          \tag{4}
$$

Set $b=h/16=2^{126}$. Both $j+1$ and $h-1-(j+1)$ are at least
$b+1$, even for $j=h/2$. By symmetry and unimodality,

$$
  \binom{h-1}{j+1}\ge\binom{h-1}{b+1}
    =\frac{15b-1}{b+1}\frac{15}{16}\binom{16b}{b}
    \ge7\cdot\frac{15}{16}\,16^b
    >4\cdot2^Q .
$$

Here $b\ge1$ gives $15b-1\ge7(b+1)$ and $4b=Q$.
If $q\le2^Q$, then $hB\le4q$ contradicts (4) and scalar safety.
The same proof gives (1) under the sharper numerical condition
$4q<\binom{h-1}{b+1}$ without rounding it to a power of two.

## 4. Every field at one extra agreement

There is a separate obstruction to a difference between widths.
Take $t\ge k$ on any injective domain, $B<q$ and suppose
$L_1(t)\le B<L_m(t)$. By Section 1 there is a width-two list
of $B+1$ words. For each of the $q+1$ projective directions of
nonzero linear functionals on $\mathbf F_q^2$, two of these
words have identical scalar projections. Choose one such pair for
each direction. Let $S_i,S_j$ be their full agreement sets with
the width-two centre. Since $|S_i\cap S_j|\le k-1$, there are
at least $t-k+1$ choices of $x\in S_j\setminus S_i$.

Choose any $k$-subset $T\subseteq S_i$. On $T\cup\{x\}$ the
projected centre agrees with a scalar codeword. The width-two
centre cannot agree there with any width-two codeword, since $T$
already determines $w_i$, which misses $x$. Two different projective
directions cannot use the same $(k+1)$-set. Their functionals would
be independent, and inverting the two projections of the interpolants
would give exactly the excluded width-two codeword. Within one
direction the sets are distinct, since $x$ is the only element
outside $S_i$. Counting the available sets gives the necessary condition

$$
            (q+1)(t-k+1)\binom tk\le\binom n{k+1}.                \tag{5}
$$

Now let $t=k+1$ on a smooth domain. Partition the $(k+1)$-sets
by product on the normalized domain. The polynomial construction
in Section 3, with $j=k$ and no reserved fibre, yields
$L_1(k+1)\ge\binom n{k+1}/n$. Scalar safety and (5) would force

$$
              2(q+1)(k+1)\le\binom n{k+1}\le nB\le nq/Q.
$$

This is impossible since $k\ge n/16$ and $Q>8$.
Thus (1) holds here without an upper bound on $q$.

For unrestricted smooth inputs the only possible exceptions left by
these arguments have $n>4Q$, $4q\ge\binom{4Q-1}{Q/4+1}$,
$2\le t-k<n/(2Q)-1$ and satisfy (5). Whether such a difference
between scalar and width-two budgets can actually occur remains open.
