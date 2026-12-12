# A simultaneous square basis on columns of equal bias

The [power-list test](paley-power-lists.md) permits fixing many mixed moments.
A tempting objection is that this much freedom in the weights might force
a strong bias to have very low polynomial rank. The following reduction
separates these issues. A hypothetical bad rectangle can have a square
basis of sign products times powers of the column labels. Replacing signs
by negative-entry indicators gives another basis with **the same indices**.
The columns can still be chosen to permit all the list prescriptions.

The bases here use a deliberately added set of balanced rows of vanishing
relative size. They need not be supported on the rows responsible for the
bias. This limitation is important for the unrestricted problem.

## The restricted test

Fix $k\ge2$, $0<\theta<1$, and arbitrarily small fixed $\beta>0$. For
large odd primes let
$$
 m=2\lfloor p^\beta/2\rfloor,\quad N=\lceil p^{(k+5)\beta}\rceil,\quad
 J=\lfloor p^\beta\rfloor,\quad t=\lceil m^{k-\theta}\rceil,\quad
 K=\lceil m^{15/4}\rceil .
$$
Take disjoint sets of rows $A$ and columns $V$ with $|A|=m,\ |V|=N$.
For $a\in A,\ b\in V$ define
$$
 z_a(b)=\chi(b-a),\qquad x_a(b)=(1-z_a(b))/2 .
$$
Use a subscript $S\subseteq A$ for the product over $S$, with an empty
product of one. Require the following properties.

1. The integer column sum $\sum_{a\in A}z_a(b)=c$ is constant. A block
   $W$ of $2\lfloor m^{1-\theta/(2k)}/2\rfloor$ rows has sum zero at
   each column.
2. Write $R_0=(J+1)\sum_{i=0}^k\binom mi$. The column vectors
   $(b^j z_S(b))_{|S|\le k,\,0\le j\le J}$ contain $K$ disjoint bases of
   their span over $\mathbb F_p$.
3. Put $D=\lceil(N+KR_0)/t\rceil-1$. There are $t$ distinct size-$k$
   subsets of $W$. Take the family $\mathcal S$ consisting of these and
   every smaller subset of $W$. There exist integers $0\le l_S\le D+1$
   with $\sum_S l_S=N$ such that **both** arrays
   $$
           (b^j z_S(b))_{(S,j),b},\qquad (b^j x_S(b))_{(S,j),b},
           \qquad S\in\mathcal S,\quad 0\le j<l_S
   $$
   are invertible over $\mathbb F_p$.

Here $KR_0=O_k(m^{k+19/4})=o(N)$ and $D+1\sim N/t$. The smaller
supports number $O_k(m^{k-1})=o(t)$. The sum of the deficiencies
$D+1-l_S$ over the size-$k$ supports is $o(N)$, so all but $o(t)$ of
them use $(1-o(1))(D+1)$ powers. Thus the basis cannot come from just
a few masks carrying almost all the powers.

**Claim.** The unrestricted prime-field discrepancy conjecture is
equivalent to a power saving on $|c|/m$ in this test for arbitrarily
small fixed $\beta$. The [power-list conclusion](paley-power-lists.md#application-to-the-restricted-paley-test)
also holds on the same labels, since $K$ exceeds the required
$O_k(p^{7\beta/2}\log p)$ plus the reserved bases for large $p$.
In particular there are strictly positive nearly equal weights
annihilating the low moments for every weight power through
$\lfloor p^{\beta/4}\rfloor$. These weights need not annihilate the
entire square basis, which would force them to be zero.

## Building a large level with balanced extra rows

Only the reduction from the restricted estimate to unrestricted discrepancy
requires proof. Suppose the starting sets have sizes at least $p^\epsilon$
and absolute mean $\delta$. Write $2n=|W|$ for the prescribed block size.
Choose an integer $d>1+(2k+10)/\theta$, an integer $C>2kd+2k+12$ and
take $\beta$ so small that $(C+3)\beta<\epsilon$ and $(2kd+3)\beta<1$.

Orient the original mean positively. By averaging choose $m-2n$ original
rows with at least that oriented mean. Delete columns meeting these rows,
and group the others by the integer sum on the chosen rows. Discard
classes smaller than $m^C$. At most $m+(m+1)m^C$ columns were removed,
so some surviving class has oriented mean at least
$\delta-O((m+(m+1)m^C)/p^\epsilon)$. Take $Y$ of size $m^C$ in this
class.

Sample the remaining $2n$ rows independently and uniformly from the
whole field. Retain a column of $Y$ if its new signs are nonzero and
sum to zero. The retention probability is
$$
 \nu=(1-1/p)^{2n}2^{-2n}\binom{2n}n\asymp n^{-1/2}.
$$
For distinct columns $b,c$ the two-point identity
$\sum_a\chi(b-a)\chi(c-a)=-1$ follows by the bijection
$a\mapsto(b-a)/(c-a)$ away from $c$. Hence each prescribed nonzero
sign pair has probability $1/4+O(1/p)$. Independence over rows gives
a relative error $O(n/p)$ from the product law on each pair of prescribed
nonzero patterns.

Pair the sampled rows in order, put $u_i=(z_{2i-1}-z_{2i})/2$ and
$v_T=\prod_{i\in T}u_i$ for $|T|=kd$ among the $n$ pairs. On the uniform
balanced slice these functions are orthogonal by swapping a pair in a
symmetric difference. Their common squared norm is
$$
             2^{kd}\binom{2n-2kd}{n-kd}/\binom{2n}n\to 2^{-kd}.
$$
Sum $v_Tv_{T'}$ on the retained columns and divide by $|Y|\nu$. Each
entry has the indicated slice expectation and variance
$O((|Y|\nu)^{-1}+n/p)$ by the two-column estimate. The sum of the
variances over all entries is $o(1)$, so with probability tending to
one this Gram matrix is positive definite by the Frobenius norm bound.
Coincidences of sampled rows with one another or with original chosen
rows have probability $O(m^2/p)$. Fix a successful realization and
denote the retained columns by $Y'$.

With $q=\binom n{kd}$ there is a nonsingular integer $q$-minor of the
$v_T$ matrix, of magnitude at most $q^{q/2}$ by Hadamard's inequality.
If its rank modulo $p$ is $r$, then $p^{q-r}$ divides the determinant
by integral row elimination modulo $p$. Since $q<p$, this gives
$r\ge q/2$. Expanding the pair differences proves that products of $kd$
distinct sampled signs have modular rank $\gg_{k,d} n^{kd}$ on $Y'$.

## From products to polynomial independence

List the $Q=\sum_{i=0}^k\binom{2n}i$ masks $f_i=z_S$ on $W$. Consider
the polynomial relations
$$
        \sum_i P_i(b)f_i(b)=0\quad(b\in Y'),\qquad \deg P_i\le D .
$$
In $\mathbb F_p(X)^Q$ let $h$ be the codimension of the span of their
coefficient vectors. To see why rational functions are useful, choose
$Q-h$ independent relations and an invertible square pivot minor.
Its determinant $G$ has degree at most $L=(Q-h)D$. Outside at most $L$
roots, Cramer's rule expresses every $G(b)f_i(b)$ as a combination of
the $h$ free masks with polynomial coefficients of degree at most $L$.
This includes the free masks themselves. For $h=0$ all masks vanish
away from the exceptional labels.

Multiply $d$ such expressions. Scaling columns by $G^d$ on the good
labels preserves rank. The rank of all products of $d$ masks, allowing
repetitions, is therefore at most
$$
                  L+(dL+1)\binom{h+d-1}{d}.                          \tag{1}
$$
The first term restores the exceptional columns. The second counts
degree-$d$ monomials in the free masks times the possible powers of the
label. In particular it covers every size-$kd$ product by partitioning
its support into $d$ parts of size $k$.

If $h\le 2t$, (1) is $O_{k,d}(m^{k+5+\theta/2+(k-\theta)d})$,
whereas $n^{kd}\asymp_{k,d}m^{(k-\theta/2)d}$. The choice of $d$
makes the latter exponent strictly larger. Thus $h>2t$. In the quotient
by the relation span, the coordinate vectors of order below $k$ span
dimension $o(t)$. Choose $t$ order-$k$ coordinate vectors independent
modulo that subspace. In particular their $t(D+1)$ polynomial rows
are independent on $Y'$, since any contrary relation would already
hold in the rational quotient.

## Packing low moments while keeping a square basis

Keep $N+KR_0$ independent **columns** on those $t(D+1)$ rows.
Independence will persist through any further deletion. On this pool
maximize
$$
        |I|-K\,\operatorname{rank}(I)
$$
over subsets $I$, now using only the low moment vectors of requirement 2.
Comparison with the pool shows $|I|\ge N$. For every $T\subseteq I$
one has $|I\setminus T|\ge K(\operatorname{rank}(I)-\operatorname{rank}(T))$.
[Edmonds' base packing theorem](https://www.math.ens.psl.eu/~benoist/refs/Oxley.pdf#page=443)
gives $K$ disjoint bases in $I$. Retain these and fill arbitrarily to
$N$ inside $I$, possible since $KR_0<N$ for large $p$. Call the
result $V$.

On $V$ scan the rows $b^j z_S(b)$ of $\mathcal S$ for $0\le j\le D$
in increasing order of $j$, then of $|S|$, then in a fixed order of ties.
Keep a row if it is outside the span of all earlier rows. The rank is
$N$ by the independent columns just selected. The scan has two useful
properties.

* Expanding $x_a=(1-z_a)/2$ and conversely $z_a=1-2x_a$ shows that
  the two scans have the same span at **each** step. Every proper
  subset of a support was included earlier at that exponent. Thus
  they retain exactly the same rows.
* If a row is dependent at $j<D$, multiply its dependence by the
  column label $b$. Every term on the right still comes earlier than
  the corresponding row at $j+1$. Hence there is no later pivot on
  this support.

This proves requirement 3. Every retained column has the same original
integer sum, with zero contribution from $W$. In particular
$$
 \frac{|c|}{m}\ \ge\
 (1-2n/m)\left(\delta-O\left(\frac{m+(m+1)m^C}{p^\epsilon}\right)\right).
$$
A power saving on the restricted test implies one for the original
sets, and the reverse implication follows by applying discrepancy
directly. This finishes the written proof.

## Verification and limitation

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyMaskBasis.lean)
verifies the common pivot and initial interval arguments for arbitrary
two-way triangular changes and an arbitrary linear shift. The sampling,
rank estimates and packing argument are written mathematics.
The [finite check](../../../scripts/probes/probe_paley_mask_basis.py)
runs both scans on all $4096$ sign tables with three rows and four
columns over $\mathbb F_5$. At $p=10009$ it finds $696$ columns with
sum two on rows $0,\ldots,3$ and zero on rows $4,\ldots,11$. It selects
$240$ independent columns using twenty pairs and twelve powers, then
retains $224$ columns containing three disjoint bases of rank $52$ on
all masks of size at most two at exponent zero. Both square arrays on
the retained columns pass elimination.

The construction asks very little of the original rows after passing to
an integer level. In particular the new block contributes no bias. To
obtain a discrepancy estimate by this route one still needs an arithmetic
constraint coupling the chosen basis to the original rows.
