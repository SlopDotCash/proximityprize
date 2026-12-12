# Integer rows passing every periodic staircase test on a puncturing

The [fractional example](paley-symmetric-multiplicity.md) leaves two possible ways for a global determinant proof to work. The rows have integer counts, and the [periodic bound](paley-periodic-staircase.md) tests arbitrary coefficients simultaneously. Here is a model respecting **both** conditions. It contains a polynomial-size all-positive rectangle.

This is an obstruction to an inference, not a counterexample to Paley discrepancy. We use an array on a subset of columns. The rows need not extend to the full matrix, and no degree-$d$ polynomial is required to interpolate a synthetic column at its named shifts.

## Statement

Fix any desired marginal order and any fixed degree limit for the symmetric tests. There is a constant $\beta>0$ such that for all sufficiently large odd primes $p$, on **any** $N=\lceil p^\beta\rceil$ finite sites together with the column at infinity, there exists an integer array with $p+1$ rows having these properties.

* All rows with a zero on the chosen columns, including the row at infinity, are the original [projective Paley rows](paley-integral-rs.md#an-orthogonal-integer-basis). Each other row has finite signs and last entry one. At least $N$ of these other rows are all positive.
* All marginal counts through the desired order coincide exactly with those of the Paley array. In particular the columns have Gram matrix $p\,\mathrm{Id}$.
* It passes all the bounded-degree symmetric multiplicity and arbitrary-width signed determinant tests of the [earlier model](paley-symmetric-multiplicity.md#what-can-be-preserved-simultaneously) on the finite sites and finite rows.
* For **every** linear combination of the columns over $\mathbb F_p$, let $x_i$ be the centered representatives in $[-d,d]$ with $d=(p-1)/2$. For every integer $2\le r\le d+1$ with $\max_i|x_i|\ge r-1$, put
$$
        G_r(x)=\min\{r^2,x^2+(2r-1)\mathbf1_{x\not\equiv r\bmod2}\}.
$$
Then
$$
                   \sum_i G_r(x_i)\ge pr+2r^2-r.                         \tag{1}
$$
This is exactly (3) of the [periodic theorem](paley-periodic-staircase.md#statement), by adding the parity adjustment to the truncated squares.

We construct the rows first, then prove (1). Two separate features matter. Independent random signs attached to groups of rows provide concentration for bounded tests. Summing over an auxiliary binary field gives a deterministic bound for every high-order product, where sampling error alone could be too large.

## Integer construction

Choose a sufficiently large constant $K$ at least the desired order and at least the constant in the earlier model, increasing it by absolute amounts as needed below. Take $\beta=1/(200K)$. Write $V$ for the $N$ finite columns. There are $p-N$ ordinary rows with no zero, in addition to the $N+1$ fixed rows. We will arrange the following statements for the ordinary rows.

1. All nonempty products on at most $K$ finite columns have exactly their true ordinary sums.
2. For $h>K$ the absolute ordinary product sum on any $h$ finite columns is at most $0.95(h-2)\sqrt p$.
3. The ordinary averages of a prescribed collection of at most $p^{O(N)}$ functions on $\{\pm1\}^N$, bounded by one in absolute value, differ from the uniform averages by at most $p^{-1/20}$.

For the third property prescribe all $G_r/r^2$ tests with any coefficients, including the constant from the infinity column, and every layer indicator for every signing of every subset. These families are small enough. By expansion in sign products the first property gives exact pattern counts. The fixed rows restore zeros and infinity. For the earlier symmetric tests one only needs the uniform estimate on individual layers to bound the mass of the at most $J$ exceptional layers in the [lowest-order argument](paley-symmetric-multiplicity.md#the-lowest-order-on-the-cube). For the [signed determinant budgets](paley-symmetric-multiplicity.md#all-determinant-budgets), the truncated second moments change from the uniform sign cube by at most $O(N^3p^{-1/20}+N^3/p)=o(1)$, by summing the layer errors and including the exceptional rows. All uses of bounded marginals there are exact.

### Rows reserved for corrections

Plant $N$ all-positive rows. For every nonempty $S\subseteq V$ with $|S|\le K$, reserve $\lceil p^{3/5}\rceil$ complete cubes of $2^{|S|}$ rows. Each cube varies all signs on $S$ and has a single uniform random sign vector on its complement, independent between cubes. There are $O_K(N^K p^{3/5})=O_K(p^{0.605})$ reserved rows. The remaining ordinary rows will be filled by the construction below.

### The main array

Let $Q$ be the least power of two at least $\sqrt p$. If $Q\le1.8\sqrt p$ use one field of size $Q$. Otherwise use two fields of sizes $Q/2,Q/4$. Write $q$ for an individual size. Then
$$
           \sum q\le1.8\sqrt p,\qquad \sum q^2\ge p .
$$
In the second case $(5/16)Q^2>1.0125p$. In each field choose distinct elements $a_u$ for the finite columns. A block of $q$ rows uses one $x\notin\{a_u\}$, with no reuse of $x$ in that field, and all $y\in\mathbb F_q$. Its entry at $u$ is
$$
              \sigma_{x,u}(-1)^{\operatorname{Tr}_{\mathbb F_q/\mathbb F_2}(y/(x+a_u))},
$$
where the notation denotes the absolute trace to $\mathbb F_2$. The masks are independent uniform signs for each field, block and column. Use as many blocks as fit up to the available capacity in each field in turn. The lost capacity is at most $N\sum q$, less than the reserved row count. Thus there are enough blocks up to rounding, and fewer than $2\sqrt p$ ordinary rows remain. Fill those independently and uniformly.

For any nonempty $T\subseteq V$ of size $h$, the product on a block sums to zero unless
$$
                     \sum_{u\in T}(x+a_u)^{-1}=0 .
$$
Indeed a nonzero coefficient of $y$ gives a balanced linear functional by nondegeneracy of the finite-field trace. The numerator is the derivative of $\prod_{u\in T}(X+a_u)$. It is nonzero since the roots are simple, and is a square in characteristic two since all exponents are even and the field is perfect. Hence there are at most $(h-1)/2$ distinct roots. The absolute product sum over the main blocks is at most $0.9(h-1)\sqrt p$, for every realization of the masks.

For each prescribed bounded test, the sum on each block has the uniform expectation times its size by the masks. These sums are independent, and the sum of the squared block sizes is $O(p^{3/2})$. The probability of error exceeding $p^{9/10}$ in any one sum over all blocks is at most $2\exp(-c p^{3/10})$ by the bounded independent sum inequality. A union bound suffices. All other rows, including any subsequent changes, have total count $O_K(p^{0.605}+\sqrt p)$, so property 3 follows.

### Exact marginal correction

The preliminary reserved cubes and leftover independent rows contribute in absolute value at most $p^{2/5}$ to every nonempty sign product, with probability tending to one. The cube sum vanishes when the product touches the cube coordinates, and otherwise is a centered variable of magnitude at most $2^K$. The sum of squared bounds is $O_K(p^{0.605})$. The same bounded independent sum inequality permits a union bound over $2^N$ products. Also impose simultaneously that for every $S$ and every strict superset $T$, every prefix of cubes for $S$ has sum of the background products on $T\setminus S$ bounded by $p^{2/5}$ in absolute value. This follows by the same argument, even after multiplying the number of events by $O_K(N^K p^{3/5})$. Fix a realization meeting all the requirements.

Process $S$ in increasing size. In one reserved cube for $S$, replace the rows by two copies of each row having a chosen sign product on $S$. This changes the product sum on $S$ by $\pm2^{|S|}$. A product on $T$ is unchanged unless $S\subseteq T$, by orthogonality on the cube. For strict supersets the change is the same signed quantity times the background product on $T\setminus S$.

The discrepancy to be corrected at $S$ is divisible by $2^{|S|}$. Expand $\prod_{u\in S}(1+v_u)$ and use the equality of all proper subproducts, including the empty one. Use a prefix of cubes with the same choice of parity to correct it exactly. The accumulated change on any larger product from earlier steps is $O_K(N^K p^{2/5})=o(\sqrt p)$ by the simultaneous prefix bound, even though the chosen lengths depend on the array. The target true sum for $|S|\le K$ is $O_K(\sqrt p+N)$ by the [complete squarefree estimate](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean) and the omitted rows. Thus $O_K(\sqrt p)$ cubes suffice for each step. This proves property 1. All high products are bounded by $0.9(h-1)\sqrt p+o(\sqrt p)$ including the planted rows, proving property 2 for large enough $K$. Each replacement preserves the integer number of rows.

## Checking all residue coefficients

Let the coefficients be $a_u$ and let $b_u\in[-d,d]$ represent $2a_u$ modulo $p$. Write $n$ for the number of nonzero coefficients including infinity, $h$ for the number of odd $b_u$, and $J$ for the $h$ zero rows of those odd columns. If the nonzero finite coefficients number at most $K$, the distribution is exactly the true one by property 1 and the fixed rows. This includes the maximum, so the periodic theorem gives (1). Henceforth $n>K$.

On the sign cube one can replace the constant infinity coordinate by another independent uniform sign when evaluating the **even** statistic $G_r$. Indeed the conditional distribution for the negative sign is the reflection of the one for the positive sign. Denote the centered residue of the uniform linear combination by $Z$.

### Bounded widths and large steps

The target mean $(pr+2r^2-r)/(p+1)$ is at most $2r$ and equals $r+O(r^2/p)$. For bounded $r$ the uniform probability of each individual residue is $O(1/\sqrt n+1/p)$. To check this, Fourier inversion and Hölder bound it by
$$
 \frac1p\sum_{\xi\in\mathbb F_p}\prod_{u:a_u\ne0}|\cos(2\pi a_u\xi/p)|
 \le \frac1p\sum_{\xi\in\mathbb F_p}|\cos(2\pi\xi/p)|^n .
$$
Use $|\cos(\pi t)|\le \exp(-2\,\mathrm{dist}(t,\mathbb Z)^2)$ and sum the resulting Gaussian over centered residues of $2\xi$. Thus for all $2\le r\le r_0$ with any fixed $r_0$, taking $K$ sufficiently large gives $\mathbb E G_r(Z)\ge 0.9 r^2$. The approximation error from property 3 and discarding the fixed rows is $o(1)$ at these widths, so (1) follows.

Now let $r>r_0$ for a sufficiently large absolute $r_0$. If some $|b_u|>8\sqrt r$, pair sign vectors by flipping that coordinate. Their residues have circular distance greater than $8\sqrt r$, so at least half have magnitude greater than $4\sqrt r$. The uniform mean of $\min(G_r,16r)$ is at least $8r$. Include the extra bounded tests $\min(G_r,16r)/(16r)$ in property 3, so the actual mean is at least $8r-o(r)$, enough even for large $r$.

Assume henceforth $|b_u|\le8\sqrt r$ for all $u$. The ordinary integer sum $U=\sum b_u\epsilon_u$ has $|U|\le8(N+1)\sqrt r=o(p)$ uniformly, including when a sign is replaced by zero. For odd $h$ every ordinary row has $U$ odd and therefore $|x|=(p-|U|)/2\ge p/3$. These rows alone prove (1), since $\min(r^2,p^2/9)>3r$ for sufficiently large $r_0,p$. For even $h$ the ordinary rows have $x=U/2$.

### Ordinary thresholds

Suppose $r\le256(N+1)^2$ and $h$ is even. The error on passing from the uniform sign mean of $G_r$ to the actual mean is $o(1)$ because the loss is at most $O(r^2(p^{-1/20}+N/p))$. Write $W=U/2$, $H=\sum b_u^2/4=\mathbb E W^2$ on independent signs. We have $\mathbb E W^4\le3H^2$ by pairing. If $H\ge64r$, Cauchy–Schwarz gives $\Pr(W^2\ge H/2)\ge1/12$, so the expectation of $\min(W^2,r^2)$ is at least $32r/12$.

If $H<64r$, the loss from capping $W^2+(2r-1)\mathbf1_{W\not\equiv r\bmod2}$ at $r^2$ is at most $1/4$ for sufficiently large $r_0$. Indeed it is at most
$$
      \mathbb E\big[(W^2+2r)\mathbf1_{|W|\ge r-1}\big]
           \le \left(1+\frac{2r}{(r-1)^2}\right)\frac{15H^3}{(r-1)^4}
           =O(1/r).
$$
The sixth-moment bound follows by the fifteen pairings of six positions. When $h>0$ a flip of an odd column interchanges the two parities. The uncapped expectation is $H+r-1/2$, with $H\ge n/4$. This proves (1).

When $h=0$ all $b_u/2$ are integers. Put $A=\sum |b_u|/2$. The maximum requirement gives $A\ge r-1$, including the zero rows. We have $H\ge A$ and $W\equiv A\bmod 2$ on the cube. Thus a parity mismatch or $H\ge r+1$ gives the result with room to absorb the loss. The remaining case requires $A=H=r$, so there are $r$ unit coefficients. Now (1) is exact. On each row the square is at most $r^2$, and only the $r$ rows with a zero on a selected site have the parity adjustment. There the square is at most $(r-1)^2$. The Gram identity gives sum of squares $pr$.

### Large thresholds

Finally let $r>256(N+1)^2$ and $h$ be even. We have $|U|\le r/2$ on every row. If $h=0$ there is no witness to the maximum requirement. Otherwise $h\ge2$. On the $h$ rows of $J$ the actual centered absolute value is at least $(p-r/2)/2$, so the maximum, which is required to reach $r-1$, must come from these fixed rows. On every other row $|x|\le r/4$ and the cap is inactive.

If the number of finite odd coefficients is at most $K$, the total in (1) is identical to the true total. Indeed off the fixed rows we need only the second moment and the parity of $U/2$. On these rows
$$
      (-1)^{U/2}=(-1)^{(\sum b_u)/2}\prod_{b_u\ {\rm odd}}\epsilon_u ,
$$
with the sum in the exponent taken before division and $\epsilon_\infty=1$. Both statistics are matched exactly and the maximum witness is unchanged.

For more than $K$ finite odd coefficients use property 2. Let $F$ be the sum of $(-1)^x$ off $J$. The other fixed rows cost at most $N+1$ in this sum, so
$$
                         |F|\le 0.96(h-2)\sqrt p.
$$
Also the Gram identity gives $\sum_i U_i^2/4=pH$. The omitted rows cost at most $h(N+1)H$ by Cauchy–Schwarz. If $r\le p/3$, every row of $J$ has $G_r(x)=r^2$. On the other $p+1-h$ rows sum the uncapped expression. After subtracting the target in (1) we obtain a lower bound
$$
     (p-h(N+1))H-(p+1-h)/2+(h-2)r(r-1)-(r-1/2)|F|.
$$
Using $H\ge h/4$, this is at least
$$
 (h-2)\left(\frac p4+(r-1/2)^2-0.96\sqrt p\,(r-1/2)\right)-O((N+1)^3).
$$
The parentheses are at least $(1-0.96^2)p/4$, so this is positive. If $r>p/3$ each row of $J$ contributes at least $p^2/16$ by the lower bound on its magnitude. Their sum alone exceeds the target since $h>K$. This proves (1) at every width.

## What the construction rules out

The planted rows can be assigned to any $N$ finite labels away from the fixed zero rows. Their sum on the chosen finite columns is $N^2$. Even integrality, true small marginals, the entire Gram matrix on the puncturing and every periodic threshold for every residue combination on those columns allow this. The proof never imposes that the same labels interpolate all the columns, nor does it test linear combinations using the missing columns. Enforcing either condition would require an additional argument.
