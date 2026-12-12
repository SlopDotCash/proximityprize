# Common agreement sets across prime fields for Laurent centers

At length $n=2^{30}$, consider the four first-failure ceilings $e$
from [the list experiments](grand-list-experiments.md#what-still-needs-a-proof).
An improvement by one error would require a list above budget at
$s_0=n-e+1$ agreements. We bound how many agreement patterns can
occur in common across **any 31 distinct primes** in the indicated
Laurent model. This includes support sets built by mixing different
dyadic quotient sizes.

| Rate | $e$ | $s_0$ | $L_0$ | $N_0$ | Common patterns at most |
|---:|---:|---:|---:|---:|---:|
| $1/2$ | 524287967 | 549453858 | 6291473 | 128 | 23951146041928082866135587776380551750 |
| $1/4$ | 794820609 | 278921216 | 5242880 | 128 | 4299074680733907393985381161600 |
| $1/8$ | 931135489 | 142606336 | 4194304 | 128 | 614965786737727286400 |
| $1/16$ | 1002438657 | 71303168 | 2097152 | 256 | 142288257910903254700704000 |

## Statement and scope

Fix a row, with $k$ equal to the rate times $n$, and fix any integer
$s_0\le s\le n$. For each prime $2^{254}<p<2^{256}$ with $n\mid p-1$
in the chosen set of 31, index a coset by $x_j=c_p z_p^j$, where
$c_p\ne0$ and $z_p$ has order $n$. A pattern is an $s$-subset of
$\mathbb Z/n$ in these exponent coordinates. Both $c_p$ and $z_p$
may vary with the prime.

For each prime choose a received word outside the code, given by a Laurent polynomial
$y$ with exponents in
$$
              [-a,s-a],\qquad 0\le a\le s-k+1.
$$
The integer $a$ and the coefficients may vary with the prime.
A pattern occurs if some polynomial $f$ of degree below $k$ agrees
with $y$ at every indexed site of that pattern. Use one center per
prime. Arbitrary positive interleaving widths are allowed when the
rows at each prime use a common window. Pack the rows with an
indeterminate as in [the marked-set argument](exchanged-hits.md#1-marked-sets-and-common-columns).

The table bounds the intersection of the 31 collections of patterns.
Each bound is below $2^{126}\le\lfloor p/2^{128}\rfloor$. Thus an
over-budget construction using a fixed family of patterns in this
window cannot work throughout the sponsor range. No assumption on
the internal structure of the patterns is needed. This leaves open
families changing with the field, wider windows, and other rational
denominators such as [the cubic divisor](new-quotient.md#the-joint-remainder).
It gives no bound of this size for a list at a single prime.

## From a Laurent window to power sums

A codeword center has list size one at $s>k-1$ and cannot witness
failure. For the centers considered here, $X^a(y-f)$ is nonzero
and has degree at most $s$.

For each occurring pattern $S$ the residual is therefore a nonzero
scalar multiple of $\prod_{j\in S}(X-x_j)$ and the hit set is exactly
$S$. Different patterns require different messages, and each pattern
determines at most one message by interpolation. More generally the
proof works directly with these scaled locator identities. The
coefficient scalings can depend on the pattern.

Above degree $a+k-1$ all coefficients of the residual are fixed.
If $s-a-k\ge1$, normalizing the leading coefficient gives the first
$s-a-k$ coefficients after the leading one in the monic locator.
Likewise the bottom $a$ coefficients are fixed, so if $a\ge2$
normalizing the nonzero constant gives the first $a-1$ coefficients
after the leading one of the monic reciprocal locator. Newton's
identities give the corresponding power sums of the sites or their
inverses, as in [the stabilizer reduction](named-cubic-stabilizer.md#the-pole-fibre-supplies-an-extra-comparison).
Since the two lengths sum to $s-k-1$, one is at least
$L=\lfloor(s-k)/2\rfloor$. Canceling the coset scalar, any two common
patterns $S,T$ have integer difference $\delta=1_S-1_T$ satisfying
$$
         \sum_{j=0}^{n-1}\delta_j z_p^{\epsilon_p r j}=0
         \quad(1\le r\le L),\qquad \epsilon_p\in\{1,-1\}.       \tag{1}
$$
The direction can differ across primes.

## Repeated cyclotomic comparison

Start with $b=1$. Inductively assume $\delta$ is constant on each
residue class modulo $M=n/b$, of size $b$. For $b\le L$ form the
integer polynomial
$$
            F(X)=\sum_{j=0}^{M-1}\delta_j X^j .
$$
For every odd $u\le\lfloor L/b\rfloor$, equation (1) at $r=bu$
says $b F(z_p^{\epsilon_p b u})=0$. Thus $F$ vanishes at
$J=\lceil\lfloor L/b\rfloor/2\rceil$ distinct primitive $M$th roots
for each prime, and $b$ is invertible.

Use the determinant of multiplication by $F$ modulo
$\Phi_M=X^{M/2}+1$ in the integer power basis. As in
[the exchange transfer](exchanged-hits.md#3-transfer-and-finite-charge-maxima),
evaluation at those roots gives $J$ independent left null vectors
modulo $p$ by Vandermonde. Smith normal form thus makes the determinant
divisible by $p^J$. Here we multiply these divisibilities over all
31 primes since the compressed coefficient vector is common.

Over the complex numbers the determinant is the product of $F$ over
the $M/2$ primitive roots. The sum of squared magnitudes over **all**
$M$th roots equals $M\sum_{j<M}\delta_j^2$ by orthogonality. Hence
the mean square over primitive roots is at most
$$
     2\sum_{j<M}\delta_j^2\le\min(2M,4s/b).
$$
Indeed the uncompressed difference is supported on at most $2s$
entries. If this last bound is at most $2^A$, arithmetic-geometric
mean bounds the squared determinant by $2^{AM/2}$. A nonzero squared
determinant would exceed $2^{2\cdot254\cdot31J}$. The verifier checks
$$
                  2\cdot254\cdot31J> A M/2
$$
at each required dyadic $b$ as follows.

* For half and quarter rate take $A=31$ and test at $L_0=\lfloor(s_0-k)/2\rfloor$.
* For eighth and sixteenth rate up to $s=n/4$ use $A=30$ and test at
  $L_0$. From $s=n/4$ onward use $A=31$ and test at $\lfloor(n/4-k)/2\rfloor$.

For a larger $L$, the same $b$ only increases or preserves $J$.
At any newly included $b$, $J\ge1$ and $M$ is smaller than at the
largest previously tested $b$, where $J=1$. This covers the whole
range.

The determinant vanishes, so irreducibility gives $\Phi_M\mid F$.
Since $\deg F<M$, opposite coefficients agree. This makes $\delta$
constant on classes of size $2b$ and completes the induction.

## Counting common patterns

Put $H$ equal to the smallest power of two strictly above $L$ and
$N=n/H$. Write $H_0,N_0$ for the corresponding values at $L_0$.
All pairwise differences are constant on the same $N$ fibers of
size $H$. In a reference pattern, every partially filled fiber must
therefore be identical throughout the family. On any remaining fiber
a pattern can only choose all or none. The number $m$ of full fibers
is fixed, and
$$
     m\le\lfloor s/H\rfloor\le\lfloor k/H\rfloor+1
$$
because $s-k<2H$. The common count is at most $\binom Nm$, hence at
most
$$
          \binom{N_0}{\min(N_0/2,\lfloor k/H_0\rfloor+1)}
$$
by increasing the ground set and maximizing over feasible sizes.
This gives the table for every allowed $s$.

## Arithmetic witnesses

The [standalone verifier](../../../scripts/probes/fourth_order_lists/common_laurent_lists.py)
also exhibits 31 distinct primes in the sponsor range. For
$p=b2^{128}+1$ scan odd $b$ down from $2^{128}-1$, keeping
$3^{(p-1)/2}\equiv-1\pmod p$. The first and last retained coefficients
are 340282366920938463463374607431768211201 and
340282366920938463463374607431768204301. As in
[the finite exchange certificates](compatible-exchanges.md#crossings-and-reproduction),
the order of three modulo any prime divisor is divisible by $2^{128}$,
so the divisor exceeds $\sqrt p$. This proves primality and each
$p-1$ is divisible by $n$.

Run the arithmetic checks with Python assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/common_laurent_lists.py

The comparison across primes and its application to Laurent centers
are written arguments. The script checks the exponents, cardinalities
and prime witnesses.
