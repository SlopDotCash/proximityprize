# Dyadic punctures with any number of retained errors

Let $n=2^\nu$ and $k=n/d$ for $d\in\{2,4,8,16\}$. Take a prime
$p\equiv1\pmod n$ and evaluate on any multiplicative coset of
size $n$ over $\mathbb F_p$. At any fixed positive interleaving
width let $L(t)$ be the largest list at $t$ or more joint agreements
with one received word. Put $P=\binom n{k+1}/n$.

For $p>2^{n/4}$ the following bound holds uniformly in these rates
and widths as $n$ grows.
$$
                   L(k+2)\le 1+P\,2^{-\Omega((\log_2 n)^{3/2})}.
$$
Consequently for every fixed $A>0$ and all sufficiently large
dyadic lengths the **first failing error count is $n-k-1$** when
$$
          \lceil P/n^A\rceil\le B=\lfloor p/2^{128}\rfloor<P .
$$
The field sizes in this interval automatically satisfy the
characteristic hypothesis for large $n$. The interval contains
primes in the required progression, as shown below. This is a
written large-characteristic result. At length $2^{30}$ it does
not reach the two named primes or the 256-bit sponsor range.

The idea is to retain $s$ errors in a small coset along with $k+1$
hits. A local equation may hold on an entire family of tuples with
fixed product. We count only tuples for which finitely many specified
motions change the equation to first order. Varying one omitted hit
makes the cost of that restriction small.

## A finite bound at every higher agreement level

Here $1\le k<n$ can be arbitrary. Take $s\ge2$ and a divisor $b$
of $n$, and put $M=n/b$. Define
$$
 R=(s+1)!\prod_{j=0}^s\binom sj,\qquad
 V=3^{s(s-1)},\qquad C=\big(s(s+1)R^2\big)^s,\qquad
 m=\left\lfloor\frac{n-k}{2b}\right\rfloor.
$$
Assume
$$
        k+2>V,\qquad m\ge s+V,\qquad p>R^{M/4}.
$$
These imply $k+s+1\le n$ and $M\ge2m>2$. Write
$(m)_j=m(m-1)\cdots(m-j+1)$. For $2\le r\le n-k$ set
$$
 W=(k+2-V)(m)_{s-1}(m-s+1-V),\qquad
 W_r=W\frac{\binom{k+r}{r-1}}{k+2}.
$$
Then
$$
 \boxed{L(k+r)\le1+\left\lfloor
          \frac{bC\binom n{k+s+1}}{W_r}\right\rfloor .}       \tag{1}
$$
A rational lower bound on the row count suffices here. In the
range $2(k+r)>n+k-1$ the elementary bound $L(k+r)=1$ already
follows from the intersection of any two sets of hits.

### The column equation

Normalize the large coset by rescaling the variable. Pack the
interleaving rows as coefficients in an indeterminate, over the
field $K=\mathbb F_p(Z)$, as in
[reflection sampling](reflection-list-sampling.md#all-widths).
This preserves joint hits and distinctness. Partition the grid into
$b$ cosets of the subgroup $\mu_M$.

A column is a set $U$ of $k+s+1$ sites together with one such coset
$H$. A message $f$ contributes through an **ordered** tuple of all
its errors $u_1,\ldots,u_s$ on $U$, required to lie in $H$.
Each tuple determines at most one message in that column by the
other $k+1$ sites. Write $L_D(X)=\prod_{a\in D}(X-a)$ for a locator
and $y$ for the packed received word. On polynomials of degree at
most $s$ set
$$
 \Phi_U(Q)=\sum_{a\in U}\frac{y(a)Q(a)}{L_U'(a)}
          =\sum_{i=1}^s\frac{y(u_i)-f(u_i)}{L_U'(u_i)}Q(u_i).
$$
The omitted sum for $fQ$ is zero by the leading coefficient of
Lagrange interpolation, since $\deg(fQ)\le|U|-2$. If the column
has any tuple then $\Phi_U$ is nonzero by interpolation at its errors.
It kills the locator of every tuple in the column.

### Testing motions

Let $\mathcal V$ consist of the signed maximal-minor vectors of
all rationally independent sets of $s-1$ ordered rows in
$\{-1,0,1\}^s$. There are at most $V$ vectors. They are nonzero
and each coordinate has absolute value at most
$(s-1)^{(s-1)/2}$ by Hadamard. This is at most $V$ since
$s-1\le 9^s$, and $V<m<p$. In particular every nonzero coordinate
remains nonzero in the prime field. Any family of ternary rows of
rational rank below $s$ is annihilated by some such vector. Choose
a basis from that family and extend it to $s-1$ rows using standard
coordinate vectors, then use cofactor expansion.

Retain a tuple only if for **every** $v\in\mathcal V$ one has
$$
 \left.\frac{d}{dz}\Phi_U\left(\prod_{i=1}^s(X-u_i z^{v_i})\right)
 \right|_{z=1}\ne0 .                                         \tag{2}
$$
Negative exponents are allowed since differentiation takes place
in Laurent polynomials. For example, imposing a fixed product on
two sites allows all motions $(uz,v/z)$. The condition (2)
excludes such a component.

### At most $C$ ordered tuples per column

An empty column needs no argument. Otherwise write $H=c\mu_M$
and rescale every locator to $c^{-s}L(cX)$. This is a fixed
invertible linear change of coefficient vectors. All the rows now
come from tuples in $\mu_M^s$ and their span has dimension
$1\le h\le s$. Choose $h$ actual rows as a basis and $h$ pivot
columns with nonzero determinant. Membership of a variable row
in the span is equivalent to vanishing of the minors with these
pivots and one additional column, on the basis rows and variable row.
There are at most $s+1$ such tests.

At an actual tuple expand each determinant as a sum of signed
$M$th roots. A coefficient of $X^j$ has $\binom sj$ monomial
terms, and each selected column occurs once in each permutation.
Thus the total term count is at most $R$. Choose a generator
$\xi$ of $\mu_M$ in the prime field, write the sites as its powers,
and lift those exponents to a complex primitive root $\zeta$.

We give the transfer in detail because it allows a smaller
characteristic than the direct bound $p>R^{M/2}$. The chosen
minor vanishes at $\xi$. It also vanishes at $\xi^{-1}$. Indeed
inverting all roots replaces each locator by its reciprocal
polynomial divided by its nonzero constant term. This reverses
coefficient columns up to row scalings. **All** minors of size
$h+1$ on these rows vanish, even if the reversed columns do not
contain the selected pivots. The entries are in the prime field,
although the functional was defined over $K$.

As in [two-root transfer](cubic-inverse.md#why-the-inverse-needs-a-field-hypothesis),
the norm of the lifted determinant is divisible by $p^2$.
Multiplication by the lift on $\mathbb Z[\zeta]$ has that norm as
determinant. Modulo $p$ its image lies in the two independent
evaluation kernels at $\xi$ and $\xi^{-1}$, which are distinct
since $M>2$. Thus the integral matrix loses at least two ranks
modulo $p$, giving the divisibility by Smith normal form. Every
conjugate has absolute value at most $R$, so a nonzero norm would
have size at most $R^{M/2}<p^2$. Hence the lift vanishes.

Since $\zeta$ has minimal polynomial $X^{M/2}+1$, the signed
summands can be paired to cancel. To see this absorb signs by
adding $M/2$ to exponents and compare the two coefficients over
each residue modulo $M/2$. Each cancelling pair gives an equation
$$
                   T^a=c_a,\qquad a\in\{-1,0,1\}^s
$$
on the scaled variable tuple $T$. The constants use only the fixed
basis, signs and choice of terms. Each variable-row monomial is
squarefree and occurs just once per determinant term. A variable
tuple which itself supplied a basis row is treated in the same way,
keeping its basis copy fixed.

The exponent rows from all these pairings must span rational rank
$s$ for every retained tuple. Otherwise take $v\in\mathcal V$
annihilating all of them. Each cancellation persists identically
under $T_i\mapsto T_i z^{v_i}$, also over the prime field.
The moving row then remains in the basis span over $K(z)$ by the
pivot tests. Undo the rescaling to conclude that the expression
inside the derivative in (2) vanishes identically, a contradiction.

There are at most $(s+1)R^2$ possible term pairs across all the
tests, independent of the tuple. Choose $s$ with independent rows
and call their exponent matrix $E$. On writing the sites as powers
of $\xi$, a nonempty solution set is a translate of the kernel
of $E$ modulo $M$. If the Smith diagonal is $d_i$, its cardinality
is $\prod_i\gcd(|d_i|,M)\le|\det E|\le s^{s/2}\le s^s$.
Counting all choices gives $C$ as claimed. The count already
allows permutations of error sites.

### At least $W_r$ incidences per remaining message

At most one message can have fewer than $(n-k)/2$ errors since
distinct messages have distance at least $n-k+1$. Set it aside.
For each remaining member choose one small coset containing at
least $m$ errors and fix a pool of exactly $m$ of them.

First mark exactly $k+2$ hits $A$. For an ordered tuple $S$ from
the pool and a site $x\in A$ use the column with
$U=(A\setminus\{x\})\cup S$. Put
$$
               \lambda(u)=\frac{u(y(u)-f(u))}{L_A(u)}\ne0.
$$
The derivative in (2) is
$$
                     -\sum_i v_i\lambda(u_i)(u_i-x).          \tag{3}
$$
Indeed the differentiated locator evaluated at $u_i$ gives
$-v_i u_i L_S'(u_i)$, and
$L_U'(u_i)=L_S'(u_i)L_A(u_i)/(u_i-x)$.

For fixed $v$ the expression is identically zero in $x$ only if
both $\sum_i v_i\lambda(u_i)$ and $\sum_i v_i u_i\lambda(u_i)$
vanish. Fix an index $j$ with $v_j\ne0$ and all entries other
than $u_j$. The first equation determines $v_j\lambda(u_j)$,
necessarily nonzero for a solution. The second then determines
$u_j$ uniquely. Thus at most $(m)_{s-1}$ ordered tuples are lost
to this direction for every $x$. Removing the union over directions
leaves at least $(m)_{s-1}(m-s+1-V)$ tuples. For each of them
every direction forbids at most one final site $x$, leaving at
least $k+2-V$ choices. These are distinct column and ordered-tuple
incidences, proving the row estimate $W$.

For $k+r$ marked hits first omit $r-2$ of them and then apply
the argument to the remaining $k+2$. A given column and ordered
tuple determine the set of $r-1$ omitted sites from the fixed marks.
At most $r-1$ of the constructions lead to that same incidence,
according to the last omitted site. Dividing the lower estimate
by this multiplicity gives the factor
$$
              \frac{\binom{k+r}{r-2}}{r-1}
                 =\frac{\binom{k+r}{r-1}}{k+2}.
$$
There are $b\binom n{k+s+1}$ columns. The two bounds on their
incidences give (1).

## Savings and a nonempty budget interval

The ratio to $P$ of the unrounded term after the one in (1) is
$$
       \rho_r=\frac{bCn}{W_r}
              \prod_{i=0}^{s-1}\frac{n-k-1-i}{k+2+i}.
$$
For fixed $s,r$, bounded $b$ and the four stated rates this is
$O_{s,r,b}(n^{-(s+r-2)})$. Now set $l=\log_2 n$ and take
$s=\lfloor\sqrt l/4\rfloor$ for sufficiently large $l$. Let
$b$ be the smallest power of two at least $\log_2 R$. Then
$R^{M/4}\le2^{n/4}$ and $b$ divides $n$ for large $n$.

Indeed $\log_2 R\le3s^2$ by bounding each binomial by $2^s$
and $(s+1)!$ by $(s+1)^{s+1}$. Thus $b\le6s^2$,
$\log_2 C\le8s^3$ and $V\le2^{2s^2}\le n^{1/8}$.
Eventually $k+2-V\ge n/32$ and $m-s+1-V\ge n/(16b)$ since
$m\ge n/(4b)-1$. These also imply the finite size hypotheses.
It follows that
$$
 \log_2\rho_2\le \log_2(32b)+8s^3+s\log_2(256b)-sl
                     \le -sl/4
$$
for sufficiently large $n$, using $8s^2\le l/2$. This proves the
claimed saving.

For the size of $P$ put
$H_d=\log_2(d^d/(d-1)^{d-1})/d$. The binomial distribution with
success probability $1/d$ has a mode at $k=n/d$. Bounding its
modal probability between $1/(n+1)$ and one gives
$$
 \frac{2^{nH_d}}{2n(n+1)}\le P\le 2^{nH_d},
$$
using $1/2\le(n-k)/(k+1)\le n$. Each $H_d>5/16$ by exact
power comparison. Thus $P/n^A$ is exponentially large and the
budget lower bound forces $p>2^{n/4}$ eventually. The singleton
term is absorbed, so $L(k+2)\le B$. At $k+1$ agreements the
[prescribed-product construction](prescribed-product-list-thresholds.md#a-lower-bound-for-a-multiplicative-domain)
gives at least $\lceil P\rceil>B$ messages by grouping locators
by their constant coefficient. This gives the stated first failure.

For actual primes set $X=2^{129}P/n^A$. For large $n$, every prime
in $(X,2X]$ meets the budget inequalities. Since $\log X=\Theta(n)$,
the [Siegel–Walfisz theorem, Theorem 10.11](https://kskedlaya.org/ant/chap-errorbounds2.html)
gives primes congruent to one modulo $n$ in this interval for
all sufficiently large dyadic $n$. The main term has order
$X/(\varphi(n)\log X)$ and dominates the uniform
$O(X/(\log X)^4)$ error. This is an asymptotic existence statement,
with no assertion about primes at a particular tabulated length.

The interval is rate-specific. In the half-rate interval all
three lower-rate values of $\binom nk$ are eventually below $B$
since $H_d<1$ for $d>2$. Interpolation bounds the list at $k$
agreements by this binomial. At $k-1$ agreements the scalar multiples
of one locator already exceed $B$. The simultaneous first failures
are therefore $n/2-1,3n/4+1,7n/8+1,15n/16+1$, as in the
[unbounded-length family](prescribed-product-list-thresholds.md#a-prime-field-family-of-unbounded-dyadic-length).

## The sharper pair count at length $2^{30}$

For $s=2$ use the [dyadic transposition bound](dyadic-joint-minor-transfer.md#involutions)
on each small coset instead of the general column cap. The
[single-minor condition](../../../ArkLib/Research/ProximityGap/Frontier/DyadicMeanPairTransfer.lean)
is $p>54^{M/8}$. Here count unordered, nonantipodal error pairs
and test only $v=(1,-1)$. Write
$\alpha=\Phi_U(1),\beta=\Phi_U(X),\delta=\Phi_U(X^2)$.
Each pair $u,v'$ satisfies
$$
               \alpha uv'-\beta(u+v')+\delta=0.
$$
By the two nonzero evaluation weights of the syndrome,
$\alpha\delta-\beta^2$ is their product times $(u-v')^2$ and
is nonzero. The equation represents a projective involution.
The motion derivative is $-\beta(u-v')$, so inversion is excluded.
Nonantipodality excludes negation, the only nonidentity involutory
scaling. Distinct pairs are disjoint by uniqueness of the image.
If there are at least two pairs the map is defined over the prime
field since three point images there determine it. Conjugating
by the coset scalar preserves these exclusions. Consequently at
most three pairs survive in a column.

For a message with $e$ errors distributed as $e_i$ across the
cosets there are at least
$$
 \sum_i\left(\binom{e_i}2-\lfloor e_i/2\rfloor\right)
 \ge \frac{e(e-2b)}{2b}
$$
such pairs before the motion test. For any distinct pair the two
moments cannot both vanish, so at most one marked hit is forbidden
in (3). As in [reflection sampling](reflection-list-sampling.md#weighted-samples),
using every $k+2$ subset of the $n-e$ hits gives a further factor
$\binom{n-e}{k+1}(k+1)/(k+2)$ after dividing by the possible choices
of the final omitted site.

Set $e_0=n-k-2$. At $e=e_0$ the row lower bound is
$e_0(e_0-2b)(k+1)/(2b)$. For $e<e_0$ and after setting aside the
possible singleton, $e\ge e_0/2$ and the hit factor increases by
at least $(k+3)/2$. The same lower bound follows from $e_0>4b$
and $(k+3)(e_0-4b)\ge8(e_0-2b)$, checked in each row below.
Thus
$$
 L(k+2)\le 1+\frac{6b^2\binom n{k+3}}{e_0(e_0-2b)(k+1)}
           \le 1+c_d P/n^2 .
$$

| Rate | $b$ | $c_d$ | Required prime size |
|---|---:|---:|---|
| $1/2$ | 1 | 48 | $p>54^{n/8}$ |
| $1/4$ | 1 | 384 | $p>54^{n/8}$ |
| $1/8$ | 2 | 12288 | $p>54^{n/16}$ |
| $1/16$ | 4 | 393216 | $p>54^{n/32}$ |

In each row $H_d>\log_2(54)/(8b)+1/16$. Thus even the lower
budget endpoint $\lceil 1+c_dP/n^2\rceil$ forces the required
prime size, by the displayed lower bound on $P$. The endpoint
is below $P$ at this length. This comparison of sizes does not
certify a particular prime in the interval.

## Arithmetic checks

Run `python3 -B scripts/probes/fourth_order_lists/dyadic_punctures.py`.
The [verifier](../../../scripts/probes/fourth_order_lists/dyadic_punctures.py)
gives the largest integer $g$ with $\rho_2\le2^{-g}$ for these
examples. It also checks the more conservative choice
$b\ge4\log_2 R$, the pair table and the general $r$ formula by
direct binomial comparison at $n=64$.

| $\log_2 n$ | $s$ | $b$ | Half | Quarter | Eighth | Sixteenth |
|---:|---:|---:|---:|---:|---:|---:|
| 64 | 3 | 8 | 115 | 111 | 107 | 103 |
| 96 | 3 | 8 | 211 | 207 | 203 | 199 |
| 128 | 3 | 8 | 307 | 303 | 299 | 295 |
| 256 | 4 | 16 | 869 | 864 | 859 | 854 |
| 1024 | 8 | 64 | 7242 | 7233 | 7224 | 7215 |
| 4096 | 16 | 256 | 58811 | 58794 | 58777 | 58760 |

For $s=3$ the 729 ternary matrices give 68 distinct nonzero
cofactor vectors. The script checks (3) at ten omitted sites for
each of 120 ordered triples over $\mathbb F_{257}$, including six
triples with an identically vanishing test. A separate order-eight
example over $\mathbb F_{65537}$ satisfies $216^2<p<216^4$.
It checks reversal, all 216 signed terms per vanishing determinant,
opposite pairings and full exponent rank for the two surviving
triples among five unordered candidates. These small controls
exercise the local identities independently of the large size
hypotheses. They do not enumerate received words or formalize (1).
