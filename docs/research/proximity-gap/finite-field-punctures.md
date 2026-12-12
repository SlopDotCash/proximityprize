# Finite-field bounds and a lifting obstruction for dyadic punctures

On $G=\mu_n$ of order $n=2^{30}$ in characteristic $p>2^{40}$,
a projectivity other than a scaling or reciprocal scaling carries at
most **3,142,144** sites back into $G$. This improves the
[graded rectangular estimate](reflection-list-sampling.md#graded-stepanov-constraints)
of 3,143,679 by counting the rank of each Taylor test after the
earlier tests vanish. It gives a smaller sufficient list budget at
$k+2$ agreements.

There is a separate limitation on the [dyadic puncture argument](dyadic-punctures.md).
For every prime $2^{254}\le p<2^{256}$ with $n\mid p-1$, a column
with eleven retained errors can pass all prescribed motion tests
and have a zero locator determinant that lifts to a nonzero complex
determinant. This includes the sponsor primes admitting this grid.
Both results are written proofs with arithmetic checks. Neither
changes the production first-failure bounds.

## Conditional Taylor rank

Let $G$ have order $n$ in a field of characteristic $p$ and let
$g$ be an invertible projectivity over that field or an extension.
Write $S_g=\{x\in G:g(x)\in G\}$. First assume that the zero and
pole of $g$ are distinct from $0,\infty$. Take positive integers
$A,B,C,D$ with
$$
 AC\le n,\qquad A-1+n(C-1)<p,\qquad D\le p.
$$
Define
$$
 r_i=A+2i-2\lfloor i/B\rfloor-2\lfloor i/C\rfloor .
$$
Then
$$
 ABC>\sum_{i=0}^{D-1}\max(0,r_i)
 \quad\Longrightarrow\quad
 D|S_g|\le A-1+n(B+C-2).                                      \tag{1}
$$
For $B,C\ge2$ one may drop the positive part. It matters for
unrestricted parameters since a negative degree allows only the
zero polynomial.

Consider the auxiliary function
$$
 Q(X)=\sum_{a<A,\ b<B,\ c<C}\lambda_{abc} X^{a+nc}g(X)^{nb},
$$
with indices starting at zero. These functions are independent.
In a dependence take the least occupied $b$, divide by $g^{nb}$
and specialize at the finite nonzero zero of $g$. The coefficient
polynomial would vanish to order at least $n$. Its at most $AC$
distinct exponents are below $p$, so this is impossible. Indeed the
first $h$ Taylor coefficients of $h$ powers at a nonzero point form
an invertible matrix after removing nonzero row and column scalars.
The entries then have the form $\binom{e_j}{i}$, with determinant
a Vandermonde divided by $\prod_{i<h}i!$.

Use the rational tests $R_i(X)=[T^i]\mathcal R(X,T)$, where
$$
 \mathcal R(X,T)=\sum_{a,b,c}\lambda_{abc}(X+T)^a
 \left(\frac{X+T}{X}\right)^{nc}
 \left(\frac{g(X+T)}{g(X)}\right)^{nb}.
$$
At a matched site these are the Taylor coefficients of $Q$.
Each finite pole of $R_i$ lies at zero or at the zero or pole of $g$,
with order at most $i$. At infinity the growth exponent is at most
$A-1-i$. This follows by expanding the ratios of linear factors
as powers of $1+T/(X-r)$ at the finite distinguished points $r$.

Suppose now $R_0,\ldots,R_{i-1}$ vanish identically.
At zero set $X=u$, $T=uZ$. For every $h\ge0$ the coefficient of
$u^h$ in $\mathcal R$ belongs to
$$
 \sum_{c<C}(1+Z)^{nc}F[Z]_{\le h},
$$
where $F$ is the working field. Indeed the remaining regular factors
have coefficient degree in $Z$ at most their order in $u$, by
expanding $g(u(1+Z))$ and the inverse of $g(u)$.
This space is spanned by at most $C(h+1)$ powers of $1+Z$.
If $C(h+1)\le i$, the first $i$ zero Taylor coefficients force
the coefficient at $Z^i$ to be zero too. To see this, combine
exponents equal modulo $p$ before applying the Vandermonde argument.
Even for negative exponents the coefficients through degree $p-1$
depend only on that residue, by the binomial formula. As
$[Z^i]\mathcal R=u^i R_i(u)$, this saves $\lfloor i/C\rfloor$
orders at zero.

At infinity put $X=1/u$, $T=XZ$ and multiply by $u^{A-1}$.
The $a$ factor now contributes $u^{A-1-a}(1+Z)^a$.
Writing $g(1/u)$ as a regular unit, its shifted argument replaces
$u$ by $u/(1+Z)$. In the coefficient at $u^h$ the exponents
apart from $nc$ therefore lie between $A-1-h$ and $A-1$.
This again gives at most $C(h+1)$ powers, saving
$\lfloor i/C\rfloor$ orders on $u^{A-1-i}R_i(1/u)$.

At a zero or pole $r$ of $g$ put $X=r+u$, $T=uZ$.
The distinguished factors are $(1+Z)^{nb}$ or $(1+Z)^{-nb}$.
All remaining regular factors satisfy the same coefficient degree
bound as at zero. Thus each point saves $\lfloor i/B\rfloor$.
After clearing the three finite poles at their reduced orders,
the growth bound at infinity gives polynomial degree at most
$r_i-1$. On the previous kernel the new test has rank at most
$\max(0,r_i)$. Summing gives a nonzero $Q$ under (1).
Clearing its denominator to power $n(B-1)$ gives degree at most
$A-1+n(B+C-2)$. The denominator is a unit at every matched site,
so their multiplicities are at least $D$, proving (1).

For a projectivity other than a scaling or reciprocal scaling, at
least one zero or pole is finite and nonzero. Invert the output if
needed to make it the zero, preserving the match count. If the other
distinguished point coincides with zero or infinity, there are at
most two finite pole locations of order at most $i$ for $R_i$.
Coincident factors simply combine their exponents. The growth bound
at infinity is unchanged, so the rank is at most $A+i$. Thus (1)
also covers these cases whenever $2/B+2/C\le1$.

### Exact parameters

At $n=2^{30}$ take $(A,B,C,D)=(1049601,2044,1023,1047380)$.
Here $AC=n-1$, $A-1+n(C-1)\le2^{40}$ and $2/B+2/C\le1$.
For $D=qb+r$ with $0\le r<b$ the floor sum is
$\sum_{i<D}\lfloor i/b\rfloor=bq(q-1)/2+rq$.
Hence the new rank bound is $2194727970360$ against dimension
$2194728286212$, a surplus of $315852$. The former count
$D(A+D-1)$ exceeds this dimension by $1606626188$.
Dividing the cleared degree $3291019740160$ by $D$ and rounding
down gives $3142144$ matched sites, hence at most $1571072$
transpositions.

For an independent check over $\mathbb F_{257}$ take $n=32$,
$g(X)=(X-1)/(X-2)$ and $(A,B,C,D)=(8,7,4,12)$.
Evaluating $R_i$ at $A+2i$ distinct ordinary sites detects identity
by the original degree bound. Direct elimination, retaining all
earlier pivots, gives ranks
$8,10,12,14,14,16,18,18,18,20,22,24$. The sum is $194$, attaining
the new bound. The source dimension is $224$ and the former count $228$.

## Columns and averaging

Use the [column functional and motion tests](dyadic-punctures.md#the-column-equation)
with the full subgroup as one coset. Rescaling a multiplicative coset
to $G$ and packing the interleaving coordinates in one indeterminate
preserve all hits. Fix the first $s-2$ entries of a retained ordered
tuple and multiply the input of the functional by their locator.
The resulting functional on quadratics is a sum of evaluations
at the two remaining sites $u,v$ with nonzero weights $c_u,c_v$.
Its moments $\alpha,\beta,\delta$ at $1,X,X^2$ satisfy
$$
 \alpha uv-\beta(u+v)+\delta=0,\qquad
 \alpha\delta-\beta^2=c_uc_v(u-v)^2\ne0 .
$$
Thus $u,v$ are exchanged by $z\mapsto(\beta z-\delta)/(\alpha z-\beta)$.
The motions on the last two coordinates $(1,-1)$ and $(1,1)$
occur up to sign by completing the orthogonal ternary row with
the first $s-2$ coordinate rows. The first motion excludes inversion
since its derivative is $-\beta(u-v)$. The second excludes negation,
for which the equation is proportional to $u+v=0$. This leaves a
non-dihedral involution. Consequently a valid ordered column cap is
$$
 C_{\rm ff}(s)=(n)_{s-2}\,3142144
$$
with falling factorial notation. One can substitute this cap in
[the finite row bound](dyadic-punctures.md#a-finite-bound-at-every-higher-agreement-level)
for $b=1$ and $p>2^{40}$, retaining its two size hypotheses.
Every additional free coordinate costs a factor of order $n$.

For pairs one can do better on average. Set $k=n/d$ for
$d=2,4,8,16$, $m=k+3$, $T=1571072$. In a uniform $m$-subset
let $Y$ be the maximum of one and the surviving transposition counts
of all non-dihedral involutions. For $2\le j\le T$,
$$
 \mathbb E\binom Yj\le
 H_j:=3\binom n4\frac{\binom Tj}{\binom T2}
                  \frac{\binom m{2j}}{\binom n{2j}} .
$$
Indeed two disjoint pairs determine at most one involution by three
point images. Thus the sum of $\binom{T_g}2$ over maps with at least
two pairs is at most $3\binom n4$, where $T_g$ counts all their
pairs in $G$. The quotient $\binom{T_g}j/\binom{T_g}2$ increases
weakly with $T_g$. Multiply by the survival probability of the
$2j$ distinct endpoints and bound the maximum by the sum.

For $t\ge j-1$, put $x=\max(t+1,\lfloor jt/(j-1)\rfloor)$.
The ratio $(z-t)/\binom zj$ on integers $z>t$ increases weakly
from $z$ to $z+1$ exactly when $(j-1)(z+1)\le jt$.
Thus $\mathbb EY\le t+(x-t)H_j/\binom xj$.
Use the [all-width row estimate](average-involution-list.md)
with $e=n-k-1$, $P=\binom n{k+1}/n$ and $L$ the maximum list size.
A member with at most two errors forces uniqueness by minimum
distance. Otherwise the row estimate gives
$$
 \frac{L(k+2)}P\le
 \frac{ne(e-1)\lceil\mathbb EY\rceil}
 {(k+2)(k+3)(k+1)\left(\binom{e-1}2-\lfloor(e-1)/2\rfloor\right)} .
$$

| Rate | $t$ | $j$ | Mean ceiling | Upper bound on $10^{12}L(k+2)/P$ |
|---|---:|---:|---:|---:|
| $1/2$ | 398320 | 7403 | 398373 | 5.53 |
| $1/4$ | 101307 | 3323 | 101337 | 11.26 |
| $1/8$ | 26153 | 1630 | 26169 | 23.25 |
| $1/16$ | 6953 | 819 | 6961 | 49.47 |

Using $\binom n{k+1}\ge\binom n{256}\ge2^{256}$, the resulting
unrounded list bounds all exceed $2^{128}$, covering the singleton
but exceeding every sponsor budget with $p<2^{256}$.

## A determinant that fails to lift

Fix $2^{254}\le p<2^{256}$ prime with $n\mid p-1$. Choose a subgroup
of size $M$ and one of the following pairs. We will realize $s+1$
retained tuples in one column with a vanishing determinant over the
prime field and a nonvanishing determinant on lifting the exponents.

| $s$ | $M$ | Block length | Upper bound on failure probability |
|---:|---:|---:|---:|
| 11 | $2^{30}$ | 89478485 | 0.075366 |
| 12 | $2^{28}$ | 20648881 | 0.481 |
| 13 | $2^{27}$ | 9586980 | 0.268 |

Take $s+1$ consecutive disjoint blocks of $m=\lfloor M/(s+1)\rfloor$
exponents in generator order. In each block consider the
$N_0=\binom ms$ monic locators of distinct $s$-sets, ordered by
exponent within each tuple. Pick a uniformly random linear
functional $\Phi$ on polynomials of degree at most $s$. The killed
count per block has mean $\mu=N_0/p$ and variance at most $\mu$,
since any two distinct monic locators are linearly independent.

For a fixed locator $L_S$ the coordinate derivatives
$-u_i L_S/(X-u_i)$ are independent by evaluation on $S$, and
together with $L_S$ form a basis. Conditional on $\Phi(L_S)=0$
their images are independent uniform scalars. Each prescribed
motion therefore fails with probability $1/p$. Indeed a nonzero
integer cofactor survives reduction since
$(s-1)^{(s-1)/2}<p$. With $V=3^{s(s-1)}$ the expected number
killed but failing some motion is at most $\mu V/p$ per block.
Chebyshev bounds the probability of fewer than $\mu/2$ killed
by $4/\mu$. Markov bounds the probability of at least $\mu/2$
failed among the killed by $2V/p$. The table bounds
$$
 (s+1)\left(4\cdot 2^{256}/N_0+2V/2^{254}\right)
$$
for all blocks combined. Hence some functional has a retained tuple
in each block. It is nonzero since the motion tests pass, so the
$s+1$ selected locator rows have zero determinant.

Lift the generator to $\exp(2\pi i/M)$. Map the unit circle
projectively to the real line with the pole in the gap between the
last and first blocks. On homogeneous forms of degree $s$ this
induces an invertible linear change, up to a nonzero rescaling of
each monic locator. Order the resulting disjoint root intervals
from left to right. The determinant is symmetric and multiaffine
in each group of $s$ roots. Repeating $y_i$ in group $i$ gives
a nonzero constant times $\prod_{i<j}(y_j-y_i)$ by the binomial
theorem and Vandermonde. This diagonal determines the polynomial
uniquely since the elementary symmetric functions in one group
restrict to distinct powers times nonzero binomial coefficients.
Thus its value is the same constant times the average of products
of differences, assigning each group's roots bijectively to the
$s$ incident edges and averaging over all assignments. Each
difference is strictly positive in the interval order, proving
nonvanishing. Any other primitive lift is Galois conjugate.

This also obstructs the pivot argument on a full column. A basis
minor nonzero in the prime field stays nonzero on lifting, by
reduction of the cyclotomic ring. If all the corresponding larger
pivot tests lifted to zero, every lifted row would lie in the span
of at most $s$ lifted basis rows, contradicting independence above.

### Realizing a received word

Choose $U$ of size $k+s+1$ containing all selected sites. The map
$$
 y\longmapsto\Phi_U(Q)=\sum_{a\in U}y(a)Q(a)/L_U'(a)
$$
is onto by Vandermonde. Realize $\Phi$ this way. For each selected
$S$, the equation $\Phi_U(L_S)=0$ says exactly that interpolation
on $U\setminus S$ has degree below $k$, by its leading coefficient.
Each coordinate motion belongs to the tests, so every error is
genuine. Indeed applying $\Phi_U$ to $-u_iL_S/(X-u_i)$ after
subtracting that interpolant gives a nonzero scalar times its
discrepancy at $u_i$. Give each message one further hit at a
distinct site outside $U$. There is room at all four rates.

This disproves universal lifting even with motion admissibility.
The original row size condition already fails at $s=11$ because
$V>n$. The construction neither contradicts the original theorem
under its hypotheses nor settles lifting at three or four errors.

## Two smaller-characteristic checks

Take $n=2^{30}$, $k=n/2$, $s=2$, one coset and the original
constant $C=(6\cdot12^2)^2=746496$.

* At $p=270n+1>256n$, group ordered distinct nonantipodal pairs on
  any $k+3$ sites by their nonzero sum. Some sum $a$ occurs at least
  $\lceil(k+3)(k+1)/(p-1)\rceil=994206$ times. The functional
  $[X]+a[X^2]$ kills their locators, and its motion derivatives
  $-v_1u_1-v_2u_2$ are nonzero for every nonzero ternary direction.
  The preceding realization gives a genuine column exceeding $C$.
* At $p=3n+1$ a uniform received word has expected scalar list size
  at exactly $k+2$ hits equal to
  $\binom n{k+2}p^{-2}(1-1/p)^{n-k-2}$ by summing over $p^k$
  messages. Put $W=(k+2-9)(n/4)(n/4-10)$ as in
  [the dyadic bound](dyadic-punctures.md#a-finite-bound-at-every-higher-agreement-level).
  Bernoulli's inequality bounds the ratio of that expectation to
  $C\binom n{k+3}/W$ below by
  $W(p-n+k+2)(k+3)/(p^3 C(n-k-2))>4.16196$.
  The denominator of the ratio exceeds one by the binomial lower
  bound above. Some list therefore exceeds even the original
  singleton-plus-floor bound with its characteristic condition removed.

For the two integers $p$ respectively, the bases $7,5$ satisfy
$a^{(p-1)/2}=-1\pmod p$. Modulo each prime divisor the order of
$a$ therefore contains the full dyadic part of $p-1$, at least
$n>\sqrt p$. This certifies primality in each case.

Run the [exact verifier](../../../scripts/probes/fourth_order_lists/finite_field_punctures.py)
with assertions enabled. The small-field elimination and a degree-three
polarization check are independent controls on the proof calculations.

~~~sh
python3 -B scripts/probes/fourth_order_lists/finite_field_punctures.py
~~~
