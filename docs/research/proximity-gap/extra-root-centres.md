# Exact lists for rational centres with one extra root

For the four agreement counts below, the largest lists among the rational
centres defined by (1) have sizes **3, 5, 3 and 1**. The numerator has
degree one above the agreement threshold. This permits one additional
root of the residual, initially unknown and possibly different for every
message. The argument extends the
[bounded-degree centre calculation](low-degree-center-list-rigidity.md).
It gives a restriction on possible counterexamples at these error counts.
The [unrestricted list problem](grand-list-experiments.md) remains open.

## Class of centres and exact values

Write $n=2^{30}$, $q=n/8$, $G=\mu_n=\langle g\rangle$ in a finite field
of prime characteristic $p$, and let $k$ be the message dimension.
Multiplicative cosets reduce to $G$ by scaling the variable. At any positive
interleaving width over the prime field, identify each column with an
element of the corresponding extension field in one fixed basis.
Evaluation on the prime-field grid then preserves simultaneous agreements.

For $p$ at least the BLS12-381 scalar prime take $m=n/16$. At threshold
$t$, consider received words $w$ admitting a single pair $A,B$ satisfying

$$
\begin{gathered}
 A(x)=B(x)w(x)\quad(x\in G),\qquad
 \deg A=t+1,\quad A(0)\ne0,\\
 B=X^s Q,\qquad Q(0)\ne0,\qquad
 s\ge m+1,\qquad \deg B\le t+1-k-m .
\end{gathered} \tag{1}
$$

Zeros of $B$ on the grid are allowed. Count distinct polynomials of degree
below $k$ with at least $t$ agreements.

| Rate | Errors | $t$ | Exact maximum |
|---:|---:|---:|---:|
| 1/2 | 350,453,407 | 723,288,417 | 3 |
| 1/4 | 599,372,404 | 474,369,420 | 5 |
| 1/8 | 763,031,255 | 310,710,569 | 3 |
| 1/16 | 869,432,576 | 204,309,248 | 1 |

The same eighth-rate maximum holds at $t=310{,}710{,}570$ (763,031,254 errors).

For the [two named benchmark primes](full-prize-review.md) take
$m=\lfloor n/10\rfloor$ instead. Both primes exceed $2^{158}$.

| Rate | First prime $t$ | Second prime $t$ | Exact maximum on each |
|---:|---:|---:|---:|
| 1/2 | 754,368,055 | 752,693,018 | 3 |
| 1/4 | 533,554,972 | 523,986,010 | 5 |
| 1/8 | 366,414,397 | 364,535,349 | 3 |

The corresponding named sixteenth-rate thresholds do not leave room for
both coefficient intervals in (1).

## From the residual to signed powers

For each message $f_i$ choose any $t$ actual agreements $S_i$. Put
$E_i=G\setminus S_i$, and write $L_i,P_i$ for the monic vanishers of
$S_i,E_i$, respectively. Since $\deg(B f_i)\le t-m$, the leading
coefficient $a$ of $A$ is also the leading coefficient of every residual.
Divisibility by $L_i$ gives

$$
 A-B f_i=aL_i(X)(X-y_i),\qquad
 P_i(A-B f_i)=a(X^n-1)(X-y_i).
$$

In particular, $y_i\prod_{x\in S_i}x=C$ is fixed and nonzero by the
constant term. Thus **all extra roots belong to the same coset $CG$**.
This includes repeated roots when $y_i\in S_i$.

The first $m$ coefficients below the leading term and above the constant
term are independent of $i$. Newton identities on the monic residuals and
their monic reciprocals give equality of the root power sums at every
exponent $1\le |u|\le m$. Subtracting the marked parts from the full grid
gives

$$
 \sum_{x\in E_i}x^u-\sum_{x\in E_j}x^u=y_i^u-y_j^u. \tag{2}
$$

The same argument applies with $X-y_i$ replaced by a monic polynomial
$H_i$ of degree $b'=bh$ under the following conditions.

* Replace $t+1$ in both degree conditions of (1) by $t+b'$.
* For every counted message there is a marked set as above with
  $A-B f_i=aL_i H_i$. The roots of $H_i$ are a union of $b$ distinct
  full $\mu_h$-cosets, all in one $cG$ with $c\ne0$ common to the family.
* $h$ is a power of two at most $4096$. Take $1\le b\le7$ for the BLS
  range and $1\le b\le6$ for the named rows.

In (2) replace $y_i^u$ by the sum over the roots of $H_i$. The same maxima
hold for such **families**. For $b'>1$ these hypotheses need not hold for
every candidate of a given centre. The common product of all residual
roots alone does not force the common coset for several extra roots.

## A two-sided moment lemma

Identify subsets of $G$ with their exponent indicators, viewed as integer
polynomials of degree below $n$. Let $D$ be the difference of the error
indicators and $V$ the difference of the extra-root indicators after dividing
the roots by $c$. For one extra root use $c=C$. We have

$$
 D(g^u)=c^u V(g^u)\qquad (1\le |u|\le m). \tag{3}
$$

If $c\in G$, subtract the corresponding cyclic translate of $V$ from $D$.
The resulting vector has period eight. If $c\notin G$, then $V=0$ and
$D$ has period eight. We prove these assertions next.

### Norm and descent

At length $M$ write $d=M/2$ and $\zeta$ for a complex primitive $M$-th
root. The available exponent limit is $l=\lfloor M/\delta\rfloor$ with
$\delta=16$ or $10$, respectively. Retain the letters $g,c$ for the current
values after any descents. There are $z=2\lceil l/2\rceil$ signed odd
exponents up to this limit, all distinct modulo $M$.

For an integer polynomial $F$, multiplication by $F$ in
$\mathbb Z[Z]/(Z^d+1)$ has determinant $\operatorname{Nm}F(\zeta)$.
If $F$ vanishes at $z_0$ distinct primitive $M$-th roots in characteristic
$p$, its norm is divisible by $p^{z_0}$. Indeed the multiplication matrix
diagonalizes after extending the residue field to split $Z^d+1$. Its
rank drops by at least $z_0$, and Smith normal form gives the divisibility.
This works even if the primitive roots require an extension.

Over the complex numbers the mean of $|F(\zeta^u)|^2$ over the odd
residues equals the squared Euclidean length of the coefficients folded
modulo $Z^d+1$, by orthogonality. Thus a vector with entries of absolute
value at most two has root mean square at most $\sqrt{8M}$. If its signed
tests vanish, its norm is zero since $z/d\ge1/8$ and $p>(8n)^4$.
Irreducibility of $Z^d+1$ makes the folded vector zero, so the two
halves coincide over the integers.

Retain the first half and square $g$. Each even test at $2u$ was twice
the new test at $u$. This gives the next limit $\lfloor l/2\rfloor$.
Descent through $M=16$ gives period eight. This proves the on-grid
claim directly for the difference with the translated vector.

Off the grid, descend both vectors whenever both halves match, squaring
$c$ as well. The condition $c^M\ne1$ persists. For the first $\log_2 h$
steps the halves of $V$ automatically match by the fibre hypothesis, so
(3) and the preceding norm bound suffice for $D$. Afterwards the positive
and negative masses of $V$ are each at most $b$. Every further descent
halves each mass. Therefore a nonzero $V$ only needs to be handled at
$M\ge n/(4096\cdot4)=2^{16}$. Once $V$ is zero use the ordinary norm
bound for $D$ through the remaining levels.

### Eliminating the unknown coset

At such a large level put $U=D(\zeta)$ and $W=V(\zeta)$. Their mean
squares are at most $2M$ and $4b$, respectively. The first bound uses
entries of absolute value at most one. The second uses at most $2b$
nonzero entries and $(x-y)^2\le2(x^2+y^2)$ in each fold.
Multiplying the tests at $u$ and $-u$ eliminates $c$, so
$U\overline U-W\overline W$ vanishes at all $z$ tested primitive roots
after reduction. Conjugation here means substituting $Z^{-1}$ in the
integer quotient ring. By the arithmetic-geometric mean inequality its
absolute norm is at most $(2M+4b)^d$. The checks below give
$p^z>(2M+4b)^d$. Hence $|U|=|W|$ at every complex embedding.

If $W=0$ we can now descend. Otherwise use the automorphism
$\sigma(\zeta)=\zeta^3$ and the algebraic integer

$$
 J=\sigma(U)W^3-U^3\sigma(W).
$$

Equation (3) kills $J$ at the $z_3=2\lceil\lfloor l/3\rfloor/2\rceil$
signed odd tests with $3|u|\le l$. At each embedding,
$|J|\le2|W|^3|\sigma(W)|$. Since $\sigma$ permutes the embeddings,

$$
 |\operatorname{Nm}J|^{1/d}
 \le 2|\operatorname{Nm}W|^{4/d}
 \le 2(4b)^2=32b^2.
$$

The following rational lower bounds on the test fractions hold at
every dyadic level $2^{16}\le M\le n$.

| Range | Lower bound on $p$ | Maximum $b$ | $z/d$ at least | $z_3/d$ at least |
|---|---:|---:|---:|---:|
| BLS and larger | $P_{\rm BLS}$ | 7 | $1/8$ | $1000/24008$ |
| Named primes | $2^{158}$ | 6 | $1999/10000$ | $333/5000$ |

For each row the lower bound on $p$ raised to the two listed fractions
exceeds $2n+4b$ and $32b^2$, respectively. Thus $J=0$. For $\alpha=U/W$,
$\sigma(\alpha)=\alpha^3$. Iteration through the finite order of $\sigma$
shows that $\alpha$ is a root of unity. Its order divides $M$, since
otherwise adjoining it to $\mu_M$ would give roots of order
$N'=\operatorname{lcm}(M,\operatorname{ord}\alpha)>M$ inside
$\mathbb Q(\zeta)$, whereas $\varphi(N')>\varphi(M)$ for a proper
multiple of this even $M$. Consequently $U=\zeta^a W$ for some $a$.

Reducing this identity gives
$((c/g^a)^u-1)V(g^u)=0$ on the tested odd exponents.
An even order of $c/g^a$ kills no odd exponent. An odd order must be at
least three, and at most one of any three consecutive positive odd tests
is a multiple of that order. The same holds for the negative tests.
Thus $V$ vanishes at at least
$2(\lceil l/2\rceil-\lceil\lceil l/2\rceil/3\rceil)\ge d/16$ primitive
roots. But $p>(4b)^8$ and $|\operatorname{Nm}W|^{1/d}\le2\sqrt b$.
This contradicts $W\ne0$ and finishes the descent.

## Counting completed root multisets

If $c$ is off the grid then $H_i$ is fixed, and we count the marked
roots alone. Otherwise count the completed root multiset of $L_i H_i$,
with multiplicities. In both cases each counted multiset determines at
most one message because $B\ne0$ and the residual has fixed leading
coefficient. Counting possible marked sets separately in the on-grid
case could count the same message more than once.

The total mass is $t+e$ with $e=0$ or $b'$ according to the two cases.
The root product is fixed. Pairwise differences of multiplicities are
constant within each of the eight blocks $g^i\mu_q$ by the moment lemma.
Subtract the coordinatewise minimum over the family. Within each block
the result is constant for each member, and that constant is zero for
at least one member. It is at most one, since a block of multiplicity
two would require at least $q>b'$ roots beyond the marked set.

Suppose $d$ blocks vary and each member now takes $j'$ whole blocks.
Their label sum is fixed modulo eight, since the block vanishers are
$X^q-g^{iq}$ and $g^q$ has order eight. Write $t=jq+w_0$ with
$0\le w_0<q$. Every row has $\min(w_0,q-w_0)>8b'$.
In particular $j'\le j$. Each varying block has common minimum mass
at most $b'$, because some member takes a full block above this minimum
and has at most $b'$ duplicate roots. Across all fixed blocks the total
mass is at most $(8-d)q+b'$. If $d=8$, the common minimum is at most
$8b'$, contradicting $t+e-j'q\ge w_0$. Otherwise

$$
 (j-j')q+w_0+e\le(8-d)q+(d+1)b'<(8-d)q+w_0.
$$

Thus $0\le j-j'<8-d$. Pad all choices by the same $j-j'$ fixed labels
and omit one unused fixed label. This embeds the family in a fixed-sum
class of $j$-subsets of seven labels. Translating the omitted label to
zero preserves equality of the sums. The maximum class sizes for
$j=0,\ldots,7$ are $(1,1,3,5,5,3,1,1)$ by enumeration. The four sponsor
values of $j$ are $5,3,2,1$, and the named rows have $5,3,2$.

## Attainment

Use $w_0$ fixed points of the omitted block, with monic vanisher $R$.
Take a largest fixed-sum family of $j$-subsets $I$ of the other seven
labels and put $L_I=R\prod_{i\in I}(X^q-g^{iq})$.
Take $H=X-c$ with $c\ne0$ off the grid. For the structured version use
instead the vanisher of any $b$ full $\mu_h$-cosets in $cG$. Choose
one family member $I_0$ and set

$$
 s=\max(m+1,t+b'-k-q+1),\quad
 A=H L_{I_0},\quad B=X^s,\quad
 f_I=H(L_{I_0}-L_I)/X^s.
$$

The common label sum fixes the constant coefficient of the block product,
so $X^q\mid L_{I_0}-L_I$. Its degree is at most $t-q$ by cancellation of
the top power of $X^q$. In every row and for every allowed $b,h$,
$s\le q$ and $s\le t+b'-k-m$. Thus the $f_I$ are distinct polynomials
of degree at most $t+b'-q-s<k$. Their residuals $HL_I$ give exactly
$t$ agreements and meet all asserted cofactor conditions.

Even for $b'=1$ these examples extend the previous rational class.
A second representation with numerator degree at most $t$ and nonzero
denominator of degree at most $t-k+1$ would give equal cross-products
on the grid. Their degrees are at most $2t-k+2<n$, so equality holds
as polynomials. Since $A(0)\ne0$ and $B=X^s$, coprimality forces the
second numerator to have degree at least $t+1$.

## Reproduction and scope

Run the [integer verifier](../../../scripts/probes/fourth_order_lists/extra_root_centres.py)
from the repository root.

```sh
python3 -B scripts/probes/fourth_order_lists/extra_root_centres.py
```

It checks the dyadic exponent counts, norm inequalities, label populations,
degree bounds, and block remainders. It also tests both coset cases on all
$\binom{16}{6}$ marked sets at length 16 over each benchmark prime and the
BLS scalar prime. Small characteristic can break the off-grid conclusion.
Over $\mathbb F_{97}$ with $g=8$ of order 16, take exponent sets
$\{0,1,2,3,4,8\}$ and $\{2,8,10,11,12,14\}$ with extra roots $94$ and
$24$, respectively. Both completed products are 2 and the signed first
moments agree, but the extra roots differ off the grid.

This is a written proof with arithmetic checks. The verifier does not
formalize the norm argument in Lean or establish a representation of
arbitrary centres by (1).
