# Simultaneous failure of coefficient lifting at the quarter-rate degree

## Result and scope

Put $n=2^{30}$, $d=n/4-2=268435454$, $r=95$. Use the two designated primes

$$
p_1=365375409332725729550921208179070755120141565953,\qquad
p_2=730750818665451459101842416358141509841924915201.
$$

**Written theorem.** Fix any primitive $n$th root in each named field. There exist
the **same three disjoint exponent sets** $A,B,C$ of size $d$ in both fields
with the following properties. Write $e_i(S)$ for the elementary symmetric
function of the corresponding roots, so the monic locator has coefficient
$(-1)^i e_i(S)$ at degree $d-i$. Put $v_i=(e_i(A),e_i(B),e_i(C))$.

* The rows $v_0,\ldots,v_r,v_{d-r},\ldots,v_d$ have rank two in both
  fields. All $\binom{192}{3}=1161280$ maximal minors of this restriction
  vanish. The three products are pairwise distinct, and the single
  dependence of the columns has all three coefficients nonzero. The sums of
  roots are pairwise distinct, as are the sums of reciprocal roots.
* **Every one** of the 190 determinants $\det(v_0,v_d,v_i)$ with
  $1\le i\le r$ or $1\le d-i\le r$ is nonzero at a complex primitive
  root. Thus each of these particular simultaneous congruences fails to lift.
* The full coefficient matrix has rank **three** even in each named field.

This is an existence proof with exact integer checks. It gives no explicit
production supports. It rules out inferring a lift from these end rows alone,
even with the same supports at two primes and simple behavior at zero and
infinity. It leaves the [447,392,428-error question](quarter-successor-split-pencil.md)
at $p_1$ open. The second prime is an additional simultaneous test.

The [norm survey, Proposition 2](surveys/2026-11-28-transfer-norms.md) gives
the determinant test. Its entries are cyclotomic integers. Vanishing at
$(p,\zeta-g)$ does not imply divisibility by the rational integer $p$.
Even for rational integers the inequality $6\binom di<p$ stops at $i=5$
at either prime separately and at $i=12$ for their product on the lower
half. Neither calculation justifies transferring a single end level here.
The [referee report](surveys/2026-11-28-transfer-wall-verdict.md) gives a
single-element obstruction. [Production ratio lifting](production-ratio-lifting.md)
and [five dyadic centres](five-dyadic-centres.md) treat two locators on
prescribed evaluation sites. Here we force three disjoint locators of the
specified degree with one common relation through both coefficient ranges.

## A ternary collision with controlled size

Take $q$ a power of three, $m=8q-1$. Color the words in $\mathbb F_3^m$
with $K$ colors. If $3K<2^{68m/1000}$, there is a monochromatic affine
line differing in exactly $kq$ coordinates for some $1\le k\le7$.

Here is the polynomial argument. On triples $x,y,z$ use the tensor
$$
\prod_{a=1}^m (1-(x_a+y_a+z_a)^2)
\sum_{i=0}^{q-1}(-1)^i e_i\big(((x_a-y_a)^2)_{a=1}^m\big).
$$
The first factor selects lines and diagonal triples. At distance $t>0$
the second equals $\binom{t-1}{q-1}$ modulo three by the alternating sum,
since $q$ is odd. This is one exactly when $q\mid t$ and zero otherwise,
by taking degree $q-1$ in $(1+X)^{t-1}$ using $(1+X)^q=1+X^q$.
At distance zero it is one.

If a color contains no desired line the tensor restricted to it is diagonal
with ones. After reducing individual exponents by $X^3=X$, total degree
is at most $2m+2(q-1)<9m/4$. Each monomial has degree at most $3m/4$
in one of the three word variables. Group by that variable and its monomial
to obtain at most $3B$ slices, where
$B\le(1+u+u^2)^m u^{-3m/4}$ counts such monomials for $u=2/3$.
A diagonal tensor on $b$ points needs at least $b$ slices. Indeed, if
$a$ slices separate the first variable, contract against a vector killing
their first factors and supported on at least $b-a$ coordinates (assign
ones in free coordinates). The diagonal matrix left has rank at least
$b-a$ and every remaining slice contributes rank at most one.
Thus $3^m\le3KB$, impossible since
$[3u^{3/4}/(1+u+u^2)]^{1000}>2^{68}$.

## Blocks matching both ends in both fields

Set $L=128$, $M=n/L$. At scale $s=2^j$ choose $3m$ distinct indices
$b$ modulo $n/s$, grouped into $m$ triples. Index $b$ represents the
$s$ roots with exponents $b+\ell n/s$, $0\le\ell<s$. A word picks
one index per triple. Color by the sum of selected indices modulo $n/s$
and, at both primes with chosen roots $g$, by
$$
\sum_{b\text{ selected}}g^{s b a},\qquad
1\le |a|\le \lfloor r/s\rfloor .
$$
Since $(p_1p_2)^2<2^{635}$, $3K<2^{32+635\lfloor r/s\rfloor}$.
The following choices satisfy $68m>1000(32+635\lfloor r/s\rfloor)$.

| $s$ | $q$ | rectangle height $h$ | width $w=\lceil3m/h\rceil$ |
|---:|---:|---:|---:|
| 1 | 177147 | 8 | 531441 |
| 2 | 59049 | 4 | 354294 |
| 4 | 59049 | 2 | 708587 |
| 8 | 19683 | 1 | 472389 |
| 16 | 6561 | 1 | 157461 |
| 32 | 6561 | 1 | 157461 |
| 64 | 2187 | 1 | 52485 |

Delete the coordinates common to a monochromatic line. The three choices
at every remaining coordinate are all different. Expanding the selected
indices gives disjoint sets of size $s k q$ each. Their products agree
even in characteristic zero since each block has product
$(-1)^{s-1}\zeta^{s b}$. Their sums of powers of orders $\pm1,\ldots,\pm r$
agree in both fields by summing over the $s$ roots first. Common translations
of the three sets preserve these properties. We call such a triple a copy.

## Exact sizes and placement

Start with the [order-eight quadratic example](surveys/2026-11-28-transfer-point-counting.md)
with $z=\zeta^{n/8}$ and pairs
$(1,z),(z^2,z^6),(z^3,z^4)$. Their products are $z,1,z^{-1}$.
The vector $W=(z-1,1-z^2,z^2-z)$ annihilates the three rows by $z^4=-1$.
The sums are $1+z,0,z^3-1$, pairwise distinct, and likewise after inversion.

Process scales in increasing order. If $U$ is the size so far in each
column, initially 2, then $4s\mid d-U$. Take the least $c\in[1,8]$
with $8s\mid d-U-cskq$. This exists because $\gcd(kq,8)\mid4$.
Thus every scale occurs at least once. After the last scale $2L\mid d-U$.
Exhausting the $7^7$ patterns gives $U\le52321790$.

Write exponents as row times $M$ plus column, using rows $0,\ldots,127$.
Keep column zero for the seed. Use nine consecutive disjoint column
intervals starting at column one. For each copy take the same $3m$
positions in an $h$ by $w$ rectangle at its scale, translated to the
assigned slot. Repeat rows with period $128/s$. Allow each rectangle an
independent additional column shift from 0 through 4560, reserving this
much extra width in each interval. Use these slots for up to eight copies
per scale, stacking rectangles consecutively in the listed rows.

| Interval | Scale and rows before periodic repetition |
|---|---|
| 0 | $s=1$ in 32–63 and 96–127, $s=2$ in 0–31 |
| 1 | $s=4$ in 8–15 and 24–31, $s=8$ in 0–7 |
| 2 | $s=16$ in 0–7 |
| 3–4 | $s=32$ in 0–3 per interval |
| 5–8 | $s=64$ in 0–1 per interval |

Total reserved width is 1963391, less than $M/4$. Pair the remaining
consecutive columns from opposite ends. Assign $(d-U)/(2L)$ pairs to
each set, using every row of each assigned column. There is room since
$M-1-1963391\ge3\lfloor d/L\rfloor$. Each pair has the same product
because column sums agree. These full $L$-cosets have zero power sums
in the required ranges over all three fields.

By Newton's identities the additions have matching elementary coefficients
through order $r$ in both fields, also for inverse roots. Their common
product gives matching bottom coefficients too. Multiplication by the
three seed locators therefore preserves the dependence $W$ on the end
rows. The distinct products and distinct sums at either end persist.

## Forcing all 190 failures of lifting

In characteristic zero the product row is a common nonzero multiple
of $(z,1,z^{-1})$, so it suffices to make $W\cdot v_i$ nonzero for
$1\le i\le95$. Give each copy its own multiplicative rotation variable
$Y$, with allowed values $1,\zeta,\ldots,\zeta^{4560}$. The expression
is a polynomial of total degree at most $i$.

Designate one copy at each scale. Label its three sets so the least
representative index in the rectangle belongs to $A$. For the binary
expansion of $i$, take the monomial with exponent $s$ on each designated
copy corresponding to a set bit and zero elsewhere. Its coefficient,
up to a common sign and monomial in $\zeta$, is
$$
(z-1)F_A+(1-z^2)F_B+(z^2-z)F_C,\qquad
F_S=\prod_{s\text{ selected}}\sum_{b\in S_s} \zeta^{s(b-b_s)} .
$$
Here $S_s$ lists the selected representatives and $b_s$ is the smallest
across the three sets at that scale. Indeed the degree-$s$ elementary
coefficient comes from one whole $s$-coset. Only $F_A$ has a constant
term. Each $F_S$ as a polynomial in $\zeta$ has degree at most
$\sum_s s((h_s-1)M+w_s-1)=161376866<n/4$.
The displayed combination has nonzero constant term and degree below
$n/2$ even after multiplication by $z^2$. It cannot vanish modulo
$X^{n/2}+1$. This proves nonvanishing as a polynomial in the rotations.

Their product over $i=1,\ldots,95$ has degree at most 4560. Interpolation
on the independent 4561-point grids gives simultaneous nonvanishing.
Complex conjugation gives the other 95 since
$v_{d-i}(S)=v_d(S)\overline{v_i(S)}$ componentwise, interchanging
the two anchor rows after column scaling.

Finally the full rank claim follows by the [translation test](production-ratio-lifting.md).
A full dependence would make $R=Z_A/Z_B$ constant and nonzero on $C$.
Writing $R$ as padding ratio times unpadded ratio $T$, we get
$T(-X)=T(X)$ on all $d-U>2U$ padding sites of $C$, since padding is
antipodal. Cross multiplication makes this an identity. Then $R$ is even,
contradicting the distinct root sums of $A,B$ at infinity. Thus these
examples also exhibit why a proof using further shift constraints might
escape the obstruction.

## An independent precision variant

With **different supports** one can instead demand $r=1$ and vanishing
modulo the **1365th powers** of both specified prime ideals. Both anchor
minors at levels $1,d-1$ are still nonzero over the complex numbers.
This tests whether substantially more precision at the same places would
suffice for the first coefficient.

Indeed, lift each chosen root to $\mathbb Z/p^{1365}$ one digit at a
time. The derivative of $X^n-1$ is a unit there at the root, so each
successive digit exists uniquely by the linear Taylor equation. This
substitution has kernel $\mathfrak p_g^{1365}$ on $\mathbb Z[\zeta]$
for $\mathfrak p_g=(p,\zeta-g)$, since it kills that ideal power and is
surjective, and the index of the ideal power is $p^{1365}$ by norm
multiplicativity. Inversion also gives the congruences at the reflected
places by reversing the locator rows and scaling the columns by units.

Use $L=2$, just $s=1$, $q=3^{13}$, $m=12754583$. Color by index sum
modulo $n$ and the two signed first moments in each lifted ring.
Now $3K<2^{32+635\cdot1365}<2^{68m/1000}$. Choose the least
$c\in[1,4]$ making $4\mid d-2-ckq$. Use two consecutive column intervals
of width $3m+1$ starting at column one. Each has one slot in each
of the two rows. Their total width is 76527500, leaving enough
column pairs for padding as before. The order-two cosets have zero
first moments in these rings. The same coefficient argument uses the
one designated copy, span $3m-1<n/4$ and shifts 0 or 1. The distinct
seed products remain distinct modulo each prime, so the two anchor
rows still have a unit minor. Full dependence fails already after
reduction modulo each prime by the same translation argument.

## Reproduction

Run `python3 scripts/probes/probe_arithmetic_pencils_transfer.py`.
The script uses the repository's named primes as given, checks the seed,
the integer inequalities, slot disjointness, all size patterns and small
filter identities. The counting and interpolation proofs are on paper.
No admitted number-field conjecture is used.
