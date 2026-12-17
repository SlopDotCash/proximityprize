# A common polynomial passing the mixed cubic tests modulo the prime

The [local interpolation example](paley-jet-area.md) prescribes a separate
polynomial for each site. The [cubic recovery](paley-distinct-tournament.md)
uses signed complete sums and incidence with the zero positions to recover
edge signs. Here is a written obstruction combining **one translation-invariant
polynomial**, local jets and exact modular completions. The low-order moment
equalities below are in the field. In particular they do not give the integer
congruences modulo eight of an actual ternary array.

## Statement

Let $p$ be an odd prime, $d=(p-1)/2$, $U\subseteq\mathbb F_p$ of size
$s\ge1$, $D=U-U$ and $1\le L$. Put
$$
 R=L s^2+2s^3,\qquad M=2R^2+RL.
$$
Suppose $d\ge2M$. For any signs $w_a$ on $D\setminus\{0\}$ with
$w_{-a}=(-1)^d w_a$ there exists a monic $F(X)=X^d+P(X)$ with
$\deg P<M$, $F(-X)=(-1)^d F(X)$ and the following properties.

* $X^L\mid F$ and $F(X)\equiv w_a a^{-d} X^d\pmod{(X-a)^L}$ at each
  nonzero $a\in D$. In particular $F(a)=w_a$.
* For **all field labels** $a,b$, the complete first and pair sums of
  $F(x-a)$ and $F(x-a)F(x-b)$ agree modulo $p$ with the true ones.
  This includes $a=b$.
* For any three (possibly repeated) $a,b,c\in U$,
  $$
  \sum_x F(x-a)F(x-b)F(x-c)=
  \sum_x (x-a)^d(x-b)^d(x-c)^d\quad\text{in }\mathbb F_p.
  $$

For $L=O(s)$ the sufficient range is $s\ll p^{1/6}$ with a small
constant. On any disjoint $A,B\subset U$ with $(A-B)\cap(B-A)$ empty
one may select all signs on $A-B$ to be positive, giving a full-bias
rectangle with second singular value zero. For $p\equiv1\pmod4$ even
the difference disjointness condition can be dropped. The same jet data
work for every restriction and every source signing on those labels.

## Cubic expansion

The complete sum of a polynomial of degree below $2(p-1)$ equals the negative
of its coefficient of degree $p-1$. This proves the first and pair statements
immediately. In a cubic difference every term with at least two corrections
has degree at most $d+2(M-1)<2d$. For a term with one correction, translating
the variable leaves
$$
 \sum_x P(x)(x-u)^d(x-v)^d
   =-\sum_{k<M} [X^k]P(X)\,[z^k]\big((1-uz)(1-vz)\big)^d .
$$
For distinct labels $u=b-a,v=c-a$ are distinct and nonzero. Require each displayed sum
to vanish separately. Include each unordered pair $\{u,v\}$ only once,
and also include its simultaneous negative, so that reflection preserves
the system. For a repeated label $b$ and singleton $a$ the one correction at $a$
gives $-P(b-a)$, because $(x-b)^{2d}$ is one off $b$ and zero there.
The two corrections at $b$ each use the one-branch test $(1-uz)^d$
with $u=a-b$. Prescribe its coefficient pairing with $P$ to be
$-P(-u)/2$, already fixed by the value jets. This makes the sum of all
three corrections zero. Three coincident labels give $-3P(0)=0$.
There are at most $2s^3$ branch tests including these one-branch tests,
by counting ordered triples and their reflections (one-branch tests
need only triples $(b,a,b)$).

The functional for the Hasse derivative of order $j$ at $a$ has generating
series $z^j/(1-az)^{j+1}$, for $a\in D$, $0\le j<L$. We will show that
all these rational functions and the polynomials
$Q_{uv}^d=((1-uz)(1-vz))^d$ are linearly independent on the coefficients
of orders $0,\ldots,M-1$. This allows any prescribed correction jets and
the requested cubic cancellations, using $v=0$ for one branch. Averaging $P(X)$ with $(-1)^dP(-X)$ then supplies
the parity without changing any condition.

## Why the functionals are independent

Work in $\mathbb F_p(z)$ with ordinary derivative. Its constant field is
$C=\mathbb F_p(z^p)$, by the basis $1,z,\ldots,z^{p-1}$. A finite family
has nonzero Wronskian exactly when it is independent over $C$. For the
nontrivial direction divide each function by the first, which divides the
Wronskian by the corresponding power of that function by triangular row
operations. Expand on the column of ones. A constant linear dependence
of the remaining derivatives integrates to a dependence including the
constant function, proving the assertion by induction.

The rational jet functions alone are independent over $C$. After clearing
the denominator $\prod_{a\in D\setminus\{0\}}(1-az)^L$ they are polynomials
of degree at most $L|D|-1<p$. Hence linear independence over the ground
field suffices. At each finite pole the different pole orders separate its
coefficients, leaving only the distinct monomials at $a=0$.

For a member $f$ of either family write $f'/f=B_f/E_f$, with $E_f$ of
degree at most two and $B_f$ of degree at most one. This follows from
the displayed factorizations, using $z(1-az)$ for a jet and $Q_{uv}$
for a cubic test. Inductively
$$
 f^{(j)}=f\,B_{f,j}/E_f^j,\qquad \deg B_{f,j}\le j.
$$
Indeed the next numerator is
$E_f B_{f,j}'+(B_f-j E_f')B_{f,j}$. Thus the Wronskian of any $r$ members
equals their product times a rational function with numerator and
denominator degrees at most $2r(r-1)$, by clearing $E_f^{r-1}$
in each column. At a finite point the deviation of its order from the
sum of their orders is at most $2r(r-1)$ when the Wronskian is nonzero.

If a minimal dependence over $C$ has $r+1$ members it includes a cubic
test. Omit that member and then, in another Wronskian, omit a different
member. Both Wronskians are nonzero, and their quotient belongs to $C$
by multilinearity. For two cubic tests pick a branch
belonging to exactly one of them. For a cubic test and a jet pick a
branch of the cubic test. The two omitted orders are then $d$ and
an integer between $-L$ and zero. In one order of division the quotient
therefore has order in $[d-4r(r-1),d+L+4r(r-1)]$, strictly between
zero and $p$ by $d\ge2M$. This contradicts divisibility by $p$ of every order in $C$.

Finally the full Wronskian of $r\le R$ members has order at zero at most
$r(L-1)+2r(r-1)$. A ground-field dependence of the first $M$ coefficients
would let us replace one column by a combination vanishing to order at
least $M$ without annihilating the determinant. That column contributes
order at least $M-r+1$ after differentiation. All other columns are
regular at zero. Since $M-r+1>r(L-1)+2r(r-1)$, this is impossible.

## Boundary of the example

The complete cubic sums specify the correct field elements, but the
synthetic polynomial does not take only ternary values on the whole field.
If $F(0)=0$ and $F(x)\in\{1,-1\}$ everywhere else, the degree bound gives
$F(X)^2=X^{p-1}$ identically by evaluation at all $p$ points. Monicity
then forces $F=X^d$. The missing constraint is genuine.

The exact [probe](../../../scripts/probes/probe_paley_modular_jets.py)
solves smaller systems directly and checks all field pair sums by translation,
every prescribed jet, and every triple including repetitions in the eight labels.
For $A=\{0,1,2,3\}$, $B=\{10,11,12,13\}$ and $L=10$, the true sums
$-4$ and $6$ at $p=2003$ and $2017$ become $16$. The respective numbers
of nonternary field values are $1980$ and $1990$. These examples are below
the sufficient asymptotic threshold and were verified separately.
