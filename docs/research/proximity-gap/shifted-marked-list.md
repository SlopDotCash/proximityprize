# At most seven nearby private classes across all markings

At the first named prime let $n=4h=2^{30}$ and suppose the
[punctured four-list criterion](first-prime-punctured-four-list.md)
for a half-rate successor failure can be met. An error set is the
set of $h+1$ sites missed by any one of the four scalar polynomials.
Its private set consists of its errors shared with no other head.

**Choose any $h+1$ sites in $\mu_n$. Among all realizable error
sets differing from that choice by at most 26,000 deletions and
26,000 insertions, at most seven distinct private sets occur.**
This includes all choices of head, puncture and overlap marking.
Under a fixed marking and the index convention of the
[single-class reconstruction](half-quartet-exceptional-ratios.md),
it bounds the number of labeled private partitions by seven.

The following consequences concern the production subgroup itself.

* For any union of full $d$-site cosets of size $h$ in total,
  with $d\mid h,\ d\ge8$, **at least 26,001** sites in the union
  must be absent from each error set. For $d=4$ the analogous
  lower bound is **65**.
* Every rotation of order at least eight changes each private set
  by at least **6,500 deletions and 6,500 insertions**.
  For order four both lower bounds are **64**.

The first assertion uses the same seven-set bound for a reference
set of size $h$, comparing only deletions from the reference set.
We include both sizes in the proof. For an $h$-site union, rotate
the witness by its subgroup of size $d$. All rotated error sets
are still candidates in that same neighborhood. The private set
has size $h-2$ or $h-1$ by the three profiles. Its rotation stabilizer
acts freely and has 2-power order, hence size at most two. There
would be at least eight distinct private sets when $d\ge16$.
For $d=8$ we also distinguish the two rotated charts even
when their private sets agree, by section 6. The four-site case uses a separate argument in
section 7. This restriction
complements the [larger-coset estimates](shifted-coset-cubic.md)
and improves the lower bounds there when $8\le d\le2^{20}$.

For the second assertion let $g$ be the rotation. If at most 6,499
sites leave the private set, each of $g^j$ for $-3\le j\le4$ removes
at most $4\cdot6499+3$ sites of the full error set, allowing all
nonprivate sites. Two of those eight private sets can
coincide only by a half-turn, treated again in section 6.

This is a written list bound [P]. It applies to dispersed sets. It
does not decide existence of a quartet, and the global search is
still exponential. The
[arithmetic probe](../../../scripts/probes/shifted-marked-list.py)
checks the integer inequalities and a small control [C].

## 1. One rational function for the whole neighborhood

Let $k$ be the algebraic closure of the first prime field,
$K=k(X)$ and $\theta=X\,d/dX$. Fix a reference set of size $h+1$
or $h$ with monic locator $A$. Put $r=26000$. The candidate
condition is at most $r$ reference sites absent from the error set.
Form the common functions
$$
    t=\frac{X^n-1}{A^4},\qquad v=\theta t .
$$
When the size is $h+1$, $t$ has poles of order three at those sites
and a zero at infinity. When the size is $h$ it is regular and
nonzero at infinity. At each pole $v$ gains one pole order and
has no further poles. Hence $3h\le\deg t\le3h+3$ and
$4h\le\deg v\le4h+4$.

Use the [affine locator criterion](first-prime-punctured-four-list.md#an-equivalent-test-with-four-affine-functions)
for each candidate $i$, with the chosen head indexed by zero. In
this chart its locator $A_i$ is monic. The four locators are
$$
                  A_i,\quad A_i+\ell_j B_i\quad(1\le j\le3),
$$
with $\deg A_i=h+1,\ \deg B_i\le h$ and $A_i,B_i$ coprime.
The three affine functions $\ell_j$ are distinct and nonzero.
They may vary between charts. Use the binary cubic
$$
    F(U,V)=\prod_j(U+\ell_j V),\qquad
    \phi(Y)=F(1,Y)=1+\Sigma Y+\Omega Y^2+\Lambda Y^3 .
$$
The four projective targets have nonconstant cross ratio of degree
at most two by [the double-site argument](shifted-coset-cubic.md#1-a-cubic-with-two-independent-coordinates).
Consequently $\phi'$ has two distinct roots in an extension of $K$
of degree at most two. Primes on $\phi$ denote differentiation in
$Y$. Their critical values are distinct and nonzero.

Write $J_i$ for the vanisher of the hole and possible all-correct
site, and $V_i$ for the product of excess overlap factors with
the scalar chosen so $J_i A_i F(A_i,B_i)=(X^n-1)V_i$.
Then
$$
     t=\lambda_i\phi(Y_i),\qquad Y_i=B_i/A_i,\qquad
     \lambda_i=\frac{L_i}{R_i}=\frac{J_i A_i^4}{V_i A^4}.
$$
After cancellation $\deg L_i,\deg R_i\le q_*=4r+6$. Indeed the
locator ratio has at most $r+1$ unmatched numerator and $r$
unmatched denominator factors, and $\deg J_i\le2,\ \deg V_i\le6$.

### Either critical value determines the private set

For each root $\alpha$ of $\phi'$ put $\beta=\lambda_i\phi(\alpha)$.
At each grid site take a valuation extended to the field of this
root, normalized to give the original parameter order one. Then
$$
    x\text{ is private to head 0}\quad\Longleftrightarrow\quad
               \operatorname{ord}_x(A^4\beta)\in\{4,6\}.
$$
Here is a local check of both directions. At any site with all
three $\ell_j$ units, the two critical values of $\phi$ are units
unless two targets coalesce. Two coinciding targets give orders
zero and two. Indeed their difference has simple order, and at
a double root one derivative root specializes there while the other
has nonzero critical value. The product has order two by the cubic
discriminant. Three coinciding targets give order three for each
critical value. Translate to one root and scale by the local
parameter. After division by its cube one gets a cubic with three
distinct residue roots, so both critical values are units in
that chart. A triple coincidence can occur only at a triple error
of the other three heads. At least two of their edges are actual
overlaps and the equalities of the corresponding lines occur only
at those marks.

If just one $\ell_j$ vanishes, the reduced cubic is quadratic.
One derivative root remains finite and gives order zero or two
according as the two remaining targets differ or coincide. The
other critical value has order $-2$. Indeed with parameter $u$
put $Y=y/u$ and multiply by $u^2$. The reduced cubic is a nonzero
multiple of $y^2(1+cy)$ for some $c\ne0$. Its nonzero derivative
root gives the asserted pole. If two lines vanish, the same
substitution after multiplying by $u$ gives a nonzero multiple
of $y(1+cy)(1+c'y)$ with distinct nonzero $c,c'$. Both critical
values have order $-1$. All three lines cannot vanish together
since at least two 0$j$ overlaps would then force a fourfold error.

At a private site of 0 every line is a unit and the prefactor
$J_i A_i^4/V_i$ has order four. At a double involving 0 it has
order three and one line vanishes, so the total is odd. At a
triple involving 0 it has order two and two lines vanish, giving
total one. Outside $A_i=0$ the prefactor has order at most one.
A triple target coincidence there carries a factor of order two
in $V_i$ and hence gives total one. All remaining totals outside
$A_i=0$ are at most three. This proves the equivalence even at
a possible unused affine intersection from a missing edge.

In particular charts giving **different private sets** have
disjoint pairs of critical values in the algebraic closure of $K$.
It suffices to rule out eight charts with pairwise disjoint
critical-value pairs. Section 6 proves that even two rotations
differing by a half-turn have disjoint pairs.

## 2. Critical divisors and their intersections

Put $C=F_V$, the partial derivative in the second variable,
and $C_i=C(A_i,B_i)$. Regard it as a section of degree $2h+3$
on the projective line, counting any shortfall at infinity.
For this convention use the local inputs
$X^{-h-1}A_i,X^{-h}B_i,X^{-1}\ell_j$ there. The coefficients
of $C$ have no common zero, since simultaneous vanishing of
$\Sigma,\Omega,\Lambda$ means all three lines vanish and there
is no fourfold error. The same holds at infinity since at least two
slopes are nonzero. No $C_i$ is identically zero. Otherwise $Y_i$ would be a
rational root of $\phi'$ and clearing its reduced denominator in
that quadratic forces $A_i\mid 3\Lambda$, impossible.

We will use two estimates. First, the degree of the common zero
divisor of $C_i,C_j$ for different candidates is at most $8q_*+36$.
Take the binary resultant in $(U,V)$
$$
  \Delta_i(T_0,T_1)
    =\operatorname{Res}\bigl(C,\ R_i T_0 U^3-L_i T_1 F\bigr).
$$
It is quadratic in $(T_0,T_1)$ with roots the two critical values.
The coefficients have degree at most $2q_*+9$ in $X$. In fact
each term has two factors from $L_i,R_i$ and total degree nine
in the $\ell_j$. Under $\ell_j\mapsto c\ell_j$ the cubic undergoes
$V\mapsto cV$ and the derivative $C$ undergoes the same substitution
and gains a factor $c$. The variable substitution contributes six by
the Sylvester index sum, and the three derivative rows add three.

For a local unit pair $(T_0,T_1)$ representing $t$, the second
form vanishes at $(A_i,B_i)$. The raw resultant is divisible
locally by $C_i$ by the Sylvester adjugate, using the unit entry
of that pair of locators. This remains true at infinity with
the local inputs above, taking $L_i,R_i$ of common section
degree $q_*$. The resultant in $(T_0,T_1)$ of the two raw
quadratics is nonzero by disjointness of their root sets, and bounds
the common orders by the same unit-coordinate argument. Its
degree is at most $4(2q_*+9)$.

Second, each $C_i$ has at least 134,217,699 distinct projective
zeros. Here is a derivation using the
[moving quartic velocity bound](half-quartet-velocities.md#a-general-moving-quartic).
Suppress the index $i$ and put
$$
  q=3\Lambda Y_i+\Omega,\qquad D=\Omega^2-3\Lambda\Sigma,\qquad
  I=\frac{\theta q-q\,\theta D/(2D)}{q^2-D}.
$$
Then $D\ne0$ and $q^2-D=3\Lambda C_i/A_i^2$. If $s$ is the
number of distinct zeros of $C_i$, the rational function $I$ has
height at most $s+11$. Outside zeros and poles of $D$, a pole of
$q$ gives no pole of $I$. Otherwise the only possible poles are
simple ones at the zeros of $q^2-D$, by
$2qI=\theta\log((q^2-D)/D)$, where $\theta\log f$ means
$\theta f/f$. At zeros of $D$ the pole order is at most the order
of $D$ plus one, using the original expression when $2\operatorname{ord}q$
differs from $\operatorname{ord}D$ and the log expression otherwise.
At a pole of $D$ there is no added pole by the same comparison.
This costs at most three sites from $\Lambda$ and eight from $D$.

Solving for $\theta Y_i$ now gives a Riccati equation with a
common denominator and coefficient degrees at most $s+21$.
Clear $\Lambda$, $D$ and the denominator of $I$, using
$\deg D\le4,\deg\Lambda\le3,\deg\Omega\le2$. This gives
$$
 S(A_i\theta B_i-B_i\theta A_i)
    =b_0 A_i^2+b_1 A_i B_i+b_2 B_i^2.
$$
Coprimality implies $A_i\mid S\theta A_i+b_2 B_i$.
The quotient has degree at most $s+21$ since $\deg B_i<\deg A_i$.
Substitution gives a linear system for $S\theta(A_i,B_i)$ with
the same degree ceiling. Change $B_i$ to $A_i+B_i$ to get equal
degrees. The binary quartic $JU F(U,V)$ has coefficient degree
at most five, nonconstant cross ratio of degree at most two and
right-hand side a scalar times $V_0(X^n-1)$ of excess degree at
most six. The velocity bound gives
$h+1\le5+12+2(s+21)$, as required.

## 3. Too many candidates give a small equation

Assume $s=8$ charts with disjoint pairs survive. Seek a nonzero polynomial $Q(X,T,Z)$ with
$X$-degree at most $A_*=10000000$. Use the monomials $T^a Z^b$
with $b\le3$, $3a+4b\le w=4s-1$. The pole height of $Q(X,t,v)$
is at most $A_*+w(h+1)$. Indeed each of the at most $h+1$ poles of $t$
has order at most three, and the order of $v$ there is at most
four. Let $l=\max(a+2b)$ and $j=\max(a+b)$ among these monomials.

| $s$ | Monomials | $l$ | $j$ |
|---:|---:|---:|---:|
| 8 | 36 | 12 | 10 |

Require $Q=Q_Z=0$ at every pair $(\beta,\theta\beta)$ from the
two critical values of each candidate. Work over $K$ by substituting
$$
 T=\lambda_i\phi(Y),\qquad
 Z=\gamma_i(Y)=\theta_0(\lambda_i\phi(Y)),
$$
where $\theta_0$ keeps $Y$ fixed, and reducing modulo $\phi'(Y)$.
Clear by $R_i^l$. Before reduction the $Y$-degree is at most $3j$
and the $X$-degree is at most $A_*+q_*l+3j$. Clearing the leading
coefficient of $\phi'$ once per division step adds at most $9j$.
Thus with $\Delta=q_*l+12j$, there are at most
$4s(A_*+\Delta+1)$ scalar conditions. The surplus of coefficients
is 57,860.

In fact each candidate contributes the doubled divisor $C_i^2$ up
to controlled losses. At a simple root of $\phi'$ the substituted
$Q$ vanishes to order at least two in $Y$, since its derivative
uses $T_Y=0$ and $Q_Z=0$. This still holds on adding
$\lambda_i\phi'(Y)W$ to $Z$ with $W$ arbitrary.
Put $W=\theta Y_i$. In homogeneous coordinates use the independent
variable $W_0=A_i\theta B_i-B_i\theta A_i$ instead, so the
correction is $\lambda_i C_i W_0/A_i^4$. Clearing by
$R_i^l A_i^w$ gives a polynomial divisible by $C_i^2$.
Indeed the divisibility before substituting $(A_i,B_i,W_0)$
holds over $K$ by the double zeros and then over each local ring
by primitivity of $C$ and Gauss's lemma. At infinity the coordinate
change $Y\mapsto XY$ changes the frozen-variable derivative by
a multiple of $\lambda_i\phi'$, already allowed with arbitrary $W$.

The factor $R_i^l$ costs at most $q_*l$ orders. On $C_i=0$ there
are at most three zeros of $A_i$, all over $\Lambda=0$ and all
simple. These cost at most $3w$ more orders. Counting common orders
twice per pair by section 2, the zero count of $Q(X,t,v)$ after
homogeneous evaluation is at least
$$
 s(4h+6-q_*l-3w)-2\binom{s}{2}(8q_*+36)
       > A_*+w(h+1).
$$
The right side bounds its degree, so $Q(X,t,v)=0$ identically.

## 4. A small relation has first degree at most four

Choose an irreducible factor $P(X,T,Z)$ vanishing on $(t,v)$,
with degrees $(a',b')$ in $T,Z$ and $X$-degree at most $A_*$.
Neither degree can be zero. Otherwise the graph equation of one
of $t,v$ divides the relation and already has greater $X$-degree.

Assume $a'\ge5$. Write $u=t-t_0$ for a constant $t_0\in k$
chosen so that all zeros of $u$ are finite and simple, at least $3h$ in total. Such a choice
exists since $\deg t<p$. The function $v=\theta t$ is regular
there. Translate the first target variable of $P$ accordingly,
calling the result $P_0(X,U,W)=P(X,U+t_0,W)$.

Solve simultaneously for polynomials $B,C_*$ with
$$
                B-P_0 C_*=0\bmod U^{11}.
$$
Take $B$ of $X$-degree at most $23A_*$ on the 36 monomials
$U^iW^j$ satisfying $0\le i<5,\ 3i+4j\le32$. Use $C_*$ of
degrees at most $(22A_*,10,8-b')$ in $(X,U,W)$. There is a
nonzero solution since
$$
   36(23A_*+1)+11(9-b')(22A_*+1)>99(23A_*+1).
$$
If $B=0$, then $C_*=0$ because $P_0$ is not divisible by $U$.
Thus $B$ is nonzero.

At the chosen zeros, $B(X,u,v)$ vanishes to order at least 11.
Its pole height is at most $23A_*+32(h+1)<33h$. Hence it vanishes
identically. But $P_0,B$ are coprime by irreducibility and the
strict $U$-degree bound. Their nonzero $W$-resultant has $X$-degree
at most $77 A_*=770000000<3h$. It cannot vanish on the graph
of $u$, by Gauss's lemma. This proves $a'\le4$.

## 5. The two leading terms and the critical pairs

At each of at least $h$ reference sites the pole orders of
$t,v$ are exactly three and four. If only one monomial of $P$ has
maximal weight $3a+4b$, its coefficient must vanish at all those
sites, impossible by its $X$-degree bound. In the rectangle
$a\le4,\ b\le3$ the only tie is between $(4,0)$ and $(0,3)$.
Consequently $P$ has top terms $cZ^3+dT^4$ of weight 12 with
$c,d\ne0$ in $K$.

For each chart omit the zeros of $L_i,R_i,\Lambda,D$ and the
grid marks, and omit zero and infinity. This costs at most
$2q_*+3+4+8+2=208029$ distinct sites. Among the remaining zeros of $C_i$ one irreducible
factor of $\phi'$ over $K$ accounts for more than 67 million distinct
sites. At each such site $t,v$ specialize to the critical pair.
Indeed $A_i=0$ at a zero of $C_i$ would imply $\Lambda=0$
by coprimality. Thus $Y_i$ is regular, $\lambda_i$ is a unit,
and $\phi'$ has unit leading coefficient and unit discriminant.
Both local roots have power-series expansions with unit difference,
so $\phi''(\alpha)$ is a unit. These checks apply to each rotated
chart separately, discarding only its own exceptional sites.

Consequently $P(\beta,\theta\beta)=0$ as a function on
that branch. Indeed after the substitution of section 3, now
with $(a',b')\le(4,3)$, the cleared polynomial has $Y$-degree at
most 21 and $X$-degree at most $A_*+10q_*+21$. Its resultant with
the chosen primitive factor of $\phi'$ has degree at most
$2(A_*+10q_*+21)+63$, far less than the number of sites. The
factor therefore divides it.

If $Y_i$ meets the local branch $\alpha$ to order $j\ge1$,
$t-\beta$ has order $2j$ since $\phi''(\alpha)$ is a unit. The
difference $v-\theta\beta$ has order $2j-1$ since the site is nonzero. Here $j$ is bounded by
the degree $2h+3$ of the critical divisor, so there is no
characteristic cancellation. Taylor expansion of the two
identities for $P$ forces $P_Z$ to vanish at each such site.
The same resultant bound now gives $P_Z=0$ on the branch.

We have eight distinct pairs $(\beta,\theta\beta)$ annihilating
both $P,P_Z$. In their quotient algebra over an algebraic closure
of $K$ the eight monomials $T^a Z^b$, $a<4,\ b<2$ span.
Indeed $P_Z$ reduces $Z^2$ and $P-ZP_Z/3$ reduces $T^4$, each
to terms of strictly lower weight. Evaluation at the eight pairs
is surjective by interpolation in $T$. Hence these eight
monomials are a basis, and any polynomial vanishing at all eight
pairs has zero class.

But $H=\theta_0 P+ZP_T$, with $\theta_0$ acting on coefficients,
vanishes at all eight by differentiating $P(\beta,\theta\beta)=0$
and using $P_Z=0$. Its unique top term $4dT^3Z$ of weight 13 is
one of the basis monomials and survives every reduction. This
contradiction proves the bound.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ShiftedCriticalPairs.lean)
checks this final algebraic impossibility [L]. Given the three
leading-term reductions $P_Z,P,H$, the seven lower monomials
span a subspace stable under multiplication by $T$. The eight
Vandermonde columns must then lie in it. The construction of
the critical pairs and the derivative equations is written [P].

## 6. The two charts of a half-turn

It remains to justify the use of eight charts even when their
private sets repeat. Consider the normalized critical values
$\eta=A^4\beta=J_i A_i^4\phi(\alpha)/V_i$. Under a rotation we
can transport the locator chart, so the unordered pair of $\eta$
is pulled back in $X$. Indeed rescaling all locators together
rescales $V_i/J_i$ by the fourth power, and rescaling $B_i$ changes
only the $Y$ coordinate. Thus we need only compare a chart with
its pullback by $X\mapsto-X$.

Suppose a value is shared. Then the private set is antipodally
invariant. Its size is even, so it has size $h-2$. The chosen
head has three distinct double sites. By the local calculation
in section 1, the grid sites where either chosen $\eta$ has odd
order are **precisely all the marks**, meaning the overlaps and
the zeros of $J_i$. Indeed the three chosen doubles contribute
$1,3$ or $5$, the other doubles contribute $-1$ or $1$, a triple
of the remaining heads contributes $1$, and the $J_i$-sites
contribute $1$ or $3$. All remaining sites have even orders.
Thus the marks must be antipodally invariant. This already
excludes the triple profile, with five marks.

Write $u_j=1/\ell_j$ and
$$
   R=\frac{u_1-u_3}{u_2-u_3}
    =\frac{(\ell_3-\ell_1)\ell_2}{(\ell_3-\ell_2)\ell_1}.
$$
In the remaining profiles every overlap maps to $0,1$ or $\infty$,
with opposite edges of the four labels having the same image.
There is no common factor in numerator and denominator, since
a common root forces a triple coincidence and at least two of
those edges are actual double sites. At least five distinct
overlaps imply $\deg R=2$.

### Nonsplit derivative

If $D=\Omega^2-3\Lambda\Sigma$ is nonsquare in $K$, the two values
are conjugate and distinct. A shared value means equality of the
unordered pairs. Each of the three chosen doubles has order pair
$\{1,3\}$, except possibly $\{1,5\}$ at a coincidence of the
two other lines. The exception can occur at most once and so
cannot be invariant under the half-turn. Other doubles give
$\{-1,1\}$. At a $J_i$-site the pair is $\{1,1\}$ except that an
unused intersection of the missing edge there gives $\{1,3\}$.
Thus the three chosen doubles can be paired off only in the
missing-edge profile with that unused intersection at the hole.

There are now six distinct line intersections, grouped in
three pairs by their $R$-values. The half-turn exchanges the
two other doubles with each other. They have different $R$-values,
each shared with one chosen double.

The unordered critical pair determines
$$
                \frac{(\eta_1-\eta_2)^2}{\eta_1\eta_2}
                 =c\,\frac{(R^2-R+1)^3}{R^2(R-1)^2}
$$
with $c=-16/27$. This follows by translating
and rescaling the cubic to $Y(Y-1)(Y-R)$ and using the cubic
discriminant for the product $-R^2(R-1)^2/27$ of critical
values. Their squared difference is $16(R^2-R+1)^3/729$. The rational
expression on the right has degree six, with all six transforms
permuting $0,1,\infty$ as symmetries. Thus $R(-X)$ is one of those
six transforms of $R(X)$. The two exchanged doubles force a
transposition. Relabel so the induced action is $R\mapsto1/R$.

At $X=0$, no line vanishes and all the lines are distinct, since
all six intersections are nonzero. Thus $R(0)=-1$. The zero of
$R+1$ there is simple, since $(R+1)/(R-1)$ is odd and has degree
two. But the sum of the normalized critical values also has a
simple zero there. Indeed the sum is twice the value at the
cubic's inflection point, times the prefactor, and for the
normalized cubic the product is proportional to
$(1+R)(R-2)(1-2R)$. All rescaling factors are units there. This
contradicts the evenness of the sum under the half-turn.

### Split derivative

If $D$ is square, use
$$
     D=\ell_1^2(\ell_3-\ell_2)^2(R^2-R+1).
$$
For the primitive sixth roots $\zeta,\zeta^{-1}$ this implies
$$
       (R-\zeta)/(R-\zeta^{-1})=L^2
$$
with $L$ a Möbius map, by $\deg R=2$. Consequently all five
or six actual double sites map under $L$ into $\mu_6$. At least
two antipodal pairs of double sites occur, since at most two
marks in the complete profile and one in the missing-edge
profile are not doubles.

Here a short exact first-prime calculation suffices. Form the set
$S$ of the 15 distinct cross ratios of ordered quadruples of
distinct sixth roots. For two antipodal pairs $\pm a,\pm b$
the ratio $r=((a-b)/(a+b))^2$ belongs to $S$. Starting with
$2(1+r)/(1-r)=a/b+b/a$, iterate $t\mapsto t^2-2$ thirty
times. The result must be two, and of the 15 inputs only $r=-1$
works. Thus up to scaling the four sites are $\pm1,\pm i$ with
$i^2=-1$. For a fifth site $y$, the ratio
$r=(1-i)(1+y)/((1+i)(1-y))$ belongs to $S$. Substituting
$$
        y=\frac{(1+i)r-(1-i)}{(1+i)r+(1-i)}
$$
gives $y^n=1$ only for $y=-i$, an already used site. Both tests
are reproduced by `antipodes()` in the probe, enumerating the
sixth roots in the basis $1,\zeta$ with $\zeta^2=\zeta-1$.
This excludes a shared value in the split case too.

## 7. Unions of four-site cosets

For four rotations the dimension count in section 3 fails.
Use order four at the critical pairs instead. We will prove
that if $U$ is a union of four-site cosets of size $h$ in
total, then
$$
                       |U\setminus E|\ge65
$$
for every single error set $E$. Suppose to the contrary that
$|U\setminus E|\le64$. Use $U$ as reference in section 1 and
take all four rotations by $\mu_4$. Their critical-value pairs
are disjoint by sections 1 and 6. Both $t,v$ are invariant under
these rotations, and the eight critical pairs $(\beta,\theta\beta)$
split into two orbits of length four. Here
$q_*=4\cdot64+6=262$ and $A_*=150000$ replaces the larger
degree allowance used earlier.

### Contacts of order four

Give $T,Z$ global weights $3,4$. At a critical pair $(\beta,z)$
give $T-\beta,Z-z$ local weights $2,1$. The local order $\nu$
of a nonzero polynomial over $\overline K$ is its least local
weight, and is additive on products by taking lowest parts.

Use the 49 monomials $T^iZ^j$ with $j\le6,\ 3i+4j\le31$ to
construct $Q$ of $X$-degree at most $A_*$. Impose $\nu(Q)\ge4$
at all eight pairs. For each of the six derivatives
$\partial_T^a\partial_Z^b$ with $2a+b<4$, use the calculation
of section 3 with
$$
           l=14-a-2b,\qquad j_{\rm total}=10-a-b.
$$
After differentiation these bound the two monomial degrees
$i+2j,\ i+j$. Clearing and reducing modulo $\phi'$ as before,
the surplus of unknowns is at least
$$
   49(A_*+1)-8\bigl[6(A_*+1)+68q_*+12\cdot51\bigr]=2577.
$$
Thus such a nonzero $Q$ exists.

Here are the contact estimates used below. For any polynomial
of weight $w\le31$, $Z$-degree at most six and $X$-degree at
most $A_*$, local order at least $m\le4$ at both critical pairs
of a chart gives $m$ copies of $C_i$ in the cleared evaluation.
Indeed $T-\beta$ vanishes to second order at $Y=\alpha$
and $Z-z$ to at least first order even with the arbitrary
correction in section 3. In the split case one may count
different orders at the two roots. Each linear factor
$a(X)U+b(X)V$ of $C$ taken primitive contributes a section of
degree $h+\max(\deg a+1,\deg b)\ge h$ upon substitution.
The coefficients after scaling at infinity are again primitive
by this degree choice. Thus the same local divisibility proof
applies separately to each factor, even where two factors
specialize to the same root. Indeed divisibility by the full
product is first taken over $K$ before applying Gauss's lemma
to that primitive product. In the nonsplit case both
orders agree by conjugacy, and $C_i$ has degree $2h+3$.

A lower bound obtained by adding these contributions across
the four charts loses at most
$$
       4(14q_*+3\cdot31)+4\binom42(8q_*+36)=66212
$$
orders by clearing and overlaps, using sections 2 and 3.
Consequently a total of at least $(w+1)h$ before losses forces
identical vanishing on the graph. For $Q$ we get at least $32h$,
so $Q(X,t,v)=0$.

### A graph relation must use balanced degrees

Take an irreducible factor $P$ of $Q$ vanishing on the graph,
write $a,b$ for its positive $T,Z$ degrees and $d$ for its
global weight. Every graph relation of $X$-degree at most $A_*$
and $Z$-degree at most six is divisible by $P$. Otherwise the
nonzero resultant in $Z$ has $X$-degree at most $12 A_*<3h$ and
vanishes on the graph of $t$, impossible. In particular rotation
of $X$ by $\mu_4$ preserves $P$ up to a scalar. Thus $\nu(P)$
is constant on each of the two critical orbits.

We claim
$$
                        d=4b=3a.
$$
The inequalities $d\ge4b,3a$ are immediate. To get the reverse
inequalities first use $(x,y,m)=(4,3,b)$, then $(3,4,a)$.
In the first test $m\le6$. After that test $d=4b\le24$, so
$m\le8$ in the second test. Assume $d\ge xm+1$.

Put $W=432$ and $N(w)=\#\{(i,j)\ge0:3i+4j\le w\}$. In weight
at most $W$ retain all monomials not divisible by the leading
monomial of $P$ for a term order refining weight. The number
retained is at least
$$
       N_*=N(W)-N(W-xm-1),\qquad
       D_*=\left\lfloor W(h+1)/(N_*-1)\right\rfloor.
$$
A nonzero polynomial on this support of $X$-degree at most $D_*$
can be made to vanish on the graph. Indeed the number of
coefficients is at least $N_*(D_*+1)>W(h+1)+D_*+1$, the latter
bounding the dimension after clearing the common pole divisor.
It is coprime to $P$ by the leading monomial restriction.
Eliminate the variable of weight $x$ by a resultant. Its
$X$-degree is at most
$$
            m D_*+\lfloor W/x\rfloor A_* < y h .
$$
This last integer inequality has 14 cases, with least margin
234822, checked in the probe. It contradicts the graph height
of the remaining variable and proves the claim. Hence
$(a,b,d)$ is either $(8,6,24)$ or $(4,3,12)$.

### The two cases

Write $Q=P H$. Global weights as well as local orders add.

* If $d=24$, $H$ is independent of $Z$ and has weight at most
  seven. In particular its $T$-degree is at most two. If
  $\nu(P)<4$ anywhere in the eight pairs, this holds along an
  entire orbit. Then $H$ must vanish at four distinct $T$-values,
  impossible. Thus $\nu(P_Z)\ge3$ at all pairs. The derivative
  has weight at most 20 and receives at least $24h$ contacts.
  It vanishes on the graph, contradicting the required divisibility
  by $P$.

* Suppose $d=12$. Write $P$ as a cubic in $Z$ with coefficients
  of $T$-degrees at most $0,1,2,4$ in descending order. Its
  discriminant has $T$-degree at most eight and is nonzero by
  irreducibility and separability. If $\nu(P)\ge3$ at a pair,
  after translating that pair to $(0,0)$ the quadratic and
  linear coefficients vanish to order at least one in $T$,
  and the constant coefficient to order at least two. The cubic
  discriminant therefore vanishes to order at least three.
  The full orbit would contribute at least twelve, impossible.

  Thus $\nu(P)\le2$ everywhere among the eight pairs. If equality
  holds throughout, $P=P_Z=0$ there, contradicted by the
  eight-dimensional quotient in section 5. Otherwise $\nu(H)\ge2$
  everywhere and $\nu(H)\ge3$ along at least one orbit. Each
  chart contributes at least $5h$ contacts, since each orbit
  meets each chart once. The weight of $H$ is at most 19, so
  $H$ vanishes on the graph. Thus $P$ divides $H$ and
  $Q=P^2 H_0$, with $H_0$ independent of $Z$ and of weight at
  most seven. Where $\nu(P)\le1$, $\nu(H_0)\ge2$.
  Again a polynomial of $T$-degree at most two would have four
  distinct roots.

This proves the four-site assertion.

### Rotations of order four

Let a private set have size $h-\kappa$, $\kappa=1$ or 2. For a
rotation of order four, suppose $M$ orbits are partly occupied
and they contain $S$ private sites. There is at least one such
orbit since $4\nmid h-\kappa$. Each has at least one private
site that leaves the set under the rotation. Extend the union of the
full orbits to an $h$-site union by adding the
$(S+\kappa)/4$ most populated partial orbits. This integer is at
most $M$ since $S<4M$ and $4\mid S+\kappa$. The resulting
union misses at most
$$
     \frac{(S+\kappa)(4M-S)}{4M}
      \le M+\frac{\kappa}{2}+\frac{\kappa^2}{16M}
      < M+2
$$
of its sites from the private set, by averaging. It misses at
least 65 even from the full error set. Hence $M\ge64$,
so the rotation costs at least 64 deletions and 64 insertions.

Run `python3 -B scripts/probes/shifted-marked-list.py` for the arithmetic
checks and the two rational-function heights on the complete
sixteen-site control. The production proof uses the large
characteristic directly.
