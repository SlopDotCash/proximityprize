# At most seven nearby private classes across all markings

At the first named prime let $n=4h=2^{30}$ and suppose the
[punctured four-list criterion](first-prime-punctured-four-list.md)
for a half-rate successor failure can be met. An error set is the
set of $h+1$ sites missed by any one of the four scalar polynomials.
Its private set consists of its errors shared with no other head.

**Choose any $h+1$ sites in $\mu_n$. Among all realizable error
sets differing from that choice by at most 26,000 deletions and
26,000 insertions, at most seven distinct private sets occur.**
At radius **1,200** the list has at most **three** private sets.
At radius **24** there are at most **two** possibilities even
when each private set is recorded together with its set of
unlabeled marks. These bounds include all choices of head,
puncture and overlap marking. For a fixed labeled marking and
chosen head they also bound the number of labeled private
partitions, by the uniform uniqueness proof in section 9.

The following consequences concern the production subgroup itself.

* For any union of full $d$-site cosets of size $h$ in total,
  with $d\mid h,\ d\ge8$, **at least 26,001** sites in the union
  must be absent from each error set. For $d=4$ the analogous
  lower bound is **1,201**.
* Every rotation of order at least eight changes each private set
  by at least **6,500 deletions and 6,500 insertions**.
  For order four both lower bounds are **1,200**.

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

## 7. Three nearby private sets at the smaller radius

For **any** reference as in section 1, at most three distinct
private sets occur after at most 1,200 reference deletions.
More precisely, even four charts with pairwise disjoint critical
values are impossible in this neighborhood. In particular the four
rotations by $\mu_4$ of one candidate cannot all occur, by sections
1 and 6. This gives the bound for a union of four-site cosets.

### Contacts of order four

Suppose four such charts exist. Use $q_*=4\cdot1200+6=4806$ and
$A_*=970000$ in place of the previous allowances. Give $T,Z$
weights $3,4$. At a critical pair $(\beta,z)$ with $z=\theta\beta$
give $T-\beta,Z-z$ local weights $2,1$. The local order $\nu$
of a nonzero polynomial over $\overline K$ is its least local
weight.

Use all 51 monomials $T^iZ^j$ of weight at most 31 to construct
$Q$ of $X$-degree at most $A_*$. Impose $\nu(Q)\ge4$ at all eight
pairs. For each of the six derivatives
$\partial_T^a\partial_Z^b$ with $2a+b<4$, use the calculation
of section 3 with
$$
           l=15-a-2b,\qquad j_{\rm total}=10-a-b.
$$
After differentiation these bound the two monomial degrees
$i+2j,\ i+j$. Clearing and reducing modulo $\phi'$ as before,
the surplus of unknowns is at least
$$
   51(A_*+1)-8\bigl[6(A_*+1)+74q_*+12\cdot51\bigr]=59955.
$$
Thus such a nonzero $Q$ exists.

Each chart contributes four copies of $C_i$ to the cleared
evaluation. Indeed $T-\beta$ vanishes to second order at
$Y=\alpha$ and $Z-z$ to at least first order even with the
arbitrary correction in section 3. Divisibility by $C^4$ over
$K$ transfers to the local rings by primitivity, even at a
specialization where two roots coincide. The count loses at most
$$
       4(15q_*+3\cdot31)+4\binom42(8q_*+36)=1212348
$$
orders by clearing and overlaps. Thus the initial $32h+48$
orders still exceed $31(h+1)+A_*$, giving $Q(X,t,v)=0$.

### Pulling a graph relation back to each cubic

Take an irreducible factor $P$ over $k[X,T,Z]$ vanishing on the
graph, write $b$ for its positive $Z$-degree and $d$ for its
weight. Thus $4b\le d\le31$. The leading terms must tie at the
common poles as in section 5. Two distinct pairs with equal weight
have $Z$-degrees differing by a nonzero multiple of three.
Consequently $3\le b\le7$.

Over $K(T)$ the equation $P=0$ defines an extension $L$ of degree
$b$. At least three of the four cubics
$T=\lambda_i\phi_i(Y)$ remain irreducible over $L$. Indeed each
gives a degree-three extension of $K(T)$ and the four have
pairwise disjoint finite branch loci. The finite ramification
values of a separable cubic polynomial map are precisely its
critical values. If two cubics become reducible over $L$, it
contains a root of each. The two resulting subfields cannot
coincide because their ramification loci differ. Thus the second
cubic is irreducible over the first field, since even one root
there would generate that field. This would put a degree-nine
subfield in $L$, impossible.

For each of the at least three surviving charts, suppress its
index and substitute
$$
       T=\lambda\phi(Y),\qquad
       Z=\gamma(Y)+\lambda\phi'(Y)W,\qquad
       \gamma=\theta_0(\lambda\phi).
$$
Over $K(Y)$ the substituted polynomial is irreducible in $W$.
Indeed the compositum of $L$ with $K(Y)$ has degree $3b$ over
$K(T)$ by the preceding irreducibility, hence degree $b$ over
$K(Y)$. The change from $Z$ to $W$ is invertible there.

Give $Y,W$ weights $1,2$. The substituted polynomial still has
weight $d$, since the leading monomials of $T,Z$ are nonzero
multiples of $Y^3,Y^2 W$. As a polynomial in $W$ over $K[Y]$
it has content supported only at the two roots of $\phi'$.
At any other finite $Y$ a content zero would require
$P(T,Z)$ to vanish identically in $Z$ at a particular $T$,
contradicting primitivity over $K[T]$. At $Y=\alpha$ the
content multiplicity is exactly the local order of $P$ at
$(\beta,z)$. Indeed the leading terms of $T-\beta,Z-z$ in
$Y-\alpha$ have respective orders two and one. The first has
nonzero constant leading coefficient and the second has a linear
leading coefficient of nonzero slope in $W$. Distinct local
monomials of the same weight therefore cannot cancel.

Let $s$ be the sum of those two local orders. Clearing by the
denominator of $\lambda$ to power 15 and taking the primitive
factor gives an irreducible $G(X,Y,W)$ with
$$
   \deg_X G\le H=A_*+15q_*+30=1042120,\qquad
   \deg_W G=b,\qquad \operatorname{wt}G=d-s.
$$
The $X$ bound is the one before reduction in section 3. Removing
factors cannot increase it. Moreover $G(X,Y_i,\theta Y_i)=0$.
The content factors do not vanish identically on this graph,
since $C_i\ne0$ as proved in section 2.

### Bounding the weight of the primitive factor

The poles of $Y_i=B_i/A_i$ are the $h+1$ error sites, each simple,
and $\theta Y_i$ has precisely those poles with order two.
We claim
$$
              d-s\le2b+c,\qquad c=\left\lfloor(5b-1)/9\right\rfloor.
$$
Otherwise in weight at most 59 retain all $Y,W$ monomials not
divisible by the leading monomial of $G$ for a term order refining
weight. With $N(w)=\#\{(i,j)\ge0:i+2j\le w\}$ the number retained
is at least
$$
       N_*=N(59)-N(59-2b-c-1),\qquad
       D_*=\left\lfloor 59(h+1)/(N_*-1)\right\rfloor.
$$
A nonzero polynomial on this support of $X$-degree at most $D_*$
can be made to vanish on the graph. Indeed the number of
coefficients is at least $N_*(D_*+1)>59(h+1)+D_*+1$, the latter
bounding the dimension after clearing the common pole divisor.
It is coprime to $G$ by the leading monomial restriction.
Eliminate $W$ by a resultant. Its $X$-degree is at most
$$
                        bD_*+29H<h+1 .
$$
The five integer cases have least margin 818168, checked in
the probe. This contradicts the graph height of $Y_i$ and
proves the claim.

### A discriminant contradiction

The nonzero $Z$-discriminant of $P$ has $T$-degree at most
$(b-1)(2d-4b)/3$. Indeed the coefficient of $Z^j$ has
$T$-degree at most $(d-4j)/3$. Each discriminant term uses
$2(b-1)$ coefficients with index sum $b(b-1)$ by scaling $Z$.

At any critical pair substitute $T=\beta+u^2,\ Z=z+uW$.
The resulting polynomial has a factor $u^\nu$ by the local
order. The change of $Z$ multiplies its discriminant by
$u^{b(b-1)}$, so the original discriminant has order at least
$(b-1)(\nu-b/2)$ at $T=\beta$. Summing over the two distinct
values of one surviving chart gives at least
$(b-1)(s-b)\ge(b-1)(d-3b-c)$. Three disjoint charts now
exceed the degree bound, since
$$
                     7d\ge28b>23b+9c .
$$
This proves the three-set bound.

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
least 1,201 even from the full error set. Hence $M\ge1200$,
so the rotation costs at least 1,200 deletions and 1,200 insertions.

## 8. Two private sets with their marks at radius 24

For a reference of either size, allow now at most **24** reference
deletions. Among **all** candidates there are at most two pairs
$$
         (\text{private set of the chosen head},\
           \text{set of all marks without labels}).
$$
Here the marks include the puncture, any all-correct site and
all overlaps. The argument uses the large characteristic of the
first prime throughout.

Either critical value determines both sets. Section 1 proves
this for the private set. The parity test of section 6 also
holds without the assumption of an even private-set size. In
the triple profile the additional case of a triple involving 0
gives order one there. When a missing edge involves 0, its
unused intersection can contribute $-2,0,2$ to the local order
of the critical value of $\phi$ if just one line vanishes,
preserving parity. Two vanishing lines there would force an
actual triple, since at least one of those lines represents an
actual overlap with 0. Thus the marked sites are again exactly
those with odd order of $\eta=A^4\beta$.

Assume three different pairs of sets occur and select one chart
for each. Their critical-value pairs are disjoint. We first
construct an equation for each chart's own coordinates
$Y_i=B_i/A_i,\ W_i=\theta Y_i$.

### Interpolating on the other two charts

Set $q_*=102$, $q=204$, $A_*=62000$. Fix chart $i$.
For either other chart $j$ let $\lambda_j/\lambda_i=N/D_0$
in lowest terms of degrees at most $q$. In independent variables
$U,V$ set
$$
     G=D_0\phi_i(U)-N\phi_j(V),\qquad C=\phi_j'(V).
$$
At each of the six solutions of $G=C=0$ take the pair
$$
                      (U,W)=(U,-\theta_0G/G_U).
$$
Indeed both roots of $C$ are simple and each gives three
distinct roots in $U$ by disjointness of the critical values.
In particular $G_U$ is nonzero there. Use $U,W$ weights $1,2$
globally, but local weights $2,1$ for differences from such a
pair.

Take 154 monomials $U^a W^b$ with $a+2b\le23,\ b\le10$
and $X$-degree at most $A_*$. Impose local order six at all
twelve pairs. Here are details of the count. For a derivative
$\partial_U^a\partial_W^b$ with $2a+b<6$ put
$$
         m=10-b,\qquad k_0=23-a-2b+2m.
$$
Substitute $W=-\theta_0G/G_U$ and clear by $G_U^m$.
Total degree in $U,V$ is at most $k_0$, and $X$-degree is at
most $A_*+m(q+3)$. Reduce first in $U$ by $G$ and then in $V$
by $C$. There are at most six remaining coefficients, each
of degree in $X$ after clearing at most
$$
       A_*+(m+\lfloor k_0/3\rfloor)q+3m+3(2k_0-3).
$$
Indeed the substitution for $U^3$ uses $\Lambda_i^{-1}$ and
introduces $N/D_0$ only in terms spending three $U$ powers.
It never increases the total $U,V$ degree. Thus a common
denominator needs at most $\lfloor k_0/3\rfloor$ copies of $D_0$
and at most $k_0-2$ of $\Lambda_i$. The remaining reductions
need at most $k_0-1$ copies of $3\Lambda_j$. Each numerator
satisfies the same degree allowance as its clearing factor.

Over the twelve derivative choices the excess over $A_*$ in
this last bound sums to 50442. For the two charts the coefficient
surplus is
$$
            154(A_*+1)-12[12(A_*+1)+50442]=14706 .
$$
Choose a nonzero solution $Q_i(X,U,W)$.

### Counting orders including at the exceptional sites

We show $Q_i(X,Y_i,W_i)=0$. To track denominators use the polynomial
$$
 B=G_U^{10}Q_i\bigl(X,U,-(\theta_0G+G_V W')/G_U\bigr)
$$
with arbitrary $W'$. Over $K$, reducing $B$ modulo $G$ in $U$
gives a remainder divisible by $C^6$. Indeed at a root $\alpha$
of $C$, the three roots of $G$ in $U$ have power-series expansions
in $V-\alpha$ with distinct constant terms. They change only in
order at least two since $G_V=0$ there. The substituted $W$
changes in order at least one for any fixed $W'$. Thus the values
of $B$ vanish to order at least six on all three expansions,
and the three-by-three Vandermonde is a unit.

The total $U,V$ degree of $B$ is at most 43 and its $W'$-degree
is at most ten. Use ordinary pseudo-division, allowing 43 copies
of $D_0\Lambda_i$ for the first reduction and 43 copies of
$(3\Lambda_j)^6$ for division by $C^6$. Substitution on the graph
with $W'=W_j$ gives
$$
 (D_0\Lambda_i)^{43}(3\Lambda_j)^{258}
 (D_0\phi_i'(Y_i))^{10}Q_i(X,Y_i,W_i)
     = \phi_j'(Y_j)^6 R(X,Y_i,Y_j,W_j),
$$
where $R$ has total degree at most 43 in the two $Y$ variables,
degree at most ten in $W'$ and $X$-degree at most
$H=A_*+53(q+3)+18\cdot43$. This identity also follows when the
actual function $G_U$ vanishes at isolated sites, since it holds
as a rational identity. The derivative formula is valid since
$G(Y_i,Y_j)=0$ and $C_i\ne0$.

Write $B_*=8q_*+36$ for the common-order estimate of section 2.
Each other chart $j$ gives six times the divisor of $C_j$,
with the following loss bounds.

* At infinity the contribution from $R$ costs at most $H$ since
  both $Y$ and $W_j$ are regular. The order of $\phi_j'(Y_j)$
  is that of the section $C_j$ minus one there, costing another
  six.
* On the finite zeros of $C_j$, $Y_j$ can have at most three
  poles. The poles of $Y_i$ add at most $2r+1$ others since both
  error sets omit at most $r=24$ reference sites. All are simple.
  Thus $R$ costs at most $43(2r+4)+20\cdot3$ more orders,
  including the double poles of $W_j$.
* The polynomial prefactors cost at most
  $43(q+3)+18\cdot43+10q$. The remaining $\phi_i'(Y_i)$ factor
  costs at most $10B_*$ in the positive zero count. At a common
  site with section orders $e_i,e_j$ one need only charge
  $\min(10e_i,6e_j)\le10\min(e_i,e_j)$.

Double counting between the two contributing charts costs at
most $6B_*$. The sum of all losses is at most 197676. Therefore
at least $24h-197676$ zeros would be required, exceeding the
pole height $23(h+1)+A_*$.

### Bounded degrees of the three velocities

Take an irreducible factor $P_i(X,U,W)$ vanishing on
$(Y_i,W_i)$, with $W$-degree $b$, $X$-degree $a$. Thus
$1\le b\le10$, $a\le A_*$. We claim its weight is exactly
$2b$, so the coefficient of $W^b$ is independent of $U$.

Suppose its weight is at least $2b+1$. Use $N$ from section 7
for weights $1,2$ and put
$$
    w=368,\quad M=N(w-2b-1),\quad n_*=N(w)-M-1,\qquad
    D_*=\lfloor(w(h+1)-Ma)/n_*\rfloor .
$$
In weight at most $w$ and $X$-degree at most $D_*$ the multiples
of $P_i$ have dimension at most $M(D_*-a+1)$ by additivity
of both degrees. The remaining dimension is at least
$(n_*+1)(D_*+1)+Ma>w(h+1)+D_*+1$. As before this forces
a graph relation coprime to $P_i$. Its $W$-resultant has
$X$-degree at most $bD_*+184a<h+1$, impossible. For clarity,
$D_*\ge a$ follows from $w(h+1)\ge(n_*+M)A_*$. The other
inequality follows by checking
$$
    b[w(h+1)-Ma]+184an_*<n_*(h+1)
$$
at $a=0,A_*$ for $1\le b\le10$ by linearity. The probe checks
the twenty integer cases with least margin 1058140958.


### A common extension and its trace

Consider the abstract field defined by $P_i=0$ over $K(U)$.
In it set
$$
          T=\lambda_i\phi_i(U),\qquad
          Z=\gamma_i(U)+\lambda_i\phi_i'(U)W .
$$
These $T,Z$ satisfy the same irreducible equation over $K$ for
all three charts. To see this, eliminate $U$ by a resultant
with $R_iT-L_i\phi_i(U)$, after expressing $W$ via $Z$ in
$P_i$. Clearing with $(L_i R_i\phi_i')^b$ gives $U$-degree
at most 40 and $X$-degree at most $A_*+20q_*+30$.
The resultant has $Z$-degree at most 30 and $X$-degree at most
$$
           43q_*+3(A_*+20q_*+30)=196596 ,
$$
since $40(q_*+3)\le43q_*$. Over $K(T)$ this resultant, up to
a scalar, is the norm of the transformed irreducible polynomial
over the cubic extension $K(U)$. It has only one distinct
irreducible factor in $Z$, since the three conjugates are
permuted transitively. The actual rational graph $(t,v)$
annihilates the resultant. No factor independent of $Z$ can
account for that by the height of $t$. Two distinct primitive
graph factors would have a nonzero $Z$-resultant of $X$-degree
at most $60\cdot196596<3h$, again impossible.

Write $L=K(T,Z)$ for this common abstract function field. Choose
one embedding of each $P_i$ field over $L$ in a common algebraic
closure. Denote the corresponding coordinates by $u_i,w_i$.
Put $E=K(T,u_1,u_2,u_3)$ and $F=E(Z)$, which also contains all
$w_i$. These extensions are separable of degree at most
$27\cdot30<p$ over $K(T)$.

The field $E$ has degree 27 even after extending the constant
field $K$ to its algebraic closure. Indeed the first two
cubics give degree nine as in section 7. Above either critical
value of the third, all their roots split into ordinary power
series, since their own critical values are disjoint. Thus their
compositum is unramified there. A root of the third cubic in
that compositum would embed a field ramified there, impossible.
This proves the assertion and gives the basis consisting of
$\prod_i u_i^{e_i}$ for $0\le e_i\le2$ over $K(T)$.

At every finite $T$ place the $u_i$ are integral, and at infinity
they have pole order $1/3$ normalized to pole order one for $T$.
The weight bound on $P_i$ implies that $w_i$ are integral at
finite places and have pole order at most $2/3$ at infinity.
Indeed a larger pole would leave $W^b$ alone at the highest
order. The displayed formula for $Z$ therefore gives pole
order at most $4/3$ at infinity and no finite poles. Take
normalized traces from $F$ to $E$ to obtain
$$
       \overline Z=\gamma_i(u_i)+
                       \lambda_i\phi_i'(u_i)\overline w_i
                 \qquad\text{for every }i.
$$
All the pole bounds survive by averaging conjugates.

In the indicated basis the coefficients of $\overline Z$ are
polynomials in $T$, of weights satisfying
$$
                   3\deg_T c_e+\sum_i e_i\le4.
$$
Here is a verification including ramification. At a finite
unramified value all 27 combinations of the three sets of
roots occur. A leading coefficient of a denominator pole would
give a polynomial of degree at most two in each variable
vanishing on this product, impossible. At a branch value only
one cubic ramifies. Multiply by the common denominator power
at that value. For each choice of the two other roots, the
residue polynomial in the remaining variable vanishes at the
simple root and to order two at the double root. Indeed on
the ramified sheet $T-\beta$ has order two in $u_i-\alpha$,
and the other two roots have no first-order variation. The
same interpolation rules this out. At infinity use a parameter
$s$ with $T=s^{-3}$. The three possible leading coefficients
of each $s u_i$ are distinct cube roots of a nonzero constant.
All 27 combinations occur by the degree computation and simple
root lifting. Thus the top-weight terms cannot cancel on every
sheet, proving the weight bound.

At either critical root $u_i=\alpha$, $T=\beta$, the trace
formula gives $\overline Z=\theta\beta$ for every choice of
the two other roots. Interpolating in those two variables,
each coefficient with positive exponent sum in them vanishes
at both critical roots of the first. If that sum is at least
three the coefficient is of degree at most one in $u_i$ and
independent of $T$. Thus all these monomials disappear.
If the sum is two, the possible quadratic term in $u_i$ has
already disappeared by applying the preceding case to another
pair of variables. So these terms vanish too. The only
remaining nonconstant $u_i$ terms are $c_i(T)u_i$ with $c_i$
of degree at most one. Each vanishes at both critical values
of another chart. Consequently
$$
        \overline Z=aT+b,\qquad
        \theta\beta=a\beta+b\quad\text{at all six values}.
$$

Every ratio of two nonzero differences of the six values has
derivative zero. Such a ratio is constant over $k$. Indeed
the values belong to a common extension of $k(X)$ of degree
at most eight. In that field the pole divisor of each value
has degree at most $8(2q_*+9)$ by the quadratic of section 2,
using its leading coefficient as a section including infinity.
A ratio of two differences therefore has height at most
$32(2q_*+9)<p$. A nonconstant function of this degree gives
a separable map and has nonzero differential.

Thus at any grid site all differences of distinct $\eta=A^4\beta$
have the same order. If the private sets differ, take a site
private to one chart but not another. Both values in the first
chart have order at least four and some value in the other
chart has order below four by section 1. Their differences
cannot have equal orders. If the marking sets differ, one pair
has odd orders and the other even orders at a site of difference.
This too is impossible. When all pairwise differences have the
same order, either all values have equal order or at most one
value has order larger than the minimum, by the valuation
inequality. This proves the two-pair bound.

## 9. Counting structures within the two pairs of sets

In fact **any** chosen private set and fully labeled marking
determine at most one labeled error partition, including the
choices of head outside the conventions of the earlier
[single-class reconstruction](half-quartet-exceptional-ratios.md).
Here is a uniform proof.

The four affine lines are determined up to common translation
and nonzero constant scale by the labeled overlaps. Choose
a triangle with distinct overlap sites. Translate its first
line to zero, fix the slope of the second, and determine the
third by its meetings with those two. The remaining line has
two known meetings at distinct sites. Translate back so that
the chosen head has line zero. Its full locator $A_i$ is known
and monic. Write $A_0=A_i$ in the remainder of this section.

Take the monic version $V$ of the excess factor. After rescaling
the three other factors by a common scalar the equation is
$$
       \prod_{j=1}^3(uA_0+\ell_j B_*)=
                     \frac{(X^n-1)V}{J_i A_0}.
$$
Here $u$ is nonzero and $\deg B_*\le h$. Such a rescaling is
available because cubing is bijective at the first prime.
At every private site $\Lambda$ is a unit and the equation
determines $B_*$ uniquely there, with value nonzero. For two
solutions let their differences be $\delta u,\delta B$.
Differentiating at a private site and subtracting gives
$$
        3\Lambda(\delta B)' +\Omega A_0'\delta u=0
$$
there. Thus $3\Lambda\delta B+\Omega A_0\delta u$ has double
zeros at all private sites and degree at most $h+3$, forcing
it to be zero.

If the scalars agree, this gives uniqueness. Otherwise
$C=B_*+u A_0\Omega/(3\Lambda)$ is the same for both solutions.
Put $w_j=1/\ell_j-\Omega/(3\Lambda)$, so $\sum_j w_j=0$.
After dividing by $\Lambda$ the product becomes
$$
      C^3+u^2 A_0^2 C\sum_{j<k}w_jw_k
          +u^3 A_0^3\prod_j w_j .
$$
Subtract the identities and cancel $A_0^2$. At a private site
where $D\ne0$ the quadratic symmetric sum is nonzero and $C$
is a unit, forcing equality of the two squared scalars. Such
a site exists since $\deg D\le4$. The product of the $w_j$
is not identically zero, since otherwise the three reciprocal
lines have constant ratio of differences. The identities now
force equality of the cubes too, a contradiction.

For a given unlabelled mark set its size determines the profile.
With head zero fixed as the chosen head, complete markings have
at most $8!$ assignments. Missing-edge markings have at most
$6\cdot6!$, and triple markings at most $4\cdot5!$.
Consequently at radius 24 there are at most **80,640** labeled
partitions with their puncture and **13,440** modulo permuting
the other three heads. These are upper bounds. They do not
assert that any such pattern exists.

Run `python3 -B scripts/probes/shifted-marked-list.py` for the arithmetic
checks and the two rational-function heights on the complete
sixteen-site control. The production proof uses the large
characteristic directly.
