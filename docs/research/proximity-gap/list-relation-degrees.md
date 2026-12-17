# Which physical hit sets can a single word realize?

## The question before counting

Suppose the positions of $t$ hits per message are specified, and
nothing else. There is no quotient domain, no promise about
dispersion and no model for the word. When can we fill in the
symbols? The test must allow extra agreements, because a witness
to a closed list bound can have them. It must insist that the
messages are distinct.

There is a description in terms of polynomial relations which works
on the original physical sites. The same relations answer the
question at **every** message degree. They give both a formula for
every compatible word and a hierarchy of the pairs of messages
which are forced to coincide. At the eighth-rate target there
are at most **110 polynomial parameters** beyond translation,
even for an arbitrarily large number of prescribed rows. These
parameters can have large degrees. The theorem places no bound
of 110 on the dimension over the alphabet.

Here is the idea. The usual locator vanishes on the errors. Thus
multiplying the received word by the locator makes it agree with
the multiplied message everywhere. Do this with all locators at
once. Any relation between them remains a relation after multiplying
by the common word. It remains true on the grid after replacing
that word separately in each term by the corresponding message.
For a short relation this already means a polynomial identity.
For a longer relation the discrepancy is exactly a multiple of the
grid vanisher. What is less apparent is that **all those multiples
are free** within their degree budgets. There is no missing
compatibility condition. This is the part that turns a necessary
test into an exact inverse description.

The proof below uses only one-variable polynomial arithmetic.
Reduced polynomial bases and the predictable degree property are
classical. The application here is to the complementary locators
and to pair separation over the whole range of list radii. No
priority claim is intended.

## 1. A fixed family at all degrees

Let $T_1,\ldots,T_m$ be $t$-element subsets of a finite set of
distinct evaluation sites in a field $K$, with $m\ge2$ and
$1\le k\le t$. Allow repeated subsets. Put
$$
 U=\bigcup_i T_i,\quad u=|U|,\quad R=u-t,\quad
 N(X)=\prod_{x\in U}(X-x),\quad
 P_i(X)=\prod_{x\in U\setminus T_i}(X-x).
$$
A filling consists of polynomials $f_i$ of degree below $k$ and
a word $w$ on $U$ with $f_i=w$ on $T_i$. Outside $U$ the word
can be arbitrary. At first allow the $f_i$ to coincide.

Let $S$ be a polynomial basis matrix of the relations
$\sum_i b_i P_i=0$, with independent leading row vectors. The
degree of row $j$ is $\mu_j$, the largest degree of its entries.
There are $m-1$ rows. We will show that
$$
 0\le\mu_j\le t,\qquad \sum_j\mu_j=R.
$$

**Parametrization theorem.** Put $d=t-k$. Modulo adding the same
polynomial of degree below $k$ to the word and all messages,
fillings are linearly and bijectively parametrized by
$$
 H_j=\frac{\sum_i S_{ji}P_i f_i}{N},
 \qquad \deg H_j<\mu_j-d. \tag{1}
$$
A nonpositive degree budget means $H_j=0$. The dimension over
$K$ of the space of fillings on $U$ is therefore
$$
 k+\sum_j(\mu_j-d)_+ .
$$
There is one list of templates $D_{ji}$ for all $k$, each of
degree at most $t-\mu_j$, with $D_{j1}=0$. Every filling has
$$
 f_i=f_1+\sum_{\mu_j>d}H_jD_{ji} . \tag{2}
$$
In each row $j$ the templates themselves agree with one common
word on the prescribed sets. For sites in the intersection
$T_i\cap T_l$, $D_{ji}-D_{jl}$ vanishes. There is no common
multiplicative factor required in (2).

**Pair test.** Over the rational function field $K(X)$ set
$$
 V_a=\operatorname{span}_{K(X)}
 \{b:\sum_i b_iP_i=0,\quad b_i\in K[X],\quad \deg b_i\le a\}.
$$
Let $e_i$ be the coordinate rows and $z_i=e_i/P_i$. Define
$$
 \lambda(i,l)=\min\{a\ge0:z_i-z_l\in V_a\}.
$$
Then $f_i=f_l$ in **every** filling precisely when
$\lambda(i,l)\le t-k$. The relations $\lambda(i,l)\le a$ are
nested equivalence relations. In particular
$$
 \lambda(i,l)\le\max(\lambda(i,j),\lambda(j,l)),\qquad
 \lambda(i,l)\le t-|T_i\cap T_l|. \tag{3}
$$
If $|K|>\binom m2$, the family admits a filling by pairwise
distinct messages if and only if
$$
 \min_{i<l}\lambda(i,l)>t-k . \tag{4}
$$
Thus for a fixed family the least possible message dimension is
$t+1-\min_{i<l}\lambda(i,l)$, with $t+1$ denoting impossibility
in the range $k\le t$. Pair separation depends only on the
specified physical sets and the field. No received word occurs
in (4).

## 2. Constructing the relations

The monic polynomials $P_i$ have gcd 1. Indeed every point of $U$
is selected by someone. Apply the Euclidean algorithm to the
column $P$ by invertible polynomial row operations to obtain a
unit followed by zeros. The last $m-1$ rows of the transformation
give a polynomial basis of the kernel. If their leading vectors
are dependent, cancel the leading vector of a participating row
of largest degree by subtracting scalar multiples of other
participating rows shifted by powers of $X$. This row operation
is invertible over $K[X]$ and lowers the sum of degrees. Iterating
gives $S$. Its rows are part of a unimodular matrix. They are
independent at every finite point. Their signed maximal minors
are a common nonzero constant times the $P_i$, by cofactor
expansion of the unimodular matrix. At least one such minor has
degree $\sum_j\mu_j$ by independence of the leading vectors.
All have degree $R$, proving the sum formula.

For every nontrivial polynomial combination of rows the degree
is the maximum of the row degrees plus the degrees of their
respective coefficients. Otherwise the leading vectors would
be dependent. In particular $V_a$ is exactly the rational span
of the rows of degree at most $a$. For $i\ne l$, the two-entry
relation
$$
 \frac{P_l e_i-P_i e_l}{\gcd(P_i,P_l)}
$$
has degree $t-|T_i\cap T_l|$ and is a rational multiple of
$z_i-z_l$. For one fixed $i$ these relations are independent
as $l$ varies. Hence $V_t$ contains the full relation space,
proving $\mu_j\le t$ and the second part of (3). The first part
follows by adding differences.

## 3. Why the free parameters really lift

Set $Y_i=P_i f_i$. At $x\in U$, $Y(x)=w(x)P(x)$ since either
$P_i(x)=0$ or $f_i(x)=w(x)$. Thus $SY$ vanishes on $U$. Its
$j$-th entry has degree below $R+k+\mu_j$. Division by $N$ gives
(1). In particular a relation of degree **equal to** $t-k$
is still short, since the product has degree at most $u-1$.

For the converse consider the map
$$
 S:(K[X]_{<R+k})^m
 \longrightarrow \bigoplus_{j=1}^{m-1} K[X]_{<R+k+\mu_j}.
$$
Its kernel comprises the polynomial multiples of $P$ by
polynomials of degree below $k$. Over $K(X)$ the kernel is the
line of $P$, and the gcd 1 condition makes its multiplier
polynomial. The target has dimension
$(m-1)(R+k)+R=m(R+k)-k$. By rank and nullity the map is onto.

Take **arbitrary** $H_j$ within the bounds in (1) and solve
$SY=NH$. At every $x\in U$, $S(x)$ has full row rank and
$P(x)\ne0$. Hence $Y(x)=w(x)P(x)$ for a unique $w(x)$. In
particular $Y_i$ vanishes at every root of the squarefree $P_i$,
so $Y_i=P_i f_i$ with $\deg f_i<k$. At each point of $T_i$
the locator is nonzero, giving the required match. The kernel
is exactly the freedom of common polynomial translation.

For each $\mu_j>0$ take $k=t-\mu_j+1$, set $H_j=1$ and all
other parameters zero, and subtract the first message from
every message. Call the resulting polynomials $D_{ji}$. Rows
of degree zero need no template and may use zeros. Multiplying
a template by its allowed parameter then has degree below $k$
at any active dimension, since
$(\mu_j-d-1)+(t-\mu_j)=k-1$. This proves (2) and shows why
the same templates work for the whole filtration.

## 4. Pair separation and the prize budget

Expand $z_i-z_l$ uniquely in the rational row basis of $S$,
with coefficients $\gamma_j$. Applying it to $Y$ gives
$$
 f_i-f_l=N\sum_j\gamma_jH_j.
$$
Forcing equality for all parameters is equivalent to having
$\gamma_j=0$ on every row of degree greater than $d$, since we
may set just one of those parameters to 1. This is precisely
membership in $V_d$. For any pair which is separable, the choices
of constants $H_j$ failing to separate it form a proper linear
subspace. The union of fewer than $|K|$ proper subspaces cannot
cover a finite-dimensional space over a finite field, by counting.
Over an infinite field use the nonzero product of finitely many
linear forms. This proves (4). In particular constant parameters
suffice for existence, though arbitrary polynomial parameters
matter for describing every solution.

For a prize prime $p<2^{256}$ put $m=\lfloor p/2^{128}\rfloor+1$.
Then $m-1\le p/2^{128}$ and $m\le2^{128}$, so
$\binom m2\le p/2$. A positive-width vector filling separates
each pair in some component and therefore passes the scalar
test. Conversely embed the scalar solution in one component.
Thus the test has the correct width quantifier for the first
forbidden population.

There are at most $\lfloor (n-t)/(t-k+1)\rfloor$ active polynomial
parameters, since the active degrees sum to at most $R\le n-t$.
Here are the counts at the four candidate agreement levels used
in this research, one hit above the corresponding constructions.

| Rate | $t$ | Maximum number of active parameters |
|---:|---:|---:|
| $1/2$ | 549453858 | 41 |
| $1/4$ | 278921216 | 75 |
| $1/8$ | 142606336 | 110 |
| $1/16$ | 71303168 | 238 |

In particular a family of selected physical sets of size $m$ at
any of these targets would disprove the corresponding proposed
upper bound as soon as it passed (4). Conversely any violating
list supplies such a family by choosing $t$ hits per member. The
number of sets to consider is still immense. Bounding the largest
family that can keep every pair apart is the unresolved step.


### A direct description at a new site

The same ranks have another interpretation which avoids choosing
a normal form. Fix $z$ outside $U$, prescribe one prediction $g_i$
at $z$ for each message, and leave the word on $U$ unknown. Put
$Q_i=N/P_i$. On $T_i\cup\{z\}$ the values come from a polynomial
of degree below $k$ exactly when
$$
 \sum_{x\in T_i}\frac{b_i(x)w(x)}{(x-z)Q_i'(x)}
      +\frac{b_i(z)g_i}{Q_i(z)}=0
   \qquad(\deg b_i\le d).
$$
These are interpolation checks on $t+1$ points. They are necessary
by taking a leading coefficient, and the $d+1$ checks on monomials
are independent by evaluation, which proves sufficiency.

A combination of these checks cancels the unknown word precisely
when $\sum b_i P_i$ vanishes on $U$, since
$Q_i'(x)P_i(x)=N'(x)$ at a selected site. Its degree is at most
$R+d=u-k$, so vanishing is equivalent to being a relation.
Linear elimination therefore gives the exact set of predictions,
$$
 \sum_i b_i(z)P_i(z)g_i=0
 \qquad\text{for every relation of degree at most }d .
$$
This describes a space of dimension $q=1+\#\{j:\mu_j>d\}$,
since the short rows remain independent at $z$. It also gives
a way to read $q$ from the filling dimensions. The kernel of
evaluation is the space of fillings one message degree smaller
multiplied by $X-z$. Working at a formal indeterminate $z$
recovers the pair test without specializing any minor.


## 5. A common projective representation of the physical sets

There is more structure than just the count of parameters.
Let $q$ be one plus the number of active parameters and put
$A=\sum_{\mu_j\le d}\mu_j$. Then
$$
 A\le R-(q-1)(d+1).
$$
There exists a $q$-by-$m$ polynomial matrix $C$ with row degrees
$a_1,\ldots,a_q$ summing to $A$, of rank $q$ at every finite
point and with independent leading row vectors. For its column
$c_i$ there are polynomial rows $L,M$ with
$$
 P_i=Lc_i,\quad P_i f_i=Mc_i,\qquad
 \deg L_j\le R-a_j,\quad \deg M_j<R+k-a_j. \tag{5}
$$
The first row $L$ and the entire matrix $C$ depend only on the
sets and $k$. The row $M$ can vary with the filling. In particular
at every $x\in U$ the selected indices are exactly those whose
specialized columns lie outside the hyperplane $L(x)c=0$.
The row $M(x)$ equals $w(x)L(x)$ by spanning.

To prove this, put the short rows of $S$ first in a unimodular
matrix $J$ completing them. Take the last $q$ columns of $J^{-1}$
and transpose. Their rows form a polynomial basis of the
annihilator of the short rows. Reduce the leading row vectors
as in Section 2 to get $C$. By complementary minors of an
inverse, each maximal minor of $C$ is, up to a nonzero constant,
the complementary maximal minor of the short rows. The reduction
uses unimodular operations, so this statement survives it.
One minor on each side has degree the sum of the row degrees
on that side, proving $\sum a_j=A$. This includes the case of
no short rows, with empty minor 1. Both $P$ and $Y$ are
annihilated by the short rows, giving (5) by the predictable
degree property.

Over $K(X)$, two columns are proportional exactly when the
two messages are forced equal. Indeed the nonzero evaluations
by $L$ fix the proportionality factor. Equality of the normalized
columns $c_i/P_i,c_l/P_l$ is equivalent to $z_i-z_l$ belonging
to the row span of the short relations. Thus the entire pair
test is encoded in one configuration of projective points.

**A coverage consequence.** Choose *any* $q$ rationally independent
columns. At a site in $U$ outside the union of their selected sets
the nonzero row $L(x)$ kills all of them. The corresponding minor
therefore vanishes. Its degree is at most $A$, so the chosen sets
cover all but at most $A$ sites of $U$. For example, at eighth
rate if there are 110 active parameters, **every** rational basis
of 111 columns misses at most $2h-110$ sites of $U$.

The opposite extreme also has a concrete interpretation. With
only one active parameter, every message difference has one common
polynomial factor $H$ of degree below $\mu-(t-k)$, times a
difference from one fixed template of degree at most $t-\mu$.
The first factor can buy common zeros. The second must account for
the variation in the selected hits. This conclusion does not
assert the template is a polynomial in a power of $X$.

### Which additional hits are unavoidable?

A column $c_i$ can specialize to the zero vector at some finite
sites, even though it is nonzero over $K(X)$. In fact, its monic
polynomial content records all those hits on $U\setminus T_i$
which occur in every filling. Denote this set by $E_i$. Then
$$
 \gcd_j C_{ji}=\prod_{x\in E_i}(X-x).
$$

To see this put $r=q-1$. For the $r$ active templates let $M_j$
be the representing rows of their multiplied messages in (5).
Form the square matrix $B_0$ with first row $L$ and subsequent
rows $M_j$. Write $F$ for the matrix with first row all ones
and subsequent rows the active templates. We have
$$
 B_0 C=F\operatorname{diag}(P_i).
$$
The right side has independent rows over $K(X)$. Multiplying by
the transpose of the active relations gives a zero first row
and $N$ times an identity matrix below it. The first row of
$F\operatorname{diag}(P_i)$ itself is nonzero. Thus $\det B_0$
is nonzero. At $x\in U$ each template row specializes to
$w_j(x)L(x)$, where $w_j$ is its corresponding word. Subtract
these multiples of the first row to see a factor $(X-x)^r$.
By the degree bounds using the individual template degrees,
$$
 \deg\det B_0\le qR+\sum_{\mu_j>d}(t-\mu_j)-A
               =ru.
$$
Consequently $\det B_0=cN^r$ with $c\in K^\times$.

Now fix $x\in U\setminus T_i$. After the preceding row operations
divide each template row by $X-x$. The resulting matrix is
invertible at $x$, by the exact determinant identity. Its product
with $c_i$, evaluated at $x$, has first coordinate zero and
remaining coordinates
$$
 P_i'(x)(D_{ji}(x)-w_j(x)).
$$
Since $P_i$ is squarefree, the column vanishes precisely when
every template hits there. This is equivalent to a hit in every
filling by (2). The content divides $P_i$ by (5), proving the
claim.

Thus after dividing out the contents the columns define projective
points at every finite site. In fact for **every** rational column
basis $I$,
$$
 \sum_{i\in I}|E_i|+
 \left|U\setminus\bigcup_{i\in I}(T_i\cup E_i)\right|\le A .
$$
The corresponding minor of the divided columns has degree at most
$A-\sum_{i\in I}|E_i|$ and vanishes at every site counted by the
second term. At the prize parameters a single filling can realize
all these enlarged hit sets exactly, with every separable pair
distinct. Indeed each additional unwanted equality on $U$ rules out
a proper subspace of the constant parameters, and
$\binom m2+mn<p$ since $m\le2^{128}$, $n=2^{30}$ and $p>2^{254}$.
Outside $U$ choose a symbol avoiding all predictions.

For a small example take the four lines $f_s=sX+s^2$ over
$\mathbb F_{257}$ for $s=1,2,4,8$. The pair intersections are
at the six different sites $-(s+a)$. Mark all three intersections
of each line, except on line 1 replace its intersection with
line 8 by the private site 0. At $k=2$ the unmarked intersection
on line 1 is still forced. The lines 2 and 4 have one prescribed
intersection, so they determine the filling up to rescaling and
common polynomial translation. Each remaining line has two
specified values at its intersections with 2 and 4. This also
explains the forced hit for a zero scaling.

### A necessary degree near the first failure

Suppose $t$ is the largest hit count achievable by $m$ distinct
messages at dimension $k$. Write $a<k$ for any positive integer
with $m\binom ta<\binom na$. For every choice of $t$ hits per
message,
$$
 1\le\min_{i<l}\lambda(i,l)-(t-k)\le a . \tag{6}
$$
Indeed, if the difference were greater than $a$, the very same
sets would admit distinct messages at dimension $k-a$. Choose
an $a$-set of physical sites contained in none of the marked
sets, which exists by the counting inequality. Multiply both
the messages and the received word by its vanisher. This
preserves distinctness, fits the degree budget and adds at least
one hit per message, contradicting maximality. As a rational span
changes only at some $\mu_j$, (6) forces an actual relation
degree in this interval. At the four candidate $t$ values in
Section 4 the choices $a=133,66,44,33$ respectively work even
for $m=2^{128}$. The application of (6) at any particular
candidate requires that it be maximal.

This exhibits a connection between a purely algebraic threshold
and the last common zero in the construction. It does not yet
say how many rows can remain distinct when a short relation is
about to identify two of them.

## 6. A check independent of basis reduction

Run `python3 scripts/probes/probe_list_relation_degrees.py`.
The [probe](../../../scripts/probes/probe_list_relation_degrees.py)
forms the direct hit equations in the message coefficients,
eliminating the word by requiring equality where two selected
sets intersect. It compares the dimension and every forced pair
to a second computation on polynomial relations in characteristic
257.

For the latter computation write $b_a$ for the nullity of the
coefficient map $(b_i)\mapsto\sum_i b_iP_i$ for $\deg b_i\le a$.
The degree property gives
$b_a=\sum_j(a+1-\mu_j)_+$. Thus first differences give the number
of rows with degree at most $a$ and second differences give the
degree distribution. The probe never constructs a reduced basis.
At a point outside $U$ the evaluated degree-bounded relations span
the evaluated short rows and have that same predicted rank.
A forced pair has identical normalized columns in this computation
at every such point. If it is separable, a template separates
the pair by a nonzero polynomial of degree below $k$, so at least
one of $k$ distinct test points distinguishes them.

The check also evaluates the short relations at each site of $U$
without dividing by $P_i(x)$. It compares the coordinates vanishing
on their entire annihilator to the extra hits forced by the direct
equations. In the four-line example it finds relation degrees
$1,1,2$ and the single unmarked hit at $248=-9$ on the first line.
It verifies the four zero-set sizes in (6) by exact binomial
comparisons.


Checks cover all 1096 families of at least two distinct subsets
for $(n,t)=(4,2),(5,3),(5,4)$ on the chosen sites, and 48 seeded
families on the 16th roots of unity. Each family is tested for
every $1\le k\le t$. They are regression tests for the mathematics.
The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/ListRelationDegrees.lean)
addresses the short-relation identity from term degree bounds,
pair detection, transitivity and monotonicity of the classes,
and the budget from the sum of degrees. Polynomial basis
reduction, lifting (1) and the complete equivalence (4) are
written proofs. Neither the finite checks nor the equivalence
give the missing extremal bound.
