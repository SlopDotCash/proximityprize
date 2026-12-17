# Choosing a filling with no rational second coordinate of moderate degree

## Statement

Let $k=2^{27}$, $n=8k$, $t=17k/16$, $m=2^{126}+1$ and
$K=\mathbb F_p$ with $p>2^{254}$. Suppose there is a list of
$m$ distinct scalar polynomials of degree below $k$ agreeing with
one word at least $t$ times apiece at any $n$ distinct sites.

**Theorem.** There is a new word and a list $F_1,\ldots,F_m$
over $K$ with **exactly the same hits and misses**, still
distinct and of degree below $k$, having the following property.
For any rational function $R\in K(X)(Y)$ of degree at most
$2^{59}$ in $Y$, defined at all $F_i$, suppose $R(X,F_i)$ are
polynomials of degree below $k$ agreeing with a common second
word on all those hits. Then
$$
 R(X,Y)=a(X)Y+b(X)\qquad(a,b\in K(X)).
$$
Constants are allowed. The same obstruction holds after extending
the constant field.

This says that if an overflow does exist, one can arrange for
it to resist a particular way of explaining the list by a second
coordinate. The transformed coordinate would need to see more
than a rational function of moderate degree in the first.
The theorem does not produce an overflow. The proof first uses
a fixed sublist size for clarity. Section 5 proves both versions
for a whole list of size one above the actual field-dependent
budget at each of the four proposed thresholds.

## A short proof by composition

The [resultant height theorem](list-rational-height.md) gives
a gap in the degrees of rational functions. There is a way to
use that gap twice which dispenses with choosing a generic
direction in the full space of fillings. It actually supplies
a way to get the new list **from the original one by a single
rational function of degree at most 31**.

Write $f$ for the starting list and work first over an
algebraically closed constant field $\Omega$ extending $K$.
Consider all $A\in\Omega(X)(Y)$ of degree at most 31 in $Y$
defined on every $f_i$, such that the $A(f_i)$ are polynomials
of degree below $k$ agreeing with one word on all the original
hits. Denote this set by $\mathcal L_f$. The word can depend
on $A$.

**The gap makes $\mathcal L_f$ a vector space over $\Omega$.**
For two members any constant linear combination has degree at
most 62. Its evaluations still satisfy the linear requirements.
The gap excludes degrees 32 through 62. Evaluation is injective
on this space, by counting roots of the difference. Thus it is
finite-dimensional, since the output polynomials are bounded in
degree. It contains $1$ and $Y$.

Let $D_f$ be the coefficientwise maximum of the pole divisors
of a basis on the geometric $Y$ projective line. This bounds
the poles of every member, independently of the basis. A
generic constant linear combination realizes every maximal
order at once. Indeed loss of the leading coefficient at any
one pole excludes a proper linear subspace of choices. It follows
that
$$
 1\le\deg D_f\le31,\qquad \infty\in\operatorname{supp}D_f .
$$
The same divisor controls **all** compatible rational maps
through degree $2^{59}$, by the gap.

We can choose the combination over the original alphabet.
The space of evaluated tuples, viewed in the $mk$ polynomial
coefficients, is invariant under Frobenius on constants,
fixing $X,Y$. Its reduced row echelon basis is unique, hence
fixed by Frobenius and defined over $K$. Each corresponding
rational function is fixed too by uniqueness under evaluation.
A reduced numerator and denominator normalized to monic
denominator therefore have coefficients in $K(X)$.
For an arbitrary extension issue, the space computed first over
$\overline K$ does not grow in dimension over a larger
algebraically closed $\Omega$. The same descent gives a basis
over $K$ even there, whose maps were already available over
$\overline K$.

Now choose a combination $A$ of that basis over $K$. Avoid
cancellation at the at most 31 poles, collision of any two
outputs, and any new hit at a previously missed site of the
marked union. For the last requirements compare with one fixed
hit row per site. The choice $Y$ witnesses that each of the
collision and miss conditions to be avoided is proper. A
nonzero linear equation even over an extension field costs at
most a $1/p$ fraction of the choices. Since
$$
 31+\binom m2+mn<p ,
$$
we obtain $A$ with pole divisor **exactly** $D_f$, and
$F=A(f)$ is a distinct list with the original hits and misses
on the union. On unused sites choose a symbol outside the at
most $m$ predictions.

Let $R$ be a map as in the statement on this new list. Its
degree is at most 31 by the gap on $F$. Then $R\circ A$ has
degree at most $31^2$ and produces a compatible tuple on $f$,
because its hits were retained. Apply the gap on $f$. Thus
$R\circ A$ lies in $\mathcal L_f$, and
$$
 \deg R\ \deg A=\deg(R\circ A)\le\deg D_f=\deg A .
$$
This forces $\deg R\le1$. A nonaffine Möbius transformation
would still have a finite pole. Its preimages under $A$ form
a nonempty fiber disjoint from the poles of $A$. But each
would be a pole of $R\circ A$, contrary to the common pole
bound. Therefore $R$ is affine, proving the theorem.

**A restriction on every starting list.** For any transition
$F=A(f)$ of degree at most $2^{59}$ preserving the exact
pattern and distinctness, the same composition argument gives
$$
 A^*D_F\le D_f .
$$
Indeed compose with a map on $F$ realizing all poles of $D_F$.
Pole divisors pull back under composition with multiplicities.
In particular any chain of such changes has at most four
steps of degree at least two, since $2^5>31$. This restriction
does not require first replacing the original word.

## A stronger conclusion for a different choice of filling

The rest of this note gives an independent argument for the
low degrees. It excludes a map of degree through 31 even when
its output is allowed in the **rational span** of the physical
fillings. Such an output need not itself be a polynomial tuple
of bounded degree. This extra conclusion is for the choice
constructed below. The short proof above additionally relates
its chosen filling to the original by one map.

## 1. Keep the hit pattern, vary the polynomials

Let $E=K(X)$. Denote all original hit sets by $T_i$ and their
union by $U$. Take the $K$-space of tuples of polynomials of
degree below $k$ which agree pairwise wherever the prescribed
$T_i$ overlap. Its span $V$ over $E$ has dimension $2\le q\le111$.
Indeed choose just $t$ of the hits of each row and apply the
[relation-degree theorem](list-relation-degrees.md). The sum of
the relation degrees is at most $n-t=111(t-k)$ and the ones
together with the active rows span all these tuples. Restoring
the extra hit requirements can only lower this dimension.
The same linear equations describe the compatible tuples over
extensions. The ones and the original separating tuple are
independent.

Choose a basis $v_1,\ldots,v_q$ of $V$ consisting of physical
fillings, including the original tuple and the ones. For
indeterminates $z=(z_1,\ldots,z_q)$ put $F=\sum z_i v_i$.
The $m$ entries are distinct in $E(z)$.

We first record why the **generic** filling admits no
nonaffine rational map of degree at most 32 into the compatible
span, even after deleting up to $31q+31$ entries. In this
assertion the coefficients of the map may lie in any **finite
separable** extension of $E(z)$. Write $M$ for the number of
remaining entries and $V'$ for the restricted constant span.
We use $M>(2q-1)32$.

Suppose $R(F)$ belongs to the restricted span after scalar
extension. Represent it on the retained entries as $\sum b_i v_i$,
using restrictions of the basis. Extend each $\partial_{z_i}$ to the separable field
by implicit differentiation of minimal polynomials and set
$\delta=\sum b_i\partial_{z_i}$. On these
entries $\delta F=R(F)$, and $\delta$ preserves the restricted
span. Set
$$
 R_0=R,\qquad R_{h+1}=\delta R_h+R\,\partial_Y R_h .
$$
Then every $R_h(F)$ belongs to the restricted span.

For polynomial $R$ of degree $d\ge2$, the degrees
$d+h(d-1)$ strictly increase through $h=q-1$ and stay below
$M$ and $p$. If $R$ has a finite pole of order $b$, then at that
pole $R_h$ has order $b+h(b+1)$. Indeed differentiation of
coefficients increases pole order by at most one at a moving
finite pole. The term with the $Y$ derivative has strictly larger
order, and its leading multiplier is nonzero in this
characteristic. One can split the denominator in a separable
extension since its degree is at most 32 and less than $p$.
All poles of $R_h$ are bounded by $(2h+1)A$ where $A$ is the
pole divisor of $R$. This follows at finite poles by the same
calculation. At infinity differentiation of coefficients does
not increase pole order and $\partial_Y$ cannot create a pole
there from a regular function.

Thus $1,R_0,\ldots,R_{q-1}$ are independent functions. They
remain independent on evaluation since every nonzero combination
has pole divisor of degree at most $(2q-1)32<M$, and hence fewer
than $M$ distinct zeros. This contradicts the dimension bound.
The argument works with the same derivation after restriction
because the $v_i$ need only span the restricted space.

## 2. Make the bad event a small system of equations

We will handle rational degree through $j=31$ by specialization
and use the [resultant height bound](list-rational-height.md)
for the rest. It is important to exclude spurious solutions
where a denominator kills a vector of small support.

As long as the current restriction of $V$ contains a nonzero
vector supported on at most $j$ entries, delete its support.
Each step drops the dimension by at least one. This costs at
most $jq$ rows in total. The resulting space $V_*$ still
contains the ones and a separating vector, and has no nonzero
vector of support at most $j$, even after extending scalars.
Indeed restriction to the complement of any set of at most
$j$ rows is injective on this space, and full rank persists
under extension of scalars.

On the retained rows take $W$ to be the subspace of $V_*$
vanishing on two fixed distinct rows. It has codimension two.
When $W=0$ the two independent vectors $1,F$ already span
$V_*$, and any degree-$j$ map with affine evaluations must
be affine by root counting. Otherwise consider
$$
 0\ne h\in W,\qquad 0\ne B\in E[Y]_{\le j},\qquad
 B(F)h\in\operatorname{span}(1,F,\ldots,F^{j+1}). \tag{1}
$$
Here all spaces may be extended to the field under consideration.
Products of vectors are entrywise. A nonaffine rational map
of degree at most $j$ into $V$ implies (1) whenever the input
entries are distinct. Subtract the affine function matching
the two fixed rows and clear the denominator of a reduced
presentation. The numerator
now has degree at most $j+1$. The remaining vector cannot be
zero since coincidence with the affine function on all retained
rows forces a rational identity.

Test (1) by the maximal minors of the matrix whose columns are
$1,F,\ldots,F^{j+1},B(F)h$. The first $j+2$ columns have full
rank for distinct entries. These minors are bilinear in the two projective
unknowns $h,B$, with coefficient degree at most
$$
 1+\cdots+(j+1)+j=559
$$
in $z$. Write $r=\dim W-1$ and $L=r+j\le q-3+j\le139$.

**The bilinear system is empty over the algebraic closure
of $E(z)$.** To check separability here, use the Segre
embedding of $\mathbb P^r\times\mathbb P^j$ over $E(z)$
by the products of one coordinate from each factor. Its
degree is $\binom Lj\le2^{139}<p$, from the leading term
of the degree-$s$ Hilbert function
$\binom{s+r}r\binom{s+j}j$. The equations are hyperplanes
in this embedding.

If the intersection were geometrically nonempty, it would
have a closed point of degree at most $\binom Lj$ **over
$E(z)$**. Indeed retain irreducible components over this
base field as each hyperplane is imposed. By the hyperplane
section degree formula, the total degree cannot increase,
including components contained in a cutting hyperplane.
If necessary cut a surviving positive-dimensional component
further by hyperplanes over the base field not containing it.
Projectivity ensures a nonempty section until dimension zero.
A closed point over the base has degree its full residue
field degree, including inseparability. As this degree is
below $p$, it gives a solution over a finite separable
extension. Merely counting geometric points would not have
justified this step.

For such a solution, take the numerator of degree at most
$j+1$ given by (1) and divide by $B$. Delete at most $j$ more
rows where $B(F_i)=0$. The rational function on the rest has
degree at most 32. It cannot be affine. Otherwise $h$ minus
that affine function of $F$ is supported on at most $j$ retained
rows, hence zero already on the whole restriction by pruning.
Its two fixed zero values would imply $h=0$. We now have the
contradiction of Section 1, including the possible deletions.

## 3. Choose all the coefficients in the prize field

Specialize one $z_i$ at a time, retaining the following two
properties over the field of the remaining indeterminates.

1. The entries stay distinct, and the prescribed misses on
   $U$ stay misses.
2. The projective system remains insoluble over the algebraic
   closure.

For a miss compare the message value with the value of one
fixed marked row at that site. The linear form is nonzero
initially because one of the basis vectors is the original
filling. Thus the first property excludes at most
$\binom m2+mn$ choices at each step.

For the second property work over the algebraic closure of
the field of the remaining variables and write $z$ for the
single coefficient to be chosen. Use all monomials of
multidegree $(559,1,1)$ to embed
$\mathbb P^1\times\mathbb P^r\times\mathbb P^j$.
Its degree is
$$
 559(L+1)\binom Lj ,
$$
since the degree-$s$ Hilbert function is
$(559s+1)\binom{s+r}r\binom{s+j}j$. In both embeddings
every monomial of the required multiple of the multidegree
is a product of $s$ coordinate monomials, giving the formulas.

After homogenizing in $z$, the equations cut by hyperplanes.
Projection of their intersection onto the first projective
line has closed image by projectivity. This image is proper
since its generic fiber is empty by the maintained property.
It therefore consists of finitely many points. Each
irreducible component maps to just one point. By the same
degree argument the number of excluded scalars is at most
$559(L+1)\binom Lj$.

The total exclusion per step is bounded by
$$
 \binom m2+mn+140\cdot559\cdot2^{139}
 <2^{254}<p .
$$
We can thus specialize each coefficient in $K$. On the sites
outside $U$, choose a symbol avoiding all the at most $m$
predictions there. The resulting word has exactly the desired
hit pattern. The projective test rules out nonaffine rational maps
through degree 31. Geometric emptiness also precludes points
over arbitrary extensions, by applying the Nullstellensatz
on each affine chart. Since **all** actual hits have been kept,
the resultant bound rules out the remaining degrees through
$2^{59}$. This proves the theorem.

## 4. A scalar consequence of rigidity

Here is a restriction on a single physical filling which does
not mention a second word. Use any of the rigid choices in the
theorem. Translate by $F_1$ so that $F_1=0$, and put
$$
 P_{il}=\prod_{x\in T_i\cap T_l}(X-x),\qquad
 C=\gcd_{i<l}\frac{F_i-F_l}{P_{il}},\qquad H_i=F_i/C.
$$
Use monic gcd. The pairs with row 1 ensure polynomiality, and
the $H_i$ still agree on every prescribed overlap. Let
$d=\max_i\deg H_i$. Form the [quadratic gcd](list-quadratic-collapse.md)
$W_H$ on the $H_i$ using the **original** $T_i$.
The Chinese remainder criterion there uses only the overlap
sets and allows them to have different sizes. Necessarily
$$
 \deg W_H\le 2d-k,\qquad d\ge\lceil k/2\rceil,\qquad
 \deg C\le k-1-\lceil k/2\rceil .
$$
Otherwise the criterion gives a quadratic function of $H_i$
whose evaluation is a physical compatible filling of degree
below $k$. Composing with the affine translation and division
in the original coordinate gives a quadratic function of the
rigid list, impossible. In particular the number of finite
points outside $U$ where the normalized messages collectively
take at most two values is at most $2d-k$, even over the
algebraic closure.

**If only one template is active, no change of filling is needed.**
For equal $t$-element marks let $\mu$ be the single relation
degree above $t-k$. If a separating tuple exists, the active
template itself separates the rows. All compatible tuples
are affine in this template over $E$. For at least three rows,
the square of the template cannot be such an affine function
by root counting. Therefore the template degree, at most
$t-\mu$, is at least $\lceil k/2\rceil$. In particular
$$
 t-k<\mu\le t-\lceil k/2\rceil .
$$
At the proposed eighth-rate agreement this yields
$\mu\le9k/16$. This last argument works even for marks that
omit some actual hits and in arbitrary characteristic.

## 5. At all four candidate thresholds and the actual budget

For $2^{254}<p<2^{256}$ and $n=2^{30}$, take
$$
 m=\lfloor p/2^{128}\rfloor+1.
$$
Use any of the following [candidate hit counts](list-relation-degrees.md).
In every row the theorem holds for **all $m$ members at once**.
The short proof supplies a transition of degree at most $j$.
The second proof gives the additional conclusion for the
rational span through degree $j$. The upper end of the
excluded interval in the theorem is still $2^{59}$.

| Rate | $t$ | $j$ | Upper bound $q_0$ on $q$ | $L_0=q_0-3+j$ | $b=\binom{j+2}2+j$ |
|---|---:|---:|---:|---:|---:|
| $1/2$ | 549453858 | 21 | 42 | 60 | 274 |
| $1/4$ | 278921216 | 25 | 76 | 98 | 376 |
| $1/8$ | 142606336 | 31 | 111 | 139 | 559 |
| $1/16$ | 71303168 | 63 | 239 | 299 | 2143 |

Here is a verification including the margins needed over the
prime field. The proof of the [rational height inequality](list-rational-height.md)
through (1) applies with general $n,k,t$ and $D=k-1$. In each
row $j=\lceil n/(4(t-k))\rceil-1$. For a degree $s$ from
$j+1$ through $2^{59}$ we have
$$
 \frac{n}{4s}+\frac{4s^2D+sn}{2^{126}}<t-D.
$$
The expression is convex, so only its two endpoints need
checking. These are strict rational comparisons, including
at degrees 32 and 64 where the margin before the diagonal
loss is exactly one. Since $m\ge 2^{126}$ this proves the
required gap. Replacing 31 by $j$ in the composition proof
works since $2j$ and $j^2$ are below $2^{59}$.

For the second proof $q_0=1+\lfloor(n-t)/(t-k+1)\rfloor$.
The deletion budget becomes $jq_0+j$. We still have
$m-jq_0-j>(2q_0-1)(j+1)$, and the largest finite pole order
needed in differentiation is at most $(j+1)+(q_0-1)(j+2)<p$.
The projective systems have degrees at most
$\binom{L_0}j$ and $b(L_0+1)\binom{L_0}j$, respectively.
The latter numbers have bit lengths 67, 93, 120 and 238.
In particular the **binomial coefficient** in the degree
formula matters at sixteenth rate. Using $2^{299}$ there
would lose the field-size comparison.

Finally $m\le p/2^{128}+1$ implies
$$
 \binom m2\le p^2/2^{257}+p/2^{129}
 <p/2+p/2^{129},\qquad mn\le2^{158}.
$$
Adding even $2^{238}$ further exclusions costs less than $p$
in total. This suffices for both constructions, including
the choice that avoids all collisions and preserves all
misses in the original list.

**Transfer from arbitrary positive width.** Take $m$ vector
messages from an overflow. For each pair choose one nonzero
coefficient vector of the polynomial difference. For each
miss choose the nonzero difference from the received symbol.
A constant linear functional avoiding zero on all these
vectors exists by the same $\binom m2+mn<p$ estimate.
Applying it to every message and to the word keeps the
messages distinct and preserves every hit and miss.
Now use either scalar construction. Conversely any scalar
example embeds into every positive width by appending zeros.

Thus at each threshold existence of an overflow is equivalent
to existence of a scalar one of exactly $m$ members with the
stated rigidity. There is no assertion that the chosen hit
counts are safe.

## 6. Scope

Genericity above is a tool for choosing another list over the
original alphabet, even for patterns with very few independent
fillings. It is not a statement that all original fillings have
this rigidity. In particular nothing here bounds the number
of distinct evaluations of one active template.

The [arithmetic replay](../../../scripts/probes/probe_list_power_height.py)
checks the dimension, characteristic and specialization budgets.
The geometric arguments, including the two projective
degree bounds, are written proofs.
