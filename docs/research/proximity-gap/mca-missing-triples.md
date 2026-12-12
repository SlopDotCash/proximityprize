# Why a cubic appears in the half-rate MCA problem

## A proposed explanation

At the last error count before half the redundancy, the sharp example on an
unrestricted grid looks like a trick with powers of $X$. I want to test a
different explanation. A bad challenge picks a nearby polynomial. If many
challenges pick polynomials on one affine line, the two received rows have a
joint explanation almost everywhere. Their remaining discrepancies have to
cancel one challenge at a time. These cancellations partition the exceptional
sites. Two such explanations must agree outside both exceptional sets.
After removing those common zeros, how many degrees of freedom can remain?

The answer here is **three degrees in the polynomial variable**. The same
integer appears as the number of sites one challenge must cancel. This
explains why the example works without ever guessing a power map. The
cubic is the function that reads the cancelling challenge from a site.

My initial conjecture was that every example at this boundary decomposes
this way. This note proves the conclusion when the error incidence graph
is disconnected, or even when one pair of errors overlaps sufficiently.
The connected case needs a new idea. The graph has a strong constraint
there too, but the degree count alone does not dispose of it.

The [sharp example](cubic-apolar-sharpness.md) starts with the cubic.
The [reconstruction argument](mca-small-sample.md) starts with a pair of
overlapping supports and estimates how many more are needed to recover
the line. Both are ingredients here. The additional step is to count
**all** incidences from the affine family on the selected union, then
compare two recovered families on the original grid. This gives an
inverse result for an entire class of configurations. I have not found
this deduction in the repository. That observation does not establish
priority in the literature.

## Setting and the exact claim

Let $\ell\ge24$, $L=\ell+1$, $e=3\ell$, $n=4(e+1)$ and $k=n/2$.
Take any $n$ distinct field elements and two received rows $u,v$.
Suppose the number $M$ of bad finite challenges at $e$ errors is
$3L-1$ or $3L$. A challenge $t$ is bad if $u+tv$ agrees with a
polynomial of degree below $k$ on at least $n-e$ sites on which the two
rows do not admit a simultaneous explanation. The polynomial $p_t$ is
unique by distance. Write $D_t$ for its actual error set.

We use the following written results from the [predecessor analysis](rate-half-apolar-predecessor.md)
and [the two facts about the locator](mca-apolar-reconstruction.md#two-facts-about-the-locator).

* $M\le 3L$, and every $D_t$ has size $e$ in the two cases under study.
* Each site in at least one $D_t$ occurs $\ell-1$ or $\ell$ times.
  At $M=3L$ it occurs exactly $\ell$ times.

These are global inputs. They hold for the complete family of bad labels.
Discarding a label without adjusting the load bounds would be unjustified.

Join two labels if their error sets intersect. For a pair write
$R=e-|D_i\cap D_j|$. Then the following implications hold.

1. If the graph is disconnected, or some pair has $R=3$, there are
   exactly three components. Each has $L$ labels, except that one has
   $L-1$ when $M=3L-1$. Each component occupies $e+3$ sites. In a
   full component its $L$ error sets are formed by omitting disjoint
   triples which partition those sites. A degree-three rational function
   sends every site in the two full components to the label omitting it.
   In particular a single error set is a union of $\ell$ full, unramified
   cubic fibers.
2. Otherwise every pair has $R>3$ and
   $$(R-3)(e-2R)\le 3R.$$
   At $M=3L$ the right side improves to zero. In that case, if $e$ is
   odd, no three points $(t,p_t)$ are collinear.

At $n=2^{30}$ one has $\ell=89\,478\,485$. The [cubic exclusion on the two
designated subgroups](cubic-apolar-sharpness.md#cubic-fibers-on-the-two-designated-subgroups)
therefore leaves only the connected case there. This is a structural
restriction at the predecessor. The two designated fields already have
larger budgets, so their numerical cutoffs do not move.

## The cost of leaving a line

Take two labels $i,j$ and put $U=D_i\cup D_j$. If $R=0$, then each
site of $D_i$ might still have nonzero discrepancy on the whole pencil.
However there cannot be two such labels with the same support. Their
syndromes span the line and both are supported on $D_i$. Equivalently
subtract the two mixed explanations on the common complement. The two
rows have a joint explanation there, in contradiction with badness since
every witness of size at least $n-e$ must be that complement.

Interpolate the two polynomial messages on the parameter line as $A+tB$,
and let $d$ be the number of labels whose message lies on this line.
Off $U$ both $A=u$ and $B=v$. At each point of $U$ the discrepancy
$A-u+t(B-v)$ is a nonzero affine function of $t$ and has at most one
zero. Thus every member of the class omits exactly $R$ sites of $U$,
and those omissions are disjoint. In particular
$$dR\le e+R.$$
Every member meets at least one of the original two sets, so lies in
their component if the pair intersects.

For an outsider $t$, the nonzero polynomial $p_t-A-tB$ has degree
at most $k-1$ and vanishes off $U\cup D_t$. Hence
$$|U\cup D_t|\ge n-k+1=2e+3,\qquad |D_t\cap U|\le R-3.$$
There is an outsider since $(M-1)R>e$ for $R\ge1$. This proves $R\ge3$
for all pairs.

Take a collection of $m$ labels containing the whole class and all
labels meeting $U$. The full graph always works, as does the component
of an intersecting pair. If every site of $U$ has load at least $b$,
counting incidences gives
$$
 b(e+R)\le de+(m-d)(R-3).
$$
Keeping the exact contribution $de$ matters. Multiply by $R$ and use
$dR\le e+R$ with the nonnegative coefficient $e+3-R$. This gives
$$
 (e+R)((b+1)R-e-3)\le mR(R-3). \tag{1}
$$
At full load $b=\ell$ the left side factors as $L(e+R)(R-3)$.
Taking $m=3L$ proves the second claim at saturation. With
$b=\ell-1$ and $m=3L-1$ the lost term is
$R(e+R)-R(R-3)=3LR$. This proves the other inequality. Three
collinear points would give $3R\le e+R$, hence $2R\le e$, impossible
when $R>3$, $2R\ge e$ and $e$ is odd.

## Why a small component has to be a block

If $R=3$ then every outsider is disjoint from $U$. The members of
the class pairwise intersect since $e>3$. Every site omitted by one
member occurs exactly $d-1$ times, so $d\ge\ell$. The omission bound
gives $d\le L$. This is one whole component.

Conversely suppose a component has $m\le2L$ labels. Fix any label in
it. Its $e$ sites each occur at least $\ell-2$ more times. Thus some
other label has intersection at least $e(\ell-2)/(m-1)\ge e/3$.
For this pair $R\le2e/3$. Equation (1) now gives
$$
 L(R-3)(e-R)\le R(e+R).
$$
If $R\ge4$, then $R\le4(R-3)$, so $L(e-R)\le4(e+R)$ and $L\le20$,
a contradiction. Thus the component is a block.

Any disconnected graph here has a component of size at most $2L$.
After finding one block, at most $2L$ labels remain. Every other
component is therefore a block too. Since each size is $\ell$ or $L$
and the total is $3L-1$ or $3L$, there are exactly three blocks with
the asserted sizes. This argument also applies if a single pair with
$R=3$ starts the decomposition.

## Reading the challenge from its missing sites

Choose two full blocks $U_1,U_2$ with affine messages $A_i+tB_i$.
Both polynomial pairs explain the received rows off $U_1\cup U_2$.
Let $H$ be the monic vanisher there. It has degree
$n-2(e+3)=2e-2$. Thus
$$
 A_2-A_1=HP,\qquad B_1-B_2=HQ,\qquad
 \deg P,\deg Q\le(k-1)-(2e-2)=3.
$$
At $x\in U_1$, the second pair gives the received rows. The first
pair agrees at the unique cancelling label $t$ and cannot agree
identically there. Consequently $Q(x)\ne0$ and $P(x)=tQ(x)$.
The signs reverse together at $x\in U_2$, giving the same equation.
Each of the $2L$ distinct labels has three distinct preimages. The map
is nonconstant, so after cancellation its degree is at least three
by the root bound and at most three by construction. Every displayed
triple is its complete fiber with simple roots. Removing one triple
from a block proves the claim about a single locator.


## Turning the correspondence around

The preceding argument treats a challenge as the input and the error sites
as the output. Can we put a site in and get a challenge out? At saturation
there is a literal reversal. Write $H_x=\{t:x\in D_t\}$ for the neighborhood
of an active site. Now take $M=3L$ and $\ell$ odd. There are $9L$ active sites
and each $H_x$ has size $\ell$.

**Claim.** In a connected example, every neighborhood occurs at most three
times. If at least two neighborhoods occur three times, all such triples
of sites are complete fibers of one rational function of degree three.
For two different neighborhoods that each occur at least twice,
$$
                 |H_x\cap H_y| < \ell/2.
$$
In particular, repeating every column of a combinatorial design three
times is a very restrictive operation on the actual code.

### The cubic test polynomials

Work over the algebraic closure. Use the locator divisor $D$ of bidegree
$(\ell,3\ell)$, in parameter and site order, from the
[sharpness proof](cubic-apolar-sharpness.md#universal-upper-bound-and-equality).
The projection $q:D\to\mathbb P^1_x$ is finite flat of degree $\ell$.
The original syndrome section $W$ is a unit of
$\mathcal O_D(L,-3L)$. The relative dualizing sheaf for $q$ is
$\omega_q=\mathcal O_D(\ell-2,3\ell)$ by adjunction. For any binary
form $p$ of parameter degree $2\ell-1$, we have
$$
       W^{-1}p \in H^0(D,\omega_q\otimes q^*\mathcal O(3)).
$$
Indeed $2\ell-1-L=\ell-2$ and $3L=3\ell+3$.
Apply the relative duality trace, which evaluates a member of the
dual of $q_*\mathcal O_D$ at the constant function one. The result
$C_p$ is a cubic in the site variable. On the affine charts, for every
polynomial $p$ of degree below $2\ell$,
$$
               C_p(x)=\sum_{t\in H_x} w_{x,t}p(t),\qquad w_{x,t}\ne0.       \tag{2}
$$
Here the same weights work for all $p$. The marked fibers of $q$ are
reduced by the equality argument in the cited proof. Their algebras
are products of fields, and a generator of the dual module has nonzero
weight in every factor. This justifies the nonvanishing in (2), including
in positive characteristic. No assertion about the rank of the map
$p\mapsto C_p$ is needed. The degree three is the cost of reversing
the degree-one dependence on the challenge.

### What four sites force

Choose at least four distinct active sites. Let $U$ be the union of
their neighborhoods, $|U|=\ell+a\le 2\ell$. Let $T$ consist of all
active sites whose neighborhood is contained in $U$, and put $c=|T|$.
A site $y$ outside $T$ must satisfy
$$
                |U\cup H_y|>2\ell.
$$
Otherwise choose $t\in H_y\setminus U$ and take $p$ to be the monic
vanisher of $(U\cup H_y)\setminus\{t\}$. The cubic $C_p$ vanishes at
the four chosen sites but is nonzero at $y$ by (2). This also rules
out $a=0$ since in that case no outsider can exist, while each label
occurs at exactly $3\ell<9L$ sites.

For every $t\in U$ use $p$ vanishing simply on $U\setminus\{t\}$.
Its cubic is nonzero because a chosen neighborhood contains $t$.
It vanishes on every site of $T$ missing $t$. Thus there are at most
three such sites per label. Each outsider has at most $a-1$ labels in
$U$. Counting omissions and then incidences gives
$$
 ac\le 3(\ell+a),\qquad
 3\ell(\ell+a)\le c\ell+(9L-c)(a-1).
$$
Multiplying the second inequality by $a$ and applying the first gives
$$
                 (a-1)(\ell+1)(\ell-2a)\le0.                         \tag{3}
$$
If $a=1$, outsiders avoid $U$ completely, so the incidence graph
splits. There is an outsider because $c\le3L$. Connectivity of the
label graph and of the bipartite graph on the active sites and labels
are equivalent. Thus $a>\ell/2$ when $\ell$ is odd and the graph is
connected. Taking two sites of each of two repeated neighborhoods proves
the stated intersection bound.

### A pencil forced by repeated neighborhoods

For a site triple $A$ with identical neighborhood write $H_A$ for that
neighborhood and $Z_A$ for the monic cubic with roots $A$. Fix three
distinct such triples $A,B,C$. The preceding strict intersection bound
supplies a label
$$
                   t\in H_A\setminus(H_B\cup H_C).
$$
Take the monic vanisher of $(H_A\cup H_B)\setminus\{t\}$ normalized
to have value one at $t$. Call it $p_B$ and define $p_C$ similarly.
These have degrees at most $2\ell-1$. The cubic $C_{p_B}$ vanishes on
$B$ and has value $w_{x,t}\ne0$ at every $x\in A$. Hence
$C_{p_B}=bZ_B$ with $b\ne0$. Similarly $C_{p_C}=c'Z_C$ with $c'\ne0$.
Their difference vanishes on $A$, so
$$
                    bZ_B-c'Z_C=dZ_A .
$$
Here $d\ne0$ since $B,C$ are disjoint. Fixing $A,B$ and varying $C$
places every triple in the pencil through $Z_A,Z_B$. These two forms
are coprime. Their ratio has degree three and each displayed triple is
an entire simple fiber. The ratio itself is defined over the original
field because the two chosen triples are.

The proof makes no assumption that *some* neighborhood repeats. A
connected family with distinct neighborhoods evades this last test.


## One triple and one pair determine the whole correspondence

There is a stronger conclusion. At saturation, suppose three distinct
active sites $A$ have one common neighborhood $I$, and two further
sites $B$ have another common neighborhood $J\ne I$. Then **every**
active site lies in a complete three-point fiber of a single degree-three
rational function. Each $D_t$ is a union of complete such fibers.
This argument does not require connectivity or odd $\ell$.

The key is to differentiate before discarding the weights in (2).
The cubic power of $W$ and the first derivative of the trace leave a
*square*. Two choices of sign on three sites force an equality on two.
The equality is just enough to determine a cubic once we know two more
zeros.

### The trace detects the locator, including at unmarked points

Use homogeneous forms for global statements and affine coordinates for
derivatives at marked points. Write $F(T,X)$ for the locator equation,
$S(T)$ for the label vanisher and $K(X)$ for the active-site vanisher,
normalized so $W^3 K=S$ on $D$. Both vanishers have simple zeros.
For a degree-$\ell$ form $h(T)$, at any geometric site $y$,
$$
       C_{hp}(y)=0\ \text{for all forms }p\text{ of degree }\ell-1
       \quad\Longleftrightarrow\quad
       h\text{ is a scalar multiple of }F(T,y).                    \tag{4}
$$
Indeed restriction of the $\ell$ forms of a monomial basis of degree
$\ell-1$ is a basis on the length-$\ell$ fiber. The kernel and cokernel
vanish by the ideal sequence with kernel sheaf $\mathcal O(-1)$ on the
parameter line. Multiplication by $W^{-1}$ followed by duality pairs
these sections perfectly with sections of degree $\ell$ on the fiber.
Thus $h$ restricts to zero, which is the claimed divisibility. This
works also on nonreduced fibers.

For a marked neighborhood $I$ let $h_I(T)=\prod_{i\in I}(T-i)$.
Here and below we homogenize lower-degree tests to the required degree.
By (4), the common zeros of the cubics $C_{h_Ip}$ are precisely the sites
of that neighborhood. Indeed $F(t,y)=0$ for any $t\in I$ already makes
$y$ an active site, since all $3\ell$ roots at that label are accounted
for on the grid.

### The squared ratios

At a marked incidence $(t,x)$ both partial derivatives $F_T,F_X$ are
nonzero because both fibers are reduced. In the affine adjunction
trivialization the weights in (2) are
$$
                    w_{x,t}=\frac{1}{W(t,x)F_T(t,x)}.
$$
To check the convention, the dual generator on a polynomial quotient
in $T$ is the top-coefficient functional for a monic equation. Lagrange
interpolation gives weights reciprocal to the derivatives. For a
nonmonic equation the residue generator $dT/F$ introduces the inverse
leading coefficient, giving exactly the displayed weights. A common
constant from the choice of trivialization can be absorbed in the
trace. Locally each label is a function $t(X)$ along the curve. At
the incidence,
$$
         t'(x)=-F_X/F_T=W(t,x)^3 K'(x)/S'(t).                     \tag{5}
$$
The last equality follows by differentiating $W^3 K=S$ where $K=0$.

Write $F(T,x)=a_x h_I(T)$ for $x\in A$, with $a_x\ne0$.
For $t\in I$ let $p_t$ be the Lagrange polynomial of degree at most
$\ell-1$ on $I$ taking value one at $t$ and zero at every other node.
Since the test $h_I p_t$ vanishes on $I$,
$C_{h_I p_t}=b_t Z_A$ for some scalar $b_t$.
Differentiate the trace along the separate local branches at $x$.
All derivatives of the weights multiply zero. Among the remaining
terms only the branch through $t$ contributes. Thus
$$
 b_t Z_A'(x)= w_{x,t} h_I'(t)t'(x)
             =\frac{W(t,x)^2 K'(x)}{a_x S'(t)}.
$$
In particular $b_t\ne0$. The same derivative computation at a site
of any neighborhood, without assuming a triple, shows that some
$C_{h_I p}$ has a simple zero there. Substituting for $W^2$ gives
$$
          w_{x,t}^2=\frac{K'(x)}{a_x^3 Z_A'(x)}
                     \frac{1}{S'(t)b_t h_I'(t)^2}.              \tag{6}
$$
Consequently $(w_{x,t}/w_{x,s})^2$ is independent of $x\in A$
for any $s,t\in I$. No lifting of signs from a finite field is involved.

### From a second pair to a second triple

Let $U=I\cup J$. Every test vanishing on $U$ gives a cubic vanishing
at the five distinct sites of $A\cup B$, hence the zero cubic.
Interpolation on $|U|\le2\ell$ nodes therefore gives cubics $c_t$ with
$$
                    C_p=\sum_{t\in U}c_t\,p(t).                  \tag{7}
$$
For example take $c_t$ to be the cubic of the Lagrange test for $t$
on $U$. On each of the two classes these coefficients are the actual
weights extended by zero.

Fix $s\in I\setminus J$. For every $t\in I\setminus J$, (6) gives
at most two values of $c_t/c_s$ on $A$. Choose one attained twice.
Subtract that multiple of $c_s$ from $c_t$. The difference vanishes
at the two chosen sites and both sites of $B$. Hence all $c_t$ outside
$J$ are multiples of $Q=c_s$. Every $C_{h_Jp}$ is then a multiple of
$Q$. By (4) all roots of $Q$ are active sites with neighborhood $J$.
The derivative test above shows that each such root is simple.
The homogeneous cubic $Q$ therefore adds a third distinct site to
$B$, and we now denote this whole triple by $B$.

### Four roots determine the pencil

We have $c_s$ proportional to $Z_B$. Likewise a coefficient indexed by
$J\setminus I$ is proportional to $Z_A$. For each $t\in U$,
$c_t/Z_B$ has constant square on $A$, and $c_t/Z_A$ has constant
square on $B$, by (6) on the two triples, allowing zero coefficients.
Choose values $u,v$ attained at least twice in the respective triples.
Then $c_t-uZ_B-vZ_A$ has four distinct roots. It vanishes identically.
This places **every** $C_p$ in the same pencil by (7).

The fields of definition cause no difficulty. The two triples lie on
the original grid, so $G=Z_A/Z_B$ is defined there and has degree
three by coprimality. For any active $x$ with neighborhood $H_x$,
all the cubics $C_{h_{H_x}p}$ belong to the one-dimensional subspace
of the pencil vanishing at $x$. At least one has a simple zero there.
By (4) all points of the fiber of $G$ through $x$ have neighborhood
$H_x$. The derivative test at each rules out every multiple root.
Thus the whole fiber is on the grid, proving the claim.

In particular the named subgroup exclusion leaves, at saturation,
either no neighborhood occurring three times or just one such
neighborhood with every other neighborhood occurring once. It does
not say that all remaining neighborhoods must be different when there
is no triple.

## A failed conjecture about counting

I also tested whether overlap counts alone might force a block at the
production length. They do not. Even after imposing the large-union
condition from the reversed argument, the following abstract incidence
system exists at the actual integers. It has **no repeated neighborhoods**.

Put $m=3L=268\,435\,458$. Use $\mathbb Z/m$ for labels and three copies
of it for the $3m$ active sites. Independently for each copy $j$, choose
a set $A_j$ by independent inclusion of each residue with probability
$1/3$. At site $(j,y)$ put $H_{j,y}=y+A_j$. Require each $|A_j|=\ell$.
Then each label occurs at exactly $3\ell=e$ sites and every site has
exactly $\ell$ labels.

Before conditioning, any pair or triple of labels has expected union
of its error sets of size $5m/3$ or $19m/9$, respectively. Any four
distinct sites have expected union of neighborhoods of size $65m/81$.
In each calculation the relevant membership bits for a fixed output
position are distinct. One input bit affects at most four output positions.
By the [bounded differences inequality](https://www.cs.columbia.edu/~djhsu/coms4773-s24/lectures/mcdiarmid.pdf),
the probability of an absolute deviation at least $m/12$ is at most
$2\exp(-m/3456)$ for each test. There are fewer than
$m^2+m^3+(3m)^4$ tests. For a single $A_j$, the binomial mode is $L$,
and the probability of size $L-1$ divided by that of size $L$ is
$2L/(2L+1)$. Thus the joint cardinality condition has probability at
least $(2(m+1))^{-3}$. This exceeds the union bound for any failed
test, even replacing the exponential by $2^{-\lfloor m/3456\rfloor}$.

Consequently some outcome satisfies the cardinality conditions and
the following strict bounds.

* Every pair of error sets has union strictly between $3e/2$ and $2e$.
  The label graph is complete and $R>e/2$ for every pair.
* Every three error sets have union greater than $2e+3$, as required
  for the distance test with no three collinear messages.
* Every four neighborhoods have union greater than $2\ell$, so the
  four-site test leaves the design intact.

For the assertion about **no repeated neighborhoods**, also test every
pair of distinct sites. Their expected union is $5m/9$, so the same
deviation bound gives union greater than $\ell$. Include $(3m)^2$ extra
tests in the preceding union bound. This construction assigns incidence
only. It supplies neither a common syndrome line nor cubic test
polynomials. A contradiction for connected witnesses has to use more of
the simultaneous polynomial identities.

## Reproduction and proof status

Run `python3 scripts/probes/probe_mca_missing_triples.py`. The program
uses the existing nonsmooth 64-site example over the field with 73
elements. It recovers the 18 actual mixed words and checks both
directions of incidence, including all 540 reverse moments. In that
example $H_x=x^3(\mu_L\setminus\{1\})$. Its monic vanisher is
$(T^L-x^{3L})/(T-x^3)$. The functional assigning moments
$[j=\ell-1]-x^3[j=\ell]$ annihilates this polynomial times each of
$1,T,\ldots,T^{\ell-1}$, which explains the simple reverse weights.
Here $K(X)=S(X^3)$ and $W=1$ on the affine chart. The program also
checks the two derivative formulas (5) and (6) at all 270 incidences,
computing each $b_t$ from the coefficients of the Lagrange test.
The program separately verifies the probability comparisons for the
production-size countermodel using integers and exact fractions.

The [forward Lean file](../../../ArkLib/Research/ProximityGap/Frontier/McaMissingTriples.lean)
proves incidence and omission counts, the factored saturated bound, the
small component inequality and recovery of a common cubic ratio from
two polynomial pairs. The [reverse Lean file](../../../ArkLib/Research/ProximityGap/Frontier/McaReversedFibers.lean)
starts from (2). It proves the outsider and omission tests, the numerical
gap (3) and the ratio calculation for three classes. Its theorem
`two_triples_span` proves the four-root deduction from the two
constant-square conditions. The passage from
the MCA event to the load bounds, the component assembly, the geometric
duality giving (2), the derivative calculation, the assembly of the
cubic pencil and the probabilistic existence proof above are
written arguments. This leaves the original challenge open.
