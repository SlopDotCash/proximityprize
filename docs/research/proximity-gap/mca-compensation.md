# Replacing several challenges by changing one site

How much can the received pair be changed without losing the entire
advantage of a good example? If every message has a few degrees to
spare, a natural move is to give them all a common set of new zeros.
This can destroy the very discrepancy that made a challenge bad.
The useful fact is that a discrepancy easy to destroy also identifies
a pair of polynomial messages. One new observation can turn each
such pair into a different new bad challenge.

Use the BLS scalar field and write $n=256m=2^{30}$, $k=128m$,
$A=132m+g$ with $g=2451$ or $2452$, $J=A-k$,
$B=\lfloor p/2^{128}\rfloor$ and $M=B+1$. Suppose there is no
over-budget example at $A+1$ agreements in dimension $k$. Fix $M$
distinct bad labels $t_i$ at $A$ on one received pair, with designated
$A$-site witnesses $S_i$. The assumption is global, over all received
pairs. It is the optimality hypothesis of the
[three-sheet theorem](mca-three-sheets.md).

## What one spare degree buys

A realization with $s$ spare degrees means the **same labelled sets**
are genuine badness witnesses for some pair in dimension $k-s$.
If there is an unused grid site $x$, even $s=1$ is impossible.
Multiply both rows and every message by $X-x$. Any joint explanation
on the enlarged witness divides back since the old sites avoid $x$.

With the full grid in play we have the following alternative.
Call $x$ essential for label $i$ if $x\in S_i$ and deleting $x$
makes the two rows jointly interpolable on the remaining sites.
This is a property of the given smaller-dimensional realization.

**Theorem.** Every realization with the indicated spare degrees
has strictly more than the given number of distinct essential sites.

| Spare degrees $s$ | Lower bound exceeded | Small defect cutoff $c$ | Load cutoff $C$ |
|---:|---:|---:|---:|
| 133 | $m/4$ | 6 | 300 |
| 136 | $4m+4096$ | 6 | 300 |
| 140 | $8m$ | 6 | 300 |
| 150 | $18m$ | 6 | 300 |
| 200 | $45m$ | 7 | 300 |
| 256 | $65m$ | 7 | 300 |
| 600 | $102m$ | 7 | 300 |
| 2048 | $118m$ | 8 | 160 |
| 10000 | $122.5m$ | 9 | 0 |
| 30000 | $123.5m$ | 10 | 0 |

In particular a realization with 136 spare degrees forces the
locator-ratio field to have index one. Every such realization has
full syndrome rank in the sense below.

## 1. Which agreements can be lost?

Write $K=k-s$ and let $u,v$ be a smaller-dimensional realization.
If a pair of polynomials $F_i,V_i$ of degrees below $K$ agrees
jointly with $u,v$ on all but at most $s+1$ sites of $S_i$, it is
unique by $A-2(s+1)\ge K$. Let $C_i$ be its exact set of misses
inside $S_i$. It is nonempty. The original folded interpolant equals
$F_i+t_i V_i$ by the number of agreements. Leave $C_i$ undefined if
there is no such pair.

Let $P$ be an $s$-subset of the grid, with monic vanisher $R$.
Multiplying by $R$ gives folded hits on $S_i\cup P$. A joint
explanation in dimension $k$ on that union is **equivalent** to
a joint explanation in dimension $K$ on $S_i\setminus P$, by
division or multiplication by $R$. In particular, if the original
direction row is supported on a single site and the padding erases
it, nonjointness can disappear. If a further site $y\notin P$ is
allowed to change freely, we can still count
$(S_i\setminus\{y\})\cup P$. The only way nonjointness can be lost
on that set is for $C_i$ to exist and lie in $P\cup\{y\}$.

## 2. The replacement

Let $I$ be the set of all singleton defects, viewed as sites, and
$T=G\setminus I$. Suppose $|I|$ is at most the bound in one row of
the table. Among the $C_i\subseteq T$ of sizes two through $c$,
counted with label multiplicities, choose a site $y\in T$ belonging
to the largest number $D$ of them. Use any $y$ when there are none.
Choose $P$ uniformly among $s$-subsets of $T\setminus\{y\}$.

If $D\le C$, keep the multiplied pair everywhere. If $D>C$, replace
its value at $y$ by an arbitrary pair $(a,b)$ for the moment.
Each of the $D$ chosen defects gives a point
$$
                 (p_i,q_i)=(R(y)F_i(y),R(y)V_i(y)).
$$
These points are distinct. Before multiplication the difference
from the received pair at $y$ is nonzero and its direction gives
$t_i$ uniquely. Also $R(y)\ne0$.

Choose $b$ different from every $q_i$. For each point use the
new label $t_i'=(p_i-a)/(b-q_i)$. Avoid the at most $MD$ values of
$a$ giving an old label, and at most $D^2$ giving pair collisions.
Equal slopes with distinct intercepts cannot collide. This is
possible since $M+2M^2<p$.

The new message $R(F_i+t_i' V_i)$ hits $y$ and has joint agreements
on $(S_i\setminus C_i)\cup P$. When $|P\setminus S_i|\ge c$ this
last set alone has at least $A$ sites. They determine both polynomial
rows in dimension $k$. At $y$ their second row differs from $b$,
so the challenge is genuinely bad at $A+1$. The
[Lean replacement lemma](../../../ArkLib/Research/ProximityGap/Frontier/McaCompensation.lean)
proves this simultaneous choice and addition to any population whose
witnesses survive arbitrary reassignment at $y$.

## 3. Count actual losses

Let $N=n-1$ minus the indicated bound on $|I|$. It is a lower bound
on $N'=|T|-1$. Use the larger score to bound probabilities and set
$$
 \alpha=(132m+2452)/N,\quad \rho=s/N,\qquad
 a_0=M\alpha^s,\quad a_1=Ms\alpha^{s-1},\quad
 e=M\rho^c,\quad l=\rho+(N+1)\rho^2/2,\quad
 f=\binom{s}{c-1}\alpha^{s-c+1}.
$$

* Without changing $y$, an old witness needs one new hit. With the
  change it suffices to get two. The expected numbers failing these
  requirements are at most $a_0$ and $a_1$ respectively. In the
  second case some $s-1$ draws must all be in the mask, and there
  are $s$ choices for their positions.
* No singleton defect can be erased. Defects larger than $c$ require
  at least $c$ specified draws as a subset of $P$, costing at most
  $e$ labels in expectation.
* At most $D$ small defects contain $y$. They each need at least
  one prescribed site of $P$. At most $(N'+1)D/2$ small defects
  lie in $T$ by the maximum incidence count. Those avoiding $y$
  require at least two prescribed sites. The resulting bound
  $D(s/N'+(N'+1)(s/N')^2/2)$ is at most $Dl$.
* Every prospective replacement fails the sufficient hit condition
  with probability at most $f$ by the same draw argument.

For every row of the table the
[exact rational checks](../../../scripts/probes/probe_mca_compensation.py)
give
$$
         a_0+e+l C<1,\qquad a_1+e+(l+f)(C+1)<C+1.
$$
For $D\le C$ the expected loss is below one. Otherwise $l+f<1$
and the expected old losses plus failed replacements are below $D$.
In either case a choice gives at least $M$ labels at score $A+1$.
This contradicts safety and proves the table.

## 4. What this says about the original masks

For $s=136$, put $r=J+s$. Let $E_i$ be the monic complementary
locator on the full grid, $Z=X^n-1$, and define
$$
 H_v(E)=\left(\sum_{x\in G}\frac{v(x)E(x)x^a}{Z'(x)}\right)_{0\le a<r}.
$$
For each $i$ we have $H_u(E_i)=-t_i H_v(E_i)$ and $H_v(E_i)\ne0$.
Indeed $E_i/Z'$ on $S_i$ gives the usual dual interpolation weights,
by factoring $Z$. Folded agreement and genuine badness give the
two assertions. At a singleton defect $x$ subtract the interpolating
second row $V_i$. This gives $H_v(E_i)$ equal to a nonzero multiple
of $(1,x,\ldots,x^{r-1})$. There are more than $4m+4096>r$ such
sites by the table. The image therefore has full rank $r$.
If the span of the $E_i$ had dimension $r$, the operator
$-H_u H_v^{-1}$ would have $M$ distinct eigenvalues in dimension
$r$. Hence
$$
                  \dim_{\mathbb F_p}\langle E_i\rangle\ge r+1.
$$
The degrees $n-A<128m$ show that this lower bound persists over
$\overline{\mathbb F}_p(X^{128m})$ in the
[reciprocal rank test](mca-reciprocal.md).

For the field claim use the [three-sheet theorem](mca-three-sheets.md).
If the index exceeds one, a nonidentity projectivity preserves the grid
and each mask. Indeed the union is the full grid, and the varying fibers
are complete, leaving only common points outside them. Projective
substitution acts on the full compatible space of pairs in dimension
$K$, by multiplying both substituted rows by the $(K-1)$st power
of the denominator, a unit everywhere on the grid.

For each label and possible deletion the condition of joint interpolation
after deletion defines a subspace. Choose a compatible realization avoiding
all such subspaces that are proper, and all the original joint subspaces.
This is possible by $M(n+1)<p$ and genuine realizability. Every essential
site for this choice is compulsory for its label on the entire compatible
space. Thus its projective image is also essential for that label.
Two distinct essential sites are impossible by uniqueness of the
explaining pair. A nonidentity projectivity fixes at most two sites,
contradicting the table. This proves index one.

## 5. Detecting spare degree without knowing the received pair

Here is a test on the labelled masks alone. Work on their union $D$.
In this section write $Z=Z_D$, $b=|D|-A$ and $E_i=Z_{D\setminus S_i}$.
Let $p_1$ count sites used by exactly one mask. Take a minimal polynomial
basis of the kernel of the two-row matrix with columns
$E_i(1,t_i)^\top$. Write $z_\nu$ for the basis vectors, $d_\nu$ for
their degrees and $w$ for the dimension of the constant span of the
columns. Then
$$
 \#\{\nu:d_\nu>0\}=w-2,\qquad
 \sum_\nu d_\nu=2b-p_1,\qquad d_\nu\le A.                         \tag{1}
$$
One can choose a basis of minimum degree sum because the kernel is
free over the polynomial ring in one variable. Its leading coefficient
vectors are independent. Otherwise eliminate the leading term of a
maximal-degree participating vector by the indicated combination of
shifts of the others. Thus the degree of a combination is the maximum
of the individual degrees including the polynomial multipliers.

The image on column coefficients of degree below $j$ has dimension
$$
                   Mj-\sum_\nu(j-d_\nu)_+ .
$$
For $j=1$ this counts the constant relations. At $j=A$ evaluation on
$D$ is an isomorphism on the containing space of polynomial pairs of
degrees below $A+b$. The column for label $i$ can take arbitrary scalar
values on $S_i$ in its direction. Thus the image dimension is
$2|D|-p_1$. Each subsequent step adds at least two dimensions by the
leading terms of two columns of different labels, and at most two by
the image formula and kernel rank $M-2$. This proves (1).

For $0\le j<A$ consider compatible pairs with folded interpolants
$q_i$ of degrees below $A-j$. Modulo global pairs in this dimension
their space has dimension
$$
                  p_1+\sum_\nu(d_\nu-j)_+.                       \tag{2}
$$
Indeed the equations are dual to the image just computed, using
evaluation weighted by $1/Z'$ and the usual $j$ moment tests on
each mask. Subtract the $2(A-j)$ dimensions of global pairs.

There is an explicit splitting. Send a compatible pair to
$$
           \left(\frac{\sum_i z_{\nu i}E_i q_i}{Z}\right)_\nu .
$$
Each numerator vanishes on $D$ by the kernel relation. The resulting
polynomials have degrees below $d_\nu-j$, with a nonpositive bound
meaning zero. Vanishing of all entries puts $(E_i q_i)_i$ in the
rational row span. Cancelling $E_i$ gives $q_i=F+t_i V$ where two
distinct labels show $F,V$ are polynomials of degrees below $A-j$.
After subtracting them, the remaining received pair is zero on
multiply used sites and has just one free discrepancy direction at
each singly used site. These are $p_1$ independent freedoms modulo
global pairs, since a global pair giving all zero interpolants is
zero. By (2) the splitting is onto.

Multiplication by a polynomial of degree at most $j'-j$ commutes with
this splitting from gap $j'$ to gap $j$ for $j'\ge j$. In particular
one unit in summand $\nu$ at gap $d_\nu-1$ generates the entire
summand at every smaller gap. Consequently:

* The number $h$ of indices $d_\nu>J$ satisfies
  $w+hJ\le 2b-p_1+2$, so $h\le61$. The original folded messages are
  affine in the label plus polynomial multiples of these $h$ families.
  Singleton discrepancies do not contribute messages.
* If there is **no** index $J<d_\nu\le J+s$, the original realization
  is generated, modulo global pairs, by multiples of realizations at
  gap $J+s$. Indeed products of polynomials of degrees below
  $d_\nu-J-s$ with polynomials of degrees at most $s$ span degree
  below $d_\nu-J$. The singleton freedoms persist too. For each label
  some higher-gap realization must therefore be nonjoint, since
  multiplying a joint realization back preserves jointness. Avoid all
  $M<p$ proper joint subspaces simultaneously. This gives exactly
  the smaller-dimensional realization of the table.
* An unused site forces an index $J+1$. For a nontrivial locator
  field index, an index in $[J+1,J+133]$ is compulsory by the same
  fixed-point argument using the first row. If there is no index in
  $[J+1,J+136]$, the field has index one and $h\le60$. Indeed the
  union is the full grid, $w\ge J+137$ by the syndrome calculation,
  and $2(n-A)+2-61J<J+136$.

The last alternative still permits a full grid with many essential
sites. The other alternative permits generators with only a constant
multiplier. These are substantive gaps in a proof by adding common
agreements. The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/McaCompensation.lean)
checks the replacement construction against the MCA predicate, field
room and abstract averaging. The [verifier](../../../scripts/probes/probe_mca_compensation.py)
checks the rational comparisons and small examples. The sampling,
syndrome, projectivity and splitting arguments are written proofs.
