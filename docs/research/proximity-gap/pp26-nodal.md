# Actual supports exclude low-degree nodal message models

The [general locator quotient](pp26-maximal-support.md) gives the same
exclusion without the nodal condition. This note proves it directly by
a matching argument and exhibits the resulting obstruction on node sets.

At the BLS half-rate predecessor, the old balanced nodal model has
locator degree 70 and is excluded by the new locator-fibre degree bound.
Simply replacing it by degree 71 does not repair it. The actual marked
supports exclude a larger family: when the two spaces have the same
rational parameter and the message space is a complete nodal series as
specified below, every over-budget list with dimension sum 133 has

\[
                         d_V\ge s+7.                         \tag{1}
\]

At the balanced split \((r,s)=(66,67)\), this forces **locator degree
at least 74**, not merely 71. No nodal presentation of the locator space
is assumed. In particular locator series with four, five, or six nodes
and dimension 68 cannot repair the two-node message example.

This is a **written mathematical theorem**, with a standalone exact
regression probe. It uses the actual support relation between each
message and its complementary locator. It neither classifies all small
mixed products nor improves an unrestricted first-failure endpoint.
This argument uses both the common parameter and the complete nodal
message hypothesis.

## Parameters and precise scope

Put
\[
\begin{split}
 n&=2^{30},&D&=2^{29}-1,&A&=549453955,\\
 e&=n-A=524287869,&g&=A-D=12583044,\\
 B&=154095187621958656428822154526901524485
   =\lfloor p_{\rm BLS}/2^{128}\rfloor.
\end{split}
\]
Work over a field of characteristic zero or characteristic greater
than \(n\), on any injective grid of length \(n\). Let \(M\) distinct
messages of degree at most \(D\) have at least \(A\) agreements each
with one word. Choose **any** \(A\) marked agreements per message.
Translate by one message, let \(U\) be the span of the translated
messages and \(V\) the span of their monic complementary locators, and
put \(r=\dim U\), \(s+1=\dim V\).

Suppose \(r+s=133\). The [degree-resolved contraction](pp26-sandwich.md) gives \(61\le r\le72\)
for an over-budget list. A [subsequent argument](pp26-curvature.md)
excludes the first split. The calculations here retain it as a check. Extend constants to an
algebraic closure. The additional model hypotheses are:

* Both normalized series use the **same** rational parameter
  \(t=a/b\) of height \(h\), with coprime homogeneous forms \(a,b\).
* For disjoint node pairs \((\alpha_j,\beta_j)\), \(1\le j\le c\),
  and nonzero weights \(\lambda_j\), the normalized message series is
  exactly
  \[
  E=\{f\in K[T]_{\le d}: f(\alpha_j)=\lambda_jf(\beta_j)
                                   \text{ for every }j\}.
  \]
  Here \(c\ge2\), \(d\ge2c+1\), and therefore
  \(r=d+1-c\), or \(d=r+c-1\), with \(2\le c\le r-2\).
* The normalized locator series is base-point-free of degree \(d_V\)
  in this parameter. It need not be a complete nodal series.

Thus, in homogeneous notation, \(U=H E(a,b)\) and
\(V=G\mathcal H(a,b)\). There is **no coprimality assumption on
\(H,G\)**. Homogenizing the message space to degree \(D\) gives
\(\deg H=D-dh\); the locator factor has degree \(e-d_Vh\).
In particular \(dh\le D\), \(d_Vh\le e\), and
\[
             h\le\lfloor e/s\rfloor<g,\qquad 2h<A.          \tag{2}
\]
The assertions about \(H\) include a possible homogeneous factor at
infinity; the number of its finite grid zeros is at most its degree.
Changing the parameter chart to avoid the finite set of nodes and grid
images only changes the nonzero nodal weights.

The complete nodal series is base-point-free: interpolation on the
\(2c\) endpoints handles these points, while its conductor
\(C(T)=\prod_j(T-\alpha_j)(T-\beta_j)\) handles all other points,
including infinity after homogenization. The members \(C,TC\) show
that its ratio field is \(K(T)\). These facts justify the degree and
parameter terminology; an arbitrary codimension-\(c\) subspace is not
being identified with this model.

For positive finite interleaving width, first pack the rows with powers
of a transcendental. Hits, distinctness and locator dimension survive.
At dimension sum 133 the prior sum-132 exclusion prevents a decrease
in message dimension in an over-budget list. The theorem applies when
this packed scalar message series satisfies the stated nodal hypotheses.

## A matching lemma for a nodal evaluation code

Let \(Q\) be a set of \(N\ge d+2\) distinct parameter points, and
restrict the degree-\(d\) complete nodal space to \(Q\). For a pair
\(u,v\in Q\), let \(\delta_{uv}\) be the rank lost on deleting its
two coordinates. Single deletions lose no rank. If \(N>d+2\), every
\(\delta_{uv}=0\), by the root bound.

If \(N=d+2\), then \(\delta_{uv}\le1\). If **at least one nodal
pair is not wholly contained in \(Q\)**, the edges with
\(\delta_{uv}=1\) form a matching. Consequently
\[
 \sum_{u<v}\binom{\delta_{uv}+1}{2}\le\lfloor(d+2)/2\rfloor. \tag{3}
\]

Here is a direct proof covering the endpoint exceptions. Put
\(P(T)=\prod_{x\in Q}(T-x)\). The only possible polynomial supported
on \(\{u,v\}\) is a multiple of
\(P(T)/((T-u)(T-v))\). Fix a nodal equation
\(f(\alpha)=\lambda f(\beta)\) with an endpoint outside \(Q\).

If both endpoints are outside, the edge must satisfy
\[
 P(\alpha)(\beta-u)(\beta-v)
   =\lambda P(\beta)(\alpha-u)(\alpha-v).                    \tag{4}
\]
For fixed \(u\), this is a nonzero linear equation in \(v\), with
at most one solution. It cannot be identically zero: its two constant
multipliers are nonzero and \(\alpha\ne\beta\).

If just \(\alpha\in Q\), every edge must contain \(\alpha\).
For the other endpoint \(v\), the equation is
\[
 P'(\alpha)(\beta-\alpha)(\beta-v)
       =\lambda P(\beta)(\alpha-v).                         \tag{5}
\]
Again it is a nonzero linear equation, so there is at most one edge.
Exchange the endpoints for the other case. Further nodal equations
can only remove edges. This proves (3).

The missing-endpoint qualification cannot be dropped. With degree
seven, node pairs \((0,1),(2,3)\), and \(Q=\{0,\ldots,8\}\)
over \(\mathbb F_{101}\), the graph has ten edges, not at most four.
The verifier retains this negative control.

## Active fibres and the two populations

Fix a target label \(i\), with marked set \(T_i\). Group the nonzero
evaluation vectors of \(U\) on \(T_i\) by their parameter value.
Let \(Q_i\) be this set of active parameter values, and \(N_i=|Q_i|\).
Each group contains at most \(h\) sites. At most \(D-dh\) sites of
\(T_i\) can be common zeros of \(U\). Hence
\[
       N_i h\ge A-(D-dh)=g+dh,\qquad N_i\ge d+2.             \tag{6}
\]
This estimate uses the **full common factor** of the message space.
It remains valid when it shares grid roots with the common locator
factor. Inside each active group the evaluations are nonzero scalar
multiples of the evaluation of \(E\) at its parameter point.

Call a label good if at least one nodal pair is not contained in
\(Q_i\), and bad otherwise. For a good target, the matching lemma
bounds the quadratic rank loss by (3).

The bad labels have a different, stronger constraint. If there are
any, then for every \(\alpha_j\) choose a grid site above it where
\(H\) and \(G\) are nonzero. Such a site exists because this node is
active for a bad label. Every bad label has nonzero normalized locator
at \(\alpha_j\). It therefore marks this same site: its whole
complementary locator is nonzero there. Its normalized message value
at \(\alpha_j\) is consequently fixed by the received word.

These \(c\) evaluations are independent on \(E\). Indeed arbitrary
values at the \(c\) first endpoints, with the corresponding weighted
values at the other endpoints, interpolate in degree \(2c-1\le d\).
The bad message population thus lies in an affine subspace of dimension
at most \(r-c\). Its locator affine dimension is at most \(s\).
Its dimension sum is at most \(133-c\le131\).

The degree-resolved estimates give the uniform ceiling
\[
 M_{\rm bad}\le C_{131}:=
 70318723702074556949746338049951409775.                      \tag{7}
\]
For clarity, the verifier checks this for **every sum at most 131**,
not merely sum exactly 131. If the elementary binomial bound exceeds
\(C_{131}\), it checks the parameter-height hypotheses, both
small-degree plane bounds and the high-degree contraction bound from
[pp26-sandwich.md](pp26-sandwich.md). There are 25 such cases.
All smaller elementary bounds need no geometric case split.

## Quadratic separation counts the good labels

Give label \(i\) the three-dimensional space
\[
                 P_i=L_i\langle a^2,ab,b^2\rangle.
\]
By (2) it has dimension three after grid evaluation. The common ambient
space has dimension at most \(d_V+3\).

We use the products-indexed-by-bases lemma from the locator-fibre
argument. If rank-\(r\) evaluation vectors are grouped by parameter
value, single deletions preserve rank, and \(\delta_{uv}\) are the
pair-deletion drops, then products indexed by their bases span at least
\[
             \binom{r+2}{2}-\sum_{u<v}\binom{\delta_{uv}+1}{2}
\]
dimensions of ternary degree-\(r\) forms. The group forms here are
evaluations of a binary quadratic; every three distinct ones are
independent. A short proof is included below.

A basis of evaluations on \(T_i\) separates \(f_i\) from every
other message. The product of its coordinate functions therefore
vanishes on every other \(P_j\): at some basis site the other message
differs from \(f_i\), forcing its locator to vanish. On \(P_i\) it
is the corresponding nonzero basis product of quadratic evaluations.
This only uses an actual disagreement to force an unmarked site; it
never identifies all unmarked sites with actual errors.

The resulting subspaces in the simultaneous restriction map have
disjoint label components. Summing only over good labels gives
\[
 M_{\rm good}\left[\binom{r+2}{2}-\lfloor(d+2)/2\rfloor\right]
                       \le\binom{r+d_V+2}{r}.               \tag{8}
\]
Combining (7) and (8), every list with the nodal model satisfies
\[
 \boxed{M\le C_{131}+
 \left\lfloor\frac{\binom{r+d_V+2}{r}}
 {\binom{r+2}{2}-\lfloor(r+c+1)/2\rfloor}\right\rfloor.}     \tag{9}
\]
It is legitimate to use the full \(U\) for good-label separation and
the smaller affine span for the bad sublist; the two counts are added
only after each is proved separately.

For \(61\le r\le72\), \(s=133-r\), \(2\le c\le r-2\), and
\(d_V\le s+6\), the largest right side of (9) is
\[
 145264916239357839771286638749093859122
 =B-8830271382600816657535515777807665363<B.
\]
This proves (1). At \((r,s,c)=(66,67,2)\) and \(d_V\le73\),
the denominator is 2244 and the ceiling is
\[
 132954192919039699679657939670703290540
 =B-21140994702918956749164214856198233945.
\]

Some end splits allow a stronger exclusion. The table gives the largest
excluded locator degree from (9); smaller degrees are included.

| \(r\) | \(s\) | Two message nodes | Every \(2\le c\le r-2\) |
|---:|---:|---:|---:|
|61|72|80|79|
|62|71|78|78|
|63|70|77|77|
|64|69|75|75|
|65|68|74|74|
|66|67|73|73|
|67|66|72|72|
|68|65|71|71|
|69|64|70|70|
|70|63|69|69|
|71|62|68|68|
|72|61|67|67|

### The basis-product lemma used in (8)

For binary group forms, the basis products span at least
\(r+1-\sum_a\delta_a\), where \(\delta_a\) is the drop on deleting
one group. Contract a generic vector from a group with positive drop;
its drop decreases by one and the others do not change. If no drop is
positive, contract any nonzero group and add a basis avoiding it, whose
product is nonzero modulo its group form. This proves the binary bound
by induction, starting at rank zero.

For ternary forms assume all single drops are zero. Contract a generic
vector from group \(a\). Single drops stay zero. Pair drops away from
\(a\) do not change; a positive \(\delta_{ab}\) decreases by one.
Thus the triangular loss sum decreases by \(\sum_b\delta_{ab}\).
Modulo the form for \(a\), bases avoiding \(a\) supply at least
\(r+1-\sum_b\delta_{ab}\) dimensions by the binary bound. Add this
to the contracted contribution multiplied by that form. The result is
\(\binom{r+2}{2}\) minus the original triangular loss sum.
Generic contractions avoid finitely many proper subspaces. A quotient
basis lifts to an original basis after adding some element of the
contracted group, which justifies the product inclusion at each step.

## Degree profiles and the next abstract example

The new locator-fibre theorem gives \(d_V\ge s+4\) for every over-budget
list at sum 133, without the nodal hypotheses. Combining it with the
[hyperplane product bound](pp26-castelnuovo.md) changes the balanced
necessary profile to
\[
 \dim U^q\ge67q-1,\qquad\dim V^q\ge71q-3\quad(q\ge1).
\]
The independent generic three-dimensional shortenings have degrees at
least four and six; the locator plane has full self-product rank through
order five. These are generic statements, not claims about every fixed
specialization, and do not imply a universal mixed-product rank nine.

Under the nodal hypotheses proved here the balanced locator degree is
at least 74. Its all-order lower profile improves further to
\[
                      \dim V^q\ge74q-6\quad(q\ge1),
\]
and its generic plane shortening has degree at least nine. The latter
has full self-products through order eight. This is a consequence of
(9), not a new assumption used to obtain it.

There is still an abstract degree-74 polynomial-space example. Over BLS
choose a nontrivial cube root \(\omega\), and take seven disjoint pairs
\((j,\omega j)\), \(1\le j\le7\). Let
\[
 U=E_{67}(\text{first two pairs}),\qquad
 V=E_{74}(\text{all seven pairs}).
\]
Their dimensions are 66 and 68. Both normalized GCDs are 1 because they
contain 1. Each contains its conductor and the conductor times \(T\),
so each has its own parameter \(T\), of height one, and exact degrees
67 and 74. The conductor product argument gives
\(\dim U^q=67q-1\) and \(\dim V^q=74q-6\) for all \(q\ge1\).

Every pair is identified by \(T^3\); multiplication by it has growth
exactly three on \(V\). No rational pencil has growth at most two.
Indeed a chain of length \(\lfloor67/2\rfloor=33\) would force its
height to be at most \(\lfloor74/33\rfloor=2\). At height \(h\le2\)
the intersection calculation gives growth \(h+v\), where \(v\) is
the number of node pairs not identified. This follows by writing an
intersection member as \(abQ\) and imposing the two endpoint equations
on \(aQ,bQ\); evaluation at all 14 endpoints is surjective here.
A height-one map identifies no pair. For height two, identification of
the first three pairs would force all coefficient minors to vanish:
the three rows \((1,(1+\omega)j,\omega j^2)\), \(j=1,2,3\), are
independent. A constant map is excluded. Thus the growth-two obstruction
is satisfied, including after extending constants.

This is **not an actual list extremizer**. Without pullback and common
factors its locators have degree 74 rather than \(e\). For a hypothetical
common height \(h=7000000\), the full message and locator common-factor
degrees would have to be 67,870,911 and 6,287,869. These satisfy the degree
caps and \(h<g\le2h\); the cubic pencil has height \(3h\ge g\), so the
low-height plane exclusion does not immediately apply. Common factors
may be disjoint or overlap; (9) allowed both. However no grid, squarefree
split marked locators, received word, or shared remainder map
\(L_i\mapsto f_iL_i\) has been supplied. In particular a monomial
pullback does not automatically have full fibres over the BLS field.
The example survives some algebraic tests, not all list hypotheses.

## Verification and boundary of the result

Run

```sh
python3 -B scripts/probes/probe_pp26_nodal.py
```

The standalone probe checks all 762 production nodal parameter cases,
all sub-dimension comparisons in (7), the displayed degree cutoffs and
both sides of the balanced cutoff. It tests 180 weighted nodal evaluation
codes over two primes, including missing-one-endpoint cases and the
all-nodes-present negative control. Direct coefficient ranks of ternary
basis products are checked in three cases. A further evaluation point
kills every pair-deletion kernel in all 180 controls. It also checks the
degree-74 example's dimensions, unit GCDs, quadratic-map obstruction and
exact cubic-pencil rank over BLS. No floating point or unverified
characteristic extrapolation is used.

The [locator-fibre probe](../../../scripts/probes/probe_locator_fibres.py)
also passes unchanged. Reviewing its
basis contraction, complete-fibre packing, padding of unmarked
agreements, hypergeometric bound and arbitrary-pencil repair found no
flaw. The universal claims in that argument and in this note remain
**written mathematics**. The finite regressions are **exact computational
evidence**. There is no new Lean file, axiom, admission, or claim of an
end-to-end kernel proof.

The precise new gain is exclusion of every complete nodal message model
in the stated range with a common locator parameter and \(d_V\le s+6\),
with the stronger endpoint entries tabulated above. Unrelated parameters,
other singularity types, incomplete nodal subspaces, larger locator
degrees, dimension sums above 133, and the unrestricted predecessor are
still open. The matching argument deliberately does not assert that all
small mixed-rank spaces have the nodal form.
