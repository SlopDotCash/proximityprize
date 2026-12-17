# Local dependence ranks sharpen the locator shadow bound

**Written theorem, with a standalone exact verifier.** For a polynomial
space of codimension \(c\), dependencies supported on at most
\(\lfloor(d+1)/(c+1)\rfloor\) evaluation points span a space of dimension
at most \(c\). If evaluations have no common zero, this space has no
weight-one vectors. Its nullity distribution is bounded by that of one
parallel class of size \(c+1\). Starting the subsequent root-counting
process with this distribution gives the explicit bound (4) below.
It improves the ordinary hypergeometric locator count and applies in
arbitrary characteristic. The result concerns actual polynomial spaces,
not an assumed generic rank profile.

At the BLS half-rate predecessor, the resulting count for the contained
locator stratum at \((r,s,d)=(66,67,70)\) is
\[
 71342738223266661823905673774583155335,
\]
strictly less than half the budget
\(B=154095187621958656428822154526901524485\).
At the same message and locator dimensions, it brings contained strata
of locator codimension **7, 8 and 9** below budget where the ordinary
hypergeometric bound is above budget. A shared-shadow count also excludes
the fully compressed codimension-three case at combined dimension **134**.
This does **not** exclude all configurations of that dimension: the
codimension-one compression case and the noncompressed case remain.

There is no new Lean theorem in this note. The universal arguments below
are written mathematics; all numerical comparisons and finite-field
regressions are exact executable evidence. No unrestricted threshold,
characteristic-transfer assertion, or prize solution is claimed.

## 1. Polynomial hypotheses and the old count

Let \(K\) be any field, \(\Omega\subset K\) have \(N>d\) distinct
points, and
\[
 E\subset K[X]_{\le d},\qquad \dim E=m=d+1-c,\qquad 1\le c<d.
\]
Assume each evaluation on \(E\) at a point of \(\Omega\) is nonzero.
For \(T\subset\Omega\), write \(\rho(T)\) for its evaluation rank
and \(b(T)=|T|-\rho(T)\) for its nullity. Let \(A_t(E)\) be the
number of \(t\)-subsets on which some nonzero member of \(E\) vanishes.
All assertions also hold for binary forms on a finite projective grid:
over an infinite extension choose an affine chart avoiding that grid.
Extension of scalars preserves every rank used here.

Use the exact hypergeometric tail
\[
 Q(n,u,v,h)=\frac{1}{\binom nv}
   \sum_{j\ge h}\binom uj\binom{n-u}{v-j},                 \tag{1}
\]
with value one for \(h\le0\). Binomial coefficients outside their
natural ranges are zero. The ordinary root-counting bound is
\[
 A_t(E)\le\binom Nt Q(N,c,t,t-d+c).                       \tag{2}
\]
It allows \(c\) evaluation loops and therefore discards useful information.

Here is its precise sequential justification. After \(a\) points have
been exposed with nullity \(b\), suppose the vanishing kernel is nonzero.
Divide its elements by the \(a\) distinct linear factors. The residual
space has degree at most \(d-a\) and dimension \(m-a+b\). Its common
factor has degree at most
\[
 (d-a)-(m-a+b-1)=c-b.
\]
Consequently at most \(c-b\) remaining grid points give a dependent
next evaluation. The conditional dependence probability is at most
\((c-b)/(N-a)\). If the vanishing kernel becomes zero, the desired
event is permanently impossible; the argument never divides a zero
space by its putative common factor. Coupling the still-live process
to sampling \(c\) red points without replacement proves (2).

## 2. Small dependencies occupy one low-dimensional space

**Local dependence theorem.** If \((c+1)q\le d+1\), the span \(C_q\)
of all evaluation relations on \(E\) supported on at most \(q\)
points of \(\Omega\) has dimension at most \(c\). For every
\(|T|\le q\), its shortening to \(T\) is exactly the relation space
of the evaluations on \(T\).

**Proof.** Put
\[
 \nu:K^\Omega\longrightarrow(K[X]_{\le d})^*,\qquad
 z\longmapsto\sum_x z_x\operatorname{ev}_x.
\]
Every evaluation relation on \(E\) maps to \(E^\perp\), of dimension
\(c\). Vandermonde interpolation makes \(\nu\) injective on vectors
supported on any fixed set of at most \(d+1\) points. If \(C_q\)
had dimension greater than \(c\), choose \(c+1\) independent
small-support generators. Their union has at most \((c+1)q\le d+1\)
points, so their images under \(\nu\) are independent. This contradicts
\(\dim E^\perp=c\). Every generator is a relation, and every relation
on a set of size at most \(q\) is a generator. This proves the
shortening assertion. Nonzero evaluations imply \(C_q\) contains no
weight-one vector. \(\square\)

The cutoff is essential. On \(\mathbb F_5\), take
\(E=\langle1,X^2\rangle\), \(d=2,c=1\), and the entire five-point
grid. The two pairs \(\{1,4\}\) and \(\{2,3\}\) give independent
relations. Thus the span of relations of support two has dimension two,
although \(c=1\). Here \((c+1)q=4>d+1=3\). This is a retained
negative control, not a counterexample to the theorem.

**Loopless nullity theorem.** In any represented loopless matroid on
\(N\) elements of corank at most \(c\), the nullity of a uniformly
chosen \(q\)-subset is stochastically bounded above by
\[
 (J-1)_+,\qquad J\sim\operatorname{Hypergeometric}(N,c+1,q).       \tag{3}
\]

**Proof.** First take the actual corank \(c'\le c\). Choose a basis
and represent it by the standard coordinate vectors. Multiply coordinate
rows by distinct powers of an indeterminate and rescale each column by
its lowest occurring power. Specializing the indeterminate to zero
replaces every column by a nonzero multiple of one basis vector. The
basis remains a basis, while no subset rank increases: every identically
zero minor remains zero under this specialization. The resulting matroid
is a partition into \(N-c'\) nonempty parallel classes.

For two classes of sizes \(a,b\ge2\), replace their sizes by
\(a+b-1,1\). Condition on the sampled elements outside these classes
and on the total number \(j\) sampled inside. For \(j\ge2\), nullity
is larger when only one class is occupied. The number of such samples
is \(\binom aj+\binom bj\), which increases under this replacement by
discrete convexity of \(x\mapsto\binom xj\). At \(j=0,1\) nothing
changes. Repeatedly merging gives one class of size \(c'+1\) and all
other classes singletons. Enlarging this class to \(c+1\) only increases
nullity under the same subset coupling. This proves (3). \(\square\)

Apply this theorem to the represented quotient \(K^\Omega/C_q\).
It has corank at most \(c\) and no loops. Its nullities agree with those
of \(E\) on every subset of size at most \(q\). It is a device for
counting small dependencies; the original full evaluation matroid need
not have corank \(c\).

## 3. The improved hypergeometric theorem

Fix \(0\le t\le d\) and an integer
\[
 0\le q\le\min\{t,m-1,\lfloor(d+1)/(c+1)\rfloor\}.
\]
For \(j=0,\ldots,c+1\), put \(b_j=(j-1)_+\). Define
\[
 \Phi(N,d,c,t;q)=
 \sum_{j=0}^{c+1}
 \frac{\binom{c+1}j\binom{N-c-1}{q-j}}{\binom Nq}
 Q(N-q,c-b_j,t-q,t-d+c-b_j).                              \tag{4}
\]
Then, for every polynomial space satisfying Section 1,
\[
                 A_t(E)\le\binom Nt\Phi(N,d,c,t;q).       \tag{5}
\]

**Proof.** Expose a uniformly random \(q\)-subset first. Its vanishing
kernel is nonzero because \(q\le m-1\). Conditional on nullity \(b\),
the sequential common-root argument of Section 1 bounds the continuation
probability by
\(Q(N-q,c-b,t-q,t-d+c-b)\). This expression is nondecreasing in \(b\):
changing \(b\) to \(b+1\) turns one remaining red point into a success
already counted, so the final number of successes cannot decrease.
Use (3) for the initial nullity and average. \(\square\)

Formula (4) is never worse than (2). Couple the \(c+1\) distinguished
seed points as \(c\) red points and one extra point. The quantity
\((J-1)_+\) is at most the number of sampled red points. The continuation
function is increasing, and averaging with that latter initial law is
exactly the original hypergeometric tail. The verifier uses the largest
allowed \(q\); any allowed \(q\), or their minimum bound, is valid.
For \(c=0\) all \(t\le d\) are admissible and the probability is one.

## 4. Locator shadows and shared lattice capacity

Suppose \(\mathcal F\) is a family of distinct \(d\)-subsets of
\(\Omega\), each the root set of a member of \(E\), and
\[
 |S\setminus S'|\ge2\quad(S\ne S'\in\mathcal F).
\]
The \(d\) faces of size \(d-1\) of different members are disjoint.
Therefore the unconditional bound for this family is
\[
 |\mathcal F|\le
 \left\lfloor\frac{\binom N{d-1}}d
       \Phi(N,d,c,d-1;q)\right\rfloor.                   \tag{6}
\]
Monic normalization gives the same bound on monic squarefree locators.
The separation condition comes from \(h<g=A-D\) in the locator
application: sets differing by one fiber would give more than \(D\)
common agreements of distinct messages.

One can use every lower shadow. Let \(J(v,l)\) be the recursive packing
bound \(J(v,0)=J(v,1)=1\) and
\[
 J(v,l)=\left\lfloor\frac vl J(v-1,l-1)\right\rfloor
 \quad(l\ge2).
\]
Among members containing a fixed \(t\)-subset, their remaining
\(d-t\)-subsets have the same separation. Repeated incidence counting
gives
\[
 |\mathcal F|\le
 \frac{\binom Nt}{\binom dt}J(N-t,d-t)\Phi(N,d,c,t;q).     \tag{7}
\]
No lower shadow is assumed unique. In the tested production rows
\(c=3,\ldots,10\), minimizing all potentially useful shadows
\(d-c\le t\le d\) still selects \(t=d-1\). Their individual packing
bounds give no additional improvement there. This second counting
method is retained in the verifier.

There is a useful improvement when some locators are compressed by
dropping extra missed fibers that are actually hits. Put
\[
 T=\binom N{d-1},\quad U=T\Phi(N,d,c,d-1;q),\quad
 K_0=1+(d-1)(N-d+1).
\]
Let \(a\) count the locators whose original missed sets are contained
in the base universe and let \(b\) count the others in the same
fully compressed stratum. Each contained label spends \(d\) faces.
For a compressed missed set of size at most \(d-1\), choose a
\((d-1)\)-set containing it and all its \(d\)-set extensions. Their
union has exactly \(K_0\) distinct \((d-1)\)-faces. Counting faces
with multiplicity \(d(N-d+1)\) would be incorrect.

These face families are disjoint across *all* distinct labels by the
same common-agreement argument. Thus
\[
 da\le U,\quad da+K_0b\le T,
 \qquad a+b\le \frac Ud+\frac{T-U}{K_0}.                 \tag{8}
\]
Here \(K_0>d\), since \(N>d\ge2\). The subtraction of \(U\) keeps
track of the finite lattice capacity already spent by the contained
labels. It improves the separate-population sum \(U/d+T/K_0\).

## 5. BLS scope and exact new comparisons

Set
\[
 n=2^{30},\quad D=2^{29}-1,\quad A=549453955,\quad
 e=524287869,\quad g=12583044,
\]
and use the budget \(B\) stated above. The coding rate is \(1/2\).
For the predecessor configurations let \(r\) be message affine
dimension, \(s\) locator affine dimension and \(d=s+c\) the degree
of the base-point-free locator series. Its dimension is \(s+1\), so
its polynomial codimension is exactly \(c\). Removing the common
factor is essential to the no-loop premise.

In the fully compressed situation all message differences on the
marked hits of one target are supported on at most \(r+1\) full
fibers of a parameter of height \(h<g\). Together with the target's
\(d\) missed fibers, pad the universe to \(N=d+r+1\) distinct
parameter values. The locator series has no common zero even at the
added values. Formula (8) applies to every such configuration; it does
not assume that this compression exists in an arbitrary list.

The following are **floors of rational upper bounds**, hence also valid
integer list caps. Every split \(2\le r\le r+s-2\) is checked, not
just the displayed worst split.

| \(r+s\) | \(c\) | Worst \(r\) | Shared-shadow cap (8) |
|---:|---:|---:|---:|
| 133 | 3 | 66 | 72795540463247248403239582917286379496 |
| 133 | 6 | 66 | 126732001454048271963859744279535558412 |
| 134 | 3 | 67 | 143715105236066183112173696205836606222 |

All are below \(B\). The same test is **above** budget at
\((r+s,c)=(133,7)\) and \((135,3)\); these failures are retained.
For the contained, unpadded population at \((r,s)=(66,67)\), (6) gives:

| \(c\) | \(d\) | Seed \(q\) | Integer cap |
|---:|---:|---:|---:|
| 3 | 70 | 17 | 71342738223266661823905673774583155335 |
| 6 | 73 | 10 | 110273882949270408822896810396014593200 |
| 7 | 74 | 9 | 122025752202026181315858259613824355475 |
| 8 | 75 | 8 | 134174005632109898724449771718700343694 |
| 9 | 76 | 7 | 147009341119867060959202555002907047628 |
| 10 | 77 | 7 | 155165844171742058949370624348649930730 |

The ordinary hypergeometric version is above budget at \(c=7,8,9\),
while the improved bound is below. At \(c=10\) the improvement still
fails. Neither table implies \(d_V\ge s+10\) in a general list.

The counting theorems work over every field. Their coding application
uses the existing locator parameterization, which is stated in
characteristic zero or greater than \(n\), and so applies at the BLS
prime. Scalar packing extends it to every positive finite interleaving
width, with the dimension-preservation caveat of the sandwich proof.
There is no claim that dimensions unchanged by scalar packing can be
assumed without that argument. At larger prime budgets these absolute
caps remain upper bounds; \(B\) is the comparison budget used here.

## 6. Audit of the locator degree exclusion

The [degree-resolved sandwich](pp26-sandwich.md) at sum 133 leaves
\(61\le r\le72\). The additional exclusion of \(d_V=s+3\), now published in
[the locator-fibre proof](locator-fibres.md) at `60e3c97e`,
passes the following independent audit. It is a written proof, not an
end-to-end kernel result.

For a fixed target, evaluation vectors on its \(A>D\) marked hits
have rank \(r\). Every active parameter group is a whole \(h\)-site
fiber: activity means some other message differs there, hence its locator
contains that fiber. Squarefreeness excludes collisions with the common
factor or ramification. Removing one group preserves rank since \(h<g\).
The locator's quadratic multiples give degree-\(r\) basis products of
the forms \(\ell_t=(1,t,t^2)\); any three distinct forms are independent.
A basis product vanishes on every other label's quadratic-multiple space.
Thus their restriction spaces have total dimension at most
\(\binom{r+d+2}r=\binom{138}r\).

Write \(d_{ab}\) for the rank loss on removing groups \(a,b\). The
basis-product lower bound is
\[
 \binom{r+2}2-\sum_{a<b}\binom{d_{ab}+1}2.                \tag{9}
\]
The generic contraction step is valid over an infinite extension.
Choose a vector in group \(a\) outside the finitely many relevant
proper subspaces. The positive \(d_{ab}\) drop by one; other pair losses
are unchanged, and all single deletions still have full contracted rank.
Products after contraction, multiplied by \(\ell_a\), belong to the
original span by basis expansion. Modulo \(\ell_a\), the forms of all
other groups are pairwise nonproportional binary forms. The binary
bound is \(r+1-\sum_{b\ne a}d_{ab}\), proved by the same contraction:
a positive singleton loss drops by one; if all losses vanish, a basis
avoiding the chosen group gives one additional quotient dimension.
The changes in the quadratic term of (9) and in its loss sum give
exactly this binary remainder. This checks the induction, including
rank one and rank zero after contraction.

The support subspaces belonging to the edges of a forest are a direct
sum: a leaf component cannot cancel unless it is supported on one
fiber, which is impossible. Consequently Kruskal's maximum-weight forest
identity gives \(\sum_l q_l\le r\) for the graphic ranks of the graphs
\(d_{ab}\ge l\). If no edge has weight at least \(r-1\) and no
component has at least \(r\) vertices, their edge counts are bounded by
\[
 \binom{\min(q_l,r-2)+1}2+
 \binom{\max(q_l-r+2,0)+1}2.
\]
An independent exact dynamic program over nonincreasing \(q_l\) with
sum at most \(r\) gives (9) at least \(3r-6\) for every
\(61\le r\le72\). Every one satisfies
\[
                  B(3r-6)>\binom{138}r.
\]
The DP is a finite certificate for these twelve values, not a claimed
closed formula for arbitrary ranks.

In the exceptional graph cases, forest support gives either all of
\(U\) on at most \(r+1\) fibers, or a subspace of codimension one on
at most \(r\) fibers. The first uses (8). In the second, use
\(N=d+r\) for the stratum. Outside it the nonzero restrictions are
proportional, so they have the same compulsory set of \(t\ge1\)
outside missed fibers. Extra outside misses are actual hits and can
be dropped. Ordinary packing bounds that outside population by
\[
 \max\left(1,\max_{1\le t<d}\frac{\binom N{d-t-1}}{d-t}\right).
\]
Add this to (8). Both compression alternatives are below \(B\) for
all twelve splits at \(d=s+3\). For \(d\le s+2\), the existing plane
bound \(\binom{136}r/(r+1)\) is below \(B\) as well.
Thus the additional written degree exclusion is consistent with all
these checks; no counterexample was found.

There is a concrete obstruction to extrapolating it: at combined
dimension 134, the codimension-one compression bound remains **above**
\(B\), even with (4) and (8). Increasing quadratic multiplier degree
also requires new multi-group rank-loss estimates and corresponding
higher-dimensional compression cases. The fully compressed improvement
alone does not resolve either obstruction.

## 7. Combining the newly published degree and quotient bounds

The
[common-agreement quotient](common-agreement-quotient.md) leaves only
\((r,s,d_U,d_V)=(66,67,67,70),(67,66,68,69)\) at total intrinsic degree
137 and combined affine dimension 133. Both have \(d_V=s+3\), which
[the locator-fibre theorem](locator-fibres.md) excludes.
Consequently, combining the two written results gives the stronger
necessary condition
\[
 M>B,\quad r+s=133\quad\Longrightarrow\quad d_U+d_V\ge138.   \tag{10}
\]
For different ratio fields the published lower bound is already 187;
for equal fields, the quotient theorem excludes sums at most 136 and
its two sum-137 possibilities contradict the locator degree theorem.
This is a consequence for actual predecessor configurations, with the
same field, marking and scalar-packing scope as those results. It is
not an unrestricted dimension-134 theorem or a new safe error count.

The standalone probe independently recomputes the sum-137 numerical
surface and verifies the two cases. With the locator-degree exclusion
imposed, the next degree sum, 138, still leaves the five numerical
profiles
\[
 (63,70,64,74),\ (64,69,65,73),\ (65,68,66,72),\
 (66,67,67,71),\ (67,66,68,70).
\]
These are upper-bound survivors, not constructed lists. The new
hypergeometric count must not be applied to padded quotient locators
as if padding preserved the original coefficient space. Formula (8),
which separates original contained supports from padded supports, is
the valid way to account for that distinction.

## 8. Quarter-rate grade-block audit and reproduction

The [quarter-rate grade exclusion](pp26-sharp.md) uses
[the width refund](grade-refund-quarter.md) and
[the whole-interval comparison](priced-quarter.md). The two opposite
endpoint choices have the correct signs: the global lower bound grows
with grade, while using the upper grade endpoint shrinks the terminal
local support, giving a lower bound on the positively signed terminal
rank. The total cap also shrinks in the required direction because
\(d\le d_+\), \(d\le\lfloor(R-\gamma)/D\rfloor\), and
\(d\le\mu\le b\). No monotonicity of the entire signed expression
in grade is needed.

The excluded-power identity was independently checked in 6,600 integer
cases, including negative residual grades and empty intervals. The stated
reserve and the conversion of agreements to errors are correct. The independent controls here test only those identities.
The full certificate and proof status are in [the production argument](pp26-sharp.md).

Run the standalone verifier with assertions enabled:

```sh
python3 -B scripts/probes/probe_pp26_pencilaudit.py
```

It uses only Python's standard library, integer arithmetic, modular
Gaussian elimination and exact fractions. The completed run checks:

- 1,008 exhaustive loopless matroid multiset configurations;
- 445 polynomial spaces, their small-dependency dimensions and 948
  admissible-shadow counts, over 7, 11, 101, 1009 and the BLS prime;
- 215 quadratic basis-product configurations, including the BLS field;
- 562 shared finite-lattice face checks;
- all twelve graph-partition programs and the complete stated split sweeps;
- every candidate lower-shadow bound in the displayed higher-codimension rows;
- the cutoff counterexample, failed production comparisons and quarter
  integer controls.

These probes support the written proofs and detect implementation mistakes.
They do not infer a large-characteristic theorem from small-field samples.
