# Reciprocal residue fibers and proportional multipliers off the grid

At the BLS scalar prime, a rational center with a genuine quotient pole has
**at most three effective size-129 presentations with proportional multiplier
coefficients**. This is a finite, exact residue-line census, with a written
reduction from presentations. It includes all pole locations and all constant
path targets. The corresponding characteristic-independent algebra says that
parameters at one target are equal or reciprocal; Lean checks that statement.

If the additional multiplier zero is outside the quotient grid, the union of
all these presentations contributes at most

\[
597023446880436643228323750468672908
\tag{1}
\]

messages at 549,453,955 agreements with **any** received word. This is less
than one 258th of the BLS budget. Combining this estimate with separation of
rational centers proves the same safety assertion for **2,354 centers**, each
of which may be an old permitted center or a center of the new type. Another
valid combination retains **7,000 old centers and adds 20 new centers**.
Presentations of a new center are unlimited in number. The restricted first
overflow remains **524,287,870 errors**, because the earlier one-center
construction is included. The unrestricted first failure is still open.

The new gain is removal of the single-presentation restriction in
[multiple-pole-centres.md](multiple-pole-centres.md) for proportional
multipliers whose additional zero is off the grid. Its original theorem
allowed only one such presentation per rational center. The present result
does not remove that restriction for an additional grid zero or a canceled
quotient pole.

## Quantifiers and presentation conventions

Let

\[
p=52435875175126190479447740508185965837690552500527637822603658699938581184513,
\quad h=2^{22},\quad n=256h,\quad k=128h,
\]
\[
B=\lfloor p/2^{128}\rfloor
 =154095187621958656428822154526901524485.
\]

Work on any smooth coset of order \(n\) in \(\mathbb F_p\), normalized to
\(\mu_n\). The claims hold at every positive interleaving width, using the
same scalar locators and the packing convention in
[arbitrary-pole-centres.md](arbitrary-pole-centres.md). Equivalently, the
algebra permits coefficients of \(F,V,s\) in an extension field \(K\), while
all locator roots and values remain in \(\mathbb F_p\). The budget is the
base-field budget above, not the extension-field budget.

A new presentation chooses \(a\in\mu_{256}\), \(Y=X^h/a\),
\(D(Y)=Y(Y-1)\), a polynomial \(F\) of degree below \(k\), and
\(0\ne V\in K[X]\) of degree below \(h\). Its multiplier is

\[
H=(s+Y)V,\qquad -s\notin\mu_{256}.
\tag{2}
\]

It chooses a monic reference locator \(R\) on 129 distinct ordinary quotient
roots, excluding \(1,-1\), with a constant inverse-pair path target. Its
messages and rational center are

\[
f_T=F+H\frac{R-L_T}{D},\qquad C=F+H\frac{R}{D},
\qquad L_T(Y)=\prod_{y\in T}(Y-y),
\tag{3}
\]

where \(T\) is an ordinary 129-set with the presentation's constant target
and \(L_T(0)=R(0), L_T(1)=R(1)\). These conditions make \(f_T\) a
polynomial of degree below \(k\). The received word is wholly arbitrary;
it need not equal any rational center on any site. Neither messages nor
agreement sets are assumed disjoint between presentations or centers.

An **old center** means exactly a center allowed in the scope of
[multiple-pole-centres.md](multiple-pole-centres.md), including its
single-presentation convention for proportional size-129 multipliers.
A **new center** collects all presentations satisfying (2) with the same
rational function \(C\). The bounds concern the union of distinct messages.

## The residue-line reduction

First allow any proportional parameter \(s\ne-1\), including additional
zeros on the grid. Since \(R(1)\ne0\), \(V\ne0\), and \(\deg V<h\),
there is a genuine pole at some point of \(X^h=a\). The only other possible
finite pole is zero. Equality of rational centers therefore determines \(a\).
At infinity the part of degree at least \(k\) is exactly \(VY^{128}\),
so it also determines \(V\).

Reducing \(DC\) modulo \(Y\) and \(Y-1\), respectively, determines
\(\alpha V\) and \(\beta V\), where

\[
\alpha=s r_0,\qquad \beta=(s+1)r_1,\qquad
r_0=R(0),\quad r_1=R(1).
\tag{4}
\]

Here \(\beta\ne0\). These are polynomial reductions modulo \(X^h\) and
\(X^h-a\); \(V\) has degree below \(h\), so the scalar coefficients are
unique even when \(V\) vanishes at some points of a fiber.

Let \(t\) be the common root-to-leaf path sum. Summing the 64 paths counts
every selected root at least once, hence \(129\le64t\). Apply the same
argument to the complementary 125 ordinary roots, whose target is \(14-t\).
Thus

\[
3\le t\le12.
\tag{5}
\]

Sibling leaves have equal occupancies, because their paths have the same
ancestors. Their contributions to the sum of selected root exponents have
even parity; every nonleaf exponent is even. Since also \(-1\in\mu_{128}\),

\[
r_0\in\mu_{128},\qquad r_1^2=2^t r_0.
\tag{6}
\]

The second identity is the inverse-pair tree identity: its 64 leaf factors
multiply to \(\Phi_{256}(1)=2\). It holds also at odd support size, because
\((1-z)^2/(-z)=(1-z)(1-z^{-1})\).

Choose \(\zeta=7^{(p-1)/256}\) and
\(u=\zeta^{32}+\zeta^{-32}\), so \(u^2=2\). Equation (6) gives
\(r_1=u^t\zeta^j\) for some \(0\le j<256\), and
\(r_0=\zeta^{2j}\). Eliminating \(s\) in (4) puts \((\alpha,\beta)\) on
one of 2,560 lines:

\[
\beta=m_{t,j}\alpha+b_{t,j},\qquad
b_{t,j}=u^t\zeta^j,\quad m_{t,j}=2^t/b_{t,j}.
\tag{7}
\]

Each incident line fixes \(t,r_0,r_1,s\). Once these and \(C,V,Y\) are
fixed, every reference gives the same full message family
\(C-(s+Y)VL_T/D\). Thus the number of effective presentations is at most
the number of incident lines, regardless of the number of references.

This reduction also applies over \(K\). Two distinct nonparallel lines
with coefficients in \(\mathbb F_p\) intersect at a base-field point.
A point over an extension not in \(\mathbb F_p^2\) belongs to at most one
line. All 2,560 lines are distinct, as checked exactly by the probe.

### A characteristic-independent reciprocal constraint

Over any field, equations (4) and \(r_1^2=K r_0\) imply

\[
\beta^2s=K\alpha(s+1)^2.
\tag{8}
\]

For two parameters \(s,s'\) solving (8), multiply their equations by
\(s'\) and \(s\), then subtract. If \(K\alpha\ne0\), this gives

\[
(s-s')(ss'-1)=0.
\tag{9}
\]

Thus at one target there are at most two parameters, which are reciprocal
when distinct. If \(\alpha=0\), then \(s=0\), because \(r_0\ne0\);
\(\beta\) and the target determine \(r_1,r_0\). This proves the elementary
20-class bound without a field-specific exclusion. The BLS census improves
20 to three. [Lean identities](../../../ArkLib/Research/ProximityGap/Frontier/PrizeStability.lean)

### Why the finite census is exhaustive

The action

\[
(\alpha,\beta)\longmapsto(v^2\alpha,v\beta),\qquad v\in\mu_{256},
\]

permutes all lines and is transitive on the 256 lines at each target.
Every intersection therefore has a representative on one of the ten lines
\(\beta=u^t(\alpha+1)\). On each reference line the probe intersects all
2,560 lines, grouping equal values of

\[
\alpha=(b_{t',j}-u^t)/(u^t-m_{t',j}).
\]

Parallel lines are counted separately; each computed point is substituted
back into the unsolved equation. The point \(\alpha=-1,\beta=0\) is
excluded: it has 20 lines and corresponds exactly to the canceled pole
\(s=-1\). Every other point has at most three incident lines. The program
finds triples both with and without an extra grid zero. They show that the
residue-line relaxation itself is not a uniqueness certificate; they do not
assert that all three lines have realizable 129-root references.

## Paying for the lost fiber of multiplier zeros

For a new presentation, (2) implies that on the evaluation domain \(H\)
and \(V\) have the same zero set. Hence there are at most \(h-1\) multiplier
zeros, improving the old allowance \(2h-1\) by \(h\).

Let \(d\) count ordinary sites where the received word differs from \(C\),
including disagreements at multiplier zeros. For each support let \(w_T\)
count these sites over its roots, and let \(a_T,p_T,e_T\) count hits with
nonzero multiplier at the opposite fiber, the pole fiber, and changed
ordinary sites, respectively. At 131h+131 hits,

\[
h+132+w_T\le a_T+p_T+e_T.
\tag{10}
\]

Indeed unchanged support sites and all multiplier zeros contribute at most
\(129h-w_T+h-1\). Counting a changed zero in \(w_T\) is valid: there
\(f_T=C\), so that site is a miss.

The established ordinary-value and pole-derivative bounds give

\[
\sum e_T\le dU,\quad U=107\cdot10^{29},\qquad
\sum p_T\le P_0=64h\cdot10206486516250019296066673.
\tag{11}
\]

The same opposite-label method used in the prior note gives, uniformly over
size-129 targets,

\[
\sum a_T\le hS,\qquad
S=196296277998800481608212895343736760.
\tag{12}
\]

The new probe recomputes \(S\) from the entrywise upper bounds for every
sibling-difference cost, with costs at least eight collected in one bucket.
It uses the previous Fourier envelope and opposite-profile separation,
with the same per-vector mask bound. It also recomputes the integer
recurrences behind \(U\), the Fourier envelope, and the mask bounds.
The underlying BLS lattice exclusions and rank arguments are the prior
results in [quotient-escape.md](quotient-escape.md) and
[arbitrary-pole-centres.md](arbitrary-pole-centres.md), not new assertions
proved by those recurrences.

Sum (10), drop its nonnegative debit, and use \(d\le254h\). One effective
presentation contributes at most

\[
\frac{hS+254hU+P_0}{h+132}.
\]

There are at most three, so define the rational upper bound

\[
Q_{\rm off}=3\frac{hS+254hU+P_0}{h+132}.
\tag{13}
\]

Its floor is (1). Since \(258Q_{\rm off}<B\), any 258 new centers are safe
without using separation at all. The comparison with \(B\), rather than
with its rounded display, is performed in exact rational arithmetic.

## Combining many pole locations

For distinct centers the prior root count is still valid:

\[
d+d'\ge120h+1.
\tag{14}
\]

Indeed at least \(252h\) sites are ordinary in both coordinates, and
\(X^h(X^h-a)(X^h-a')(C-C')\) is a nonzero polynomial of degree at most
\(132h-1\). This applies to the new presentations because their degree
bounds are unchanged. The proof needs no common pole location.

Use \(N(l,b)\) and \(Q_m\) from
[multiple-pole-centres.md](multiple-pole-centres.md). An old center costs
\(N(l,b)\) when \(l\le d\le b\), or \(Q_m\) when \(d\ge mh\).
A new center costs at most \(Q_{\rm off}\) always, and at most \(3Q_m\)
when \(d\ge mh\). The latter follows by applying the old single-presentation
estimate to each of its at most three classes.

For at most 2,354 centers choose one with minimum \(d\). In the following
table, 7,059 is \(3(2354-1)\). The new uniform bound is smaller than each
near bound and than \(Q_{45}\).

| Minimum ordinary disagreement count | Union upper bound | Floor |
|---|---|---:|
| \(0\le d<10000\) | \(\max(N(0,10000),Q_{\rm off})+7059Q_{119}\) | 154095102119543170271412076062296383585 |
| \(10000\le d<h\) | \(\max(N(10000,h),Q_{\rm off})+7059Q_{119}\) | 145850909165385499425767057086470805274 |
| \(h\le d<45h\) | \(\max(N(h,45h),Q_{\rm off})+7059Q_{75}\) | 150862043531406355366680211915816028490 |
| \(d\ge45h\) | \(\max(Q_{45},Q_{\rm off})+7059Q_{60}\) | 82651640631525319404162791240993016140 |

Every rational bound is below \(B\). The smallest displayed integer budget
margin is 85,502,415,486,157,410,078,464,605,140,900. No optimality of the
number 2,354 is claimed.

For 7,000 old centers and 20 new centers assign costs one and three.
Their total cost is 7,060. Removing the chosen minimum-distance center
leaves cost at most 7,059, so the same table applies. A center satisfying
both definitions is assigned only one type and counted once.

## Verification, failed extension, and remaining gap

Run from the repository root:

```sh
python3 -B scripts/probes/probe_pp26_stability.py
python3 -B scripts/probes/probe_pp26_stability.py --full-census
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeStability.lean
```

The Python probe is standalone and uses only the standard library. It
checks the whole residue arrangement modulo the production prime, uses
integer and rational arithmetic throughout, and independently exhausts
small trees to test both counting recurrences. The optional full census
checks all 3,275,520 unordered line pairs without using orbit reduction.
Both methods give 3,233,536 double intersections and 5,888 triple
intersections away from the canceled-pole axis, and no higher intersections.
The full census completed successfully. It prints triple witnesses
for the relaxed line arrangement. No small-prime inference or numerical
sampling is used. The finite BLS census is **computational evidence with
an exhaustive certificate algorithm**, not a kernel-checked theorem.
The list bounds are **written, computer-assisted arguments** using the
specified prior geometric and lattice inputs. Lean checks only the four
residue identities; all reported axioms are among `propext`,
`Classical.choice`, and `Quot.sound`.

The inherited checks were also replayed successfully: all ordinary-value rank
frequencies, the size/target histograms and forbidden-root bounds in
`probe_arbitrary_pole_centres.py`, and the `--replay` mode of
`probe_multiple_pole_centres.py`. The focused BLS calls in
`fourth_order_lists/quotient_escape.py` checked the profile exclusion at
squared radius 135 (5,426,738 search nodes, no hit), the pole-derivative
kernel certificate (29,748,996 nodes), and the 31-dimensional opposite-label
certificate (squared-length floor 4,009). These are exact certificate checks;
lattice basis reduction supplies a basis, not an unverified numerical bound.
Repository layout and source-honesty checks passed as well.

The first attempted extension, uniqueness from proportional residues,
fails at the level of (7): exact triples exist. The second method uses
the lost multiplier fiber to pay for all three classes, instead of
assuming uniqueness. This loss is essential to the present proof.
If \(-s\in\mu_{256}\), the extra fiber can contain multiplier zeros and
(10) loses its \(h\) term. Three copies of the old near-center estimate
can exceed the budget. The canceled-pole case \(s=-1\) also loses the
argument determining \(a\), and has 20 residue lines even at a fixed
coordinate. Neither case is settled here. No conclusion about arbitrary
received-word lists outside the stated presentation families follows.

The supplied external research leads are not used: no generic-point plane
curve assertion, permutation classification, or sumset estimate is needed
for this finite residue problem.
