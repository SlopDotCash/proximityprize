# A sharp bound with arbitrarily many two-term quotient words

Take the second named prime, \(n=2^{30}=16s\), \(k=8s\), and budget
\(2n\). Fix two degree-below-\(k\) words \(A,B\) and three scalar
polynomials \(J,U,V\). Allow a different witness at **every** bad
label \(z\), of the form
\[
 A(X)+zB(X)+J(X)\big(U(X)f_z(X^s)+V(X)h_z(X^s)\big).
\]
Only the folded witness has to be of degree below \(k\). The
polynomials \(f_z,h_z\) are arbitrary. As in the
[six-pair result](septic-six-heads.md), \(m=\max(\deg U,\deg V)<s\),
\([U:V]\) is defined at every grid site, and no projective value
occurs more than \(g\) times there. Assume \(g\le2048\) and either
\(g=1\) or \(m\ge3g\). In particular \(U=1,V=X\) works.

**Theorem.** The first error count permitting more than \(2n\)
distinct bad scalars in this class is **369,098,752**, exactly
\(11n/32\). This is over all permitted choices of the fixed data
and all receivers. It holds on every coset and in every positive
width, with the same scalar factors in all components. There is
no bound on the number of different witnesses used. The
[attaining example](septic-half-mca.md) has a Lean proof. The
exclusion below is a written argument with finite computations.

The unrestricted first failure remains open. This theorem rules out
an improvement by changing all quotient polynomials, their
assignments to labels, and the receiver, while retaining the displayed
form. The class includes the full linear space of polynomials
supported on the residues \(0,1\) modulo \(s\), with common
translation and common multiplier.

## Recovering pairs from individual folds

Work one error earlier. Normalize the coset to the subgroup by
rescaling \(X\). Use the projection argument of the six-pair proof
to work at width one. Select \(2n+1\) bad labels, a witnessing
support at each label and its folded polynomial. Count all hits,
so the requirement is
\[
                       t=21s/2+1.
\]
A head is a pair of degree-below-\(k\) polynomials. A core site of
the head matches both received rows. Every assigned witness has
some hit outside the core, since its second row fails interpolation
on its support. Such a hit is fresh and determines the label
uniquely for this head.

If \(J=0\) or \(\deg J\ge k\) there is only one possible head and
at most \(n-t+1\) different labels. Otherwise put
\[
          D=\lfloor(k-1-\deg J)/s\rfloor,\qquad r=D+1\le8 .
\]
As \(U,V\) are independent of degree below \(s\), every nonzero
quotient pair with maximum degree \(d\) contributes degree at
least \(ds\) before multiplication by \(J\). Thus \(f_z,h_z\)
both have degree at most \(D\).

Group sites by \(Y=X^s\). The sixteen fibers have \(s\) sites each.
A sample chooses \(r\) different fibers and two sites off \(J=0\)
in each, with different projective ratios in the pair. At these
sites subtract \(A,B\) from the received rows and divide by \(J\).
The two sites in a fiber determine the coefficients of \(U,V\)
in each row there. Interpolate those coefficients as polynomials
of degree at most \(D\) in \(Y\). This produces one pair
\[
           (A,B)+J\big(U P(X^s)+V Q(X^s)\big)
\]
per sample, where \(P,Q\) are pairs. If all sampled sites are hits
for a selected label, the fold of that pair at the label is the
given witness, by uniqueness of the two interpolations.

Call a head rich if it has at least \(10.48s\) core sites. Assign
a label to any rich head recovered from one of its samples if
possible. A sample giving a row of degree at least \(k\) can be
used by at most one label, by looking at one offending coefficient.
An ordinary sample without a rich head has at least \(s/50\)
fresh hits per label using it. Thus at most \(800\) unassigned
labels use any sample.

### A lower bound for the number of samples per label

Let \(h_j\) count hits off \(J=0\) on fiber \(j\). We have
\(\sum h_j\ge (r+1.5)s\). Set \(y_j=(h_j-g)_+/s\). Then
\(0\le y_j\le1\) and \(\sum y_j\ge r+1.499\). The number of
usable pairs in fiber \(j\) is at least \(s^2 y_j^2/2\), by
choosing a site and then avoiding its ratio. Let \(e_r\) denote
the elementary symmetric polynomial. The ratio of the total number
of samples to the number provided by any label is at most
\[
        \frac{\binom{16}r}{e_r(y_1^2,\ldots,y_{16}^2)}\le13000.
                                                        \tag{1}
\]
Here and below all terminating decimals are exact.

To verify the last inequality, minimize the denominator at equality
of the mass bound. All coordinates are positive at a minimum.
Moving a small amount from a positive coordinate to a zero one
saves to first order and costs to second order, since there are
more than \(r\) positive entries. For \(r=1\) the minimum has
all entries equal. Otherwise fix the sum of two interior entries
\(a,b\). Up to a constant the objective is
\[
          -2ab\,e_{r-1}+a^2b^2 e_{r-2}
\]
with the elementary symmetric functions taken on the remaining
squares. At a minimum, \(ab=F=e_{r-1}/e_{r-2}\) if \(a\ne b\),
and \(b^2\le F\) if \(a=b\). The ratio \(F\) increases weakly
with each remaining coordinate by Newton's inequalities
\(e_i^2\ge e_{i-1}e_{i+1}\), taking \(e_{-1}=0\).
Three distinct interior values \(a<b<c\) would give
\(ab=F(c)\ge F(b)=ac\). Two copies of a larger interior
value \(b\) and a smaller \(a\) would give
\(b^2\le F(a)\le F(b)=ab\).

It suffices therefore to test \(u\) ones, one variable \(x\) and
\(15-u\) equal coordinates \(y\). For \(u\ge r\) the denominator
is at least one. Otherwise split \([0,1]\) into 64 intervals
\([l,h]\), substituting \(l\) for \(x\) and
\((r+1.499-u-h)/(15-u)\) for \(y\). These are nonnegative
lower bounds. The verifier proves (1) by rational arithmetic.

Counting label-sample incidences now leaves at most
\(800\cdot13000<s/4\) labels unassigned. **More than \(31.5s\)**
labels remain on the rich heads. Each head carries at most
\(n-t+1=5.5s\) labels. If there are six, apply the stronger
exclusion at \(31.5s\) in the [six-pair proof](septic-six-heads.md).
It remains to exclude seven or more.

## How many rich heads can lie on a line?

Write \(W_i=(P_i,Q_i)\) for the four quotient coordinates of the
recovered heads. Distinct heads give distinct polynomial vectors.
Take \(v\) of them, with \(6\le v\le40\). A site is covered if it
belongs to at least one of their cores. Let \(xs\) count the
covered roots of \(J\) and let \(ps\) count covered nonroots.
We have \(0\le x\le8-D\). For each fiber let \(b_j\) be the
largest multiplicity of a value of \(W_i\) at its quotient site.
Write \(G(p)\) for the sum of the largest \(p\) of the \(b_j\),
using linear interpolation between integers. Then
\[
       10.48v\le vx+G(p)+16g\binom v2/s.                 \tag{2}
\]
Indeed two unequal quotient values can agree after physical
evaluation at at most \(g\) sites in their fiber. Each extra
match beyond \(b_j\) can be charged to a different such pair
at that site. This proves (2) without any line assumption.

For \(v=40\), take \(p\le16-x\). The right side after this
substitution is nondecreasing in \(x\) as every slope of \(G\)
is at most \(v\). For \(6\le v<40\), suppose these are **all**
the assigned heads and their quotient points are collinear
over the rational function field. Their physical heads are
collinear too. Every covered nonroot can supply at most one
fresh label across the line and a covered root supplies none.
Each remaining site can supply at most \(v\). Hence
\[
     31.5 < p+v(16-x-p),\qquad
     p\le16-x-\frac{15.5+x}{v-1}.
\]
With this substitution the right side of (2) is again nondecreasing
in \(x\). The argument of \(G\) stays at least \(D\), and beyond
\(D\) its slopes are at most \(v-1\), since distinct words agree
on at most \(D\) quotient sites.

In both cases put \(x=8-D\). Project the four quotient coordinates
to one scalar by a linear functional preserving distinct words
and all inequalities at the sixteen nodes. This excludes at most
\(17\binom v2\) hyperplanes, fewer than the field size. Pad the
largest sites used by \(G\) with \(7-D\) other quotient sites,
multiplying every word by the monic vanisher on the added sites
and choosing the received symbol zero there. This supplies
\(7-D\) fully covered columns despite the original degree limit,
with distinct words now of degree at most seven.

Let \(F(L)\) bound the maximum total hits of \(v\) distinct septics
on \(L\) of the sixteen nodes, interpolating bounds for fractional
lengths. At a fractional column this interpolation bounds the
weighted total by applying both adjacent integer bounds to the same
words. Choosing most frequent received values on the original
columns gives
\[
       9.48v\le F(L)+16g\binom v2/s,\quad
       L=\begin{cases}15&v=40,\\15-16.5/(v-1)&v<40.\end{cases}
\]
We used \(15.5+8-D\ge16.5\), increasing the allowed length.
The following upper bounds contradict the inequality at every
integer \(v\) in the indicated ranges, as checked by the verifier.
Use the length-twelve bound also for shorter lengths.

| Length | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|
| Upper bound minus \(9v\) | 1 | 4 | 6 | 16 |

For length twelve at most one word hits ten sites. For thirteen,
ten-hit words have disjoint error triples, hence at most four.
In both cases, if any word exceeds ten use the pair bound that the
two hit counts sum to at most length plus seven. For fourteen
there are at most five ten-hit words by the
[punctured septic bound](thirteen-septics.md), and at most one
has eleven hits. If any has at least twelve all others have at
most nine, giving the stated bound as well. For fifteen, extend
to sixteen to bound the counts with at least ten and at least
eleven hits by thirteen and three respectively. If one has twelve
the others have at most ten. If one has more than twelve they
all have at most nine. This proves the table.

We have excluded forty rich heads even without collinearity,
and excluded all-collinear assignments of sizes six through
thirty-nine. Choose seven rich heads including a noncollinear
triple of quotient points.

## Seven rich heads force equality in every triangle

Use the notation of the six-pair proof for bases and raw
multiplicities \(\mu_{T,j}\). Ignore accidents, namely sites off
\(J=0\) where two distinct raw values specialize to the same
physical value. Over all seven heads these cost at most
\(16g\binom72<0.011s\) sites. The triangle and tetrahedron
degree argument there still applies, since
\[
      4(10.48)>40+3(0.011),\qquad 3(10.48)>31+2(0.011).
\]
Thus the quotient points lie in an affine plane in a constant
direction space, with two polynomial coordinates of degree at most
\(D\). For every basis \(T\),
\[
                    \sum_j(\mu_{T,j}-1)=2D.               \tag{3}
\]
This conclusion uses only quotient independence. The physical
projection need not have rank two.

At a non-accidental site write \(h_T\) for the number of core
matches in \(T\). Charge the nonnegative deficit
\[
                   \mu_{T,j}+2\,{\bf1}_{J=0}-h_T .
\]
Its total for any basis is less than
\((32-3(10.48)+2(0.011))s<0.59s\), by (3) and
\(\deg J\le(8-D)s-1\). At ignored sites the expression would
have been at least \(-2\).

### Six on a line and one outsider

Let \(G\) be six collinear points and \(H\) the outsider. Use the
factorization \((g_i-g_j)B_H\) of the six-pair proof, where the
primitive direction has degree \(a\). At the \(D+a\) roots of
\(B_H\) all but at most one member of \(G\) equals \(H\).
Let \(d_i\) count the exceptions of member \(i\), with
\(x=\sum d_i\le D+a\). Each pair in \(G\) meets at most
\[
                D-a-(D+a-d_i-d_j)=d_i+d_j-2a
\]
times outside these roots. Hence the total number of pair
meetings there is at most \(5(x-6a)\) and \(6a\le x\le7+a\).

Count non-accidental sites off \(J=0\) where \(H\) does not
match. They occupy at most \(5.54s\) sites. Member \(i\)
needs at least \((2.46-a+d_i)s\) matches here, because one
may subtract from \(10.48s\) at most \((8-D)s\) common roots,
\(0.011s\) accidents and \((D+a-d_i)s\) meetings with \(H\).
At a root of \(B_H\) at most one member can supply such a match.
At other quotient sites take the largest raw block sizes in \(G\).
Let the six largest capacities, including singleton capacities
where necessary, be \(b_1\ge\cdots\ge b_6\). We must have
\[
 \sum_{j=1}^6\binom{b_j}2\le5(x-6a),\qquad
 \sum_{j=1}^5 b_j+0.54 b_6\ge 6(2.46-a)+x .
\]
The only tuple is \(a=0,x=7\) with sizes \(5,4,4,4,4,2\).
These use all 35 pair meetings. Every other block is a singleton.
The upper capacity is \(22.08s\) against demand \(21.76s\).
Every singleton used costs at least one unit compared with the
optimum, since the sixth capacity is two. Thus at most \(0.32s\)
such sites can contribute. Member \(i\) must appear in at least
\(3+d_i\) of the six large blocks, as \(2.46-0.32>2\). This
requires 25 memberships in blocks with only 23 places.

### The remaining line configurations

Call a quotient site blank if its seven values are distinct.
Call it ordinary if there is a unique repeated block \(A\) and
its complement is collinear, allowing sets of size at most two
in the complement. On an ordinary site every basis satisfies
\(\mu_{T,j}=|T\cap A|\).

On any site, a repeated block \(A\) forces at least \(0.39s\)
regular matches to its value, where here regular means off the
common roots and accidents. Indeed extend a pair from \(A\) to
a basis. Every non-accidental site in the fiber without such a
regular match costs at least one unit of this basis's deficit,
including each common root. If \(A\) contains an entire basis,
the cost is at least two and at least \(0.69s\) regular sites
must use \(A\). Such a block excludes any other repeated block
and any basis disjoint from \(A\), since that basis would lose
at least one on each of those sites.

Consequently every site that is neither ordinary nor blank has
one of these two forms.

1. A single repeated block \(A\) is collinear, with a spanning
   complement. Mark every basis meeting \(A\) in two points or
   disjoint from it. A disjoint basis loses at least \(0.39s\).
   Its existence limits regular matches to \(A\) to \(0.59s\),
   so every basis containing two members loses at least \(0.39s\)
   as well.
2. There are two disjoint collinear repeated blocks \(A,B\).
   There cannot be three by their required regular matches.
   Any pair of \(A\) with a point outside \(A\cup B\) must be
   collinear, since otherwise this basis loses at least two on
   each regular match to \(B\). Thus both complements are collinear.
   Mark all bases using two from either block. Each loses at
   least \(0.39s\) on the opposite block.

These marked sets are nonempty, and different exceptional sites
must mark disjoint sets of bases, since \(2(0.39)>0.59\).

The remaining finite incidence test is independent of field
arithmetic. Here is the full enumeration rule.

* Enumerate the maximal lines of size three to five on seven
  points, up to permutation. Only pairwise intersections of size
  zero or one are allowed. Include the empty family. Every partial
  system is extended by **every** compatible line before passing
  to canonical representatives. This suffices by deleting a line
  and extending a representative of what remains. There are
  22 systems, including any unrealizable ones.
* In each, take every collection of exceptional sites of the two
  forms above with disjoint marked sets. For \(b\) blanks, let
  \(q_i\) count memberships in ordinary blocks. From (3), for
  every basis,
  \[
       \sum_{i\in T}q_i=16-b+2D-
                  \sum_{j\ {\rm exceptional}}\mu_{T,j}.
  \]
  For any two indices there are two more making a basis with
  either. If the remaining five are collinear, both indices are
  off that line, as six on a line was excluded. Otherwise use
  two vertices of a triangle among the five. Thus subtraction
  fixes all differences \(q_i-q_0\). Check consistency and
  integrality, bounding each \(q_i\) by the number of ordinary
  columns. Loop over \(0\le D\le7\) and every possible \(b\).
* If \(M_j\) is the size of the largest exceptional block there,
  require
  \[
   7(10.46)\le b+\sum_i q_i+\sum_{j\ {\rm exceptional}}M_j+6(8-D).
  \]
  This is necessary by the seven core sizes, allowing up to
  six additional matches per common root or accident.
* For each maximal line of size four or five, sum \(q_i\) along
  the line. Add the largest intersection with a repeated block
  on each exceptional site only when it contains all but at most
  one of the line. All positive intersections on ordinary sites
  already satisfy this condition by the factorization argument.
  A line of five with total \(c\) needs \(3c\le20D\) by pair
  counting. A line of four needs \(c<4(D+3)\) by the
  [four-cubic exclusion](septic-six-heads.md).

Of 617 line and exceptional-site patterns, 34 give consistent
offsets. After the remaining tests there are no exceptional sites
and no line of four or more. All \(q_i\) are equal. On the
\(L=16-b\) nonblank nodes each point misses its ordinary block
\(L-q_i\) times. There are at most three omissions per node by
collinearity of the complement. Keeping \(7(L-q_i)\le3L\)
leaves 42 cases, with
\[
   (D,b)\in\{(5,2),(6,1),(7,0)\},\quad L=D+9,\quad L-q_i=6 .
\]

## Seven locators in a projective plane

On the \(L\) active nodes choose the ordinary value as the
received pair. Each of the seven distinct degree-at-most-\(D\)
pairs now has an actual six-element error set \(E_i\). Any two
sets intersect in at most three places, since otherwise their
pairs agree on more than \(D\) nodes. Each node occurs in at
most three sets. Write \(\ell_i\) for the monic locator with
these six roots.

For a received row \(u\) take the eight moments
\[
          s_j(u)=\sum_y \frac{u(y)y^j}{N'(y)},\quad
          N(Y)=\prod_{\text{active }y}(Y-y),\quad 0\le j<8.
\]
Vanishing of the first \(h\) moments is equivalent to interpolation
by a polynomial of degree at most \(L-h-1\). Indeed every such
polynomial gives zero by Lagrange interpolation and the \(h\)
conditions are independent by the Vandermonde determinant.
Each of the two windows of seven consecutive moments of each row
annihilates the seven locator coefficient vectors in ascending
degrees. This follows by replacing the received row after
multiplication by \(\ell_i\) with the corresponding polynomial
word, of degree at most \(D\) before multiplication.

Those four equations have rank four. A dependence would give
a nontrivial combination of the received rows, with multipliers
of degree at most one, having its first seven moments zero.
It would represent a polynomial of degree at most \(D+1\).
The same combination of each word pair agrees with that
polynomial on \(D+3\) sites, hence identically. This would put
the seven quotient points on a line. The locators therefore lie
in a space \(\Pi\) of vector dimension three, and span it.
Otherwise a shared root of any two locators would be common to
all, impossible since 42 occurrences in at most sixteen positions
force a shared root and at most three words miss each site.

Also \(\dim(\Pi+Y\Pi)=6\). Otherwise \(W,YW\) belong to \(\Pi\)
for some nonzero \(W\). At a shared root of two locators the
kernel of evaluation on \(\Pi\) is their span. If \(W\) vanishes
there then that span equals \(\langle W,YW\rangle\), forcing
the two locators to share at least five roots. Otherwise the
ratio of evaluations of \(YW,W\) recovers the node uniquely
from the kernel. Each pair of locators can then meet only once,
whereas 42 occurrences require at least \(42-16=26\) pair
meetings, more than 21.

### Exhausting the possible planes

At least ten nodes occur in three error sets. At each such node
its three locators span a projective line in \(\Pi\). There are
at least two different lines, since the locators of any one line
can have at most three common roots. Within a triple the common
roots of any pair are common to the third. Remove all those factors.
The residual degree is \(r\in\{3,4,5\}\), and the three remaining
root sets are disjoint.

The [plane verifier](../../../scripts/probes/probe_septic_planes.py)
works in the second prize field throughout.

1. For two disjoint \(r\)-sets with locators \(a,b\), group the
   remaining nodes by \(a(y)/b(y)\). Any class of size \(r\)
   gives a third locator on the line. By rotation, one may take
   the first set to be the smallest rotated bit mask among the
   chosen sets. Restore all rotations. Reinsert every possible
   common factor on \(6-r\) other nodes.

   | Residual degree | Tested pairs | Distinct triples | Lifted lines |
   |---:|---:|---:|---:|
   | 3 | 5,173 | 64 | 2,240 |
   | 4 | 28,591 | 72 | 432 |
   | 5 | 63,415 | 0 | 0 |

2. Combine two different lifted lines, again rotating the smaller
   orbit representative into position. Skip distinct masks sharing
   more than three roots and lines sharing a common root of all
   their locators. Such a root would be common to their plane.
   Keep precisely the pairs of lines whose joint vector rank
   is three. This yields 51 distinct candidate planes in this
   enumeration.
3. On each plane find every six-root locator by intersecting pairs
   of independent evaluation kernels and counting the roots of the
   resulting point. This is exhaustive because six prescribed roots
   leave only one projective point in degree at most six.
   Require at least seven such points and \(\dim(\Pi+Y\Pi)=6\).

Two entries survive, related by rotation. Each contains exactly
seven masks whose union is all sixteen nodes. A representative is
\[
       1799,\ 13364,\ 19532,\ 21074,\ 24929,\ 35466,\ 37265 .
\]
The union forces \(D=7\). For \(N=Y^{16}-1\) the moments are
the coefficients of degrees 15 through 8 in decreasing order.
Take a basis of the two-dimensional annihilator of \(\Pi+Y\Pi\).
For each basis row set those eight high coefficients and use zero
for the lower coefficients. Interpolate a septic on the complement
of each mask and check it at every node of that complement.
Every two-by-two determinant of differences of the resulting
seven pairs **vanishes identically**. The verifier checks all 35.
Every possible received pair comes from these two rows by constant
linear combinations and translation by septics. Its seven word
pairs must also be collinear, contradicting the chosen triangle.

This exhausts the assignments and proves the theorem.

## Reproduction

Run the cubic and arithmetic tests first, then the incidence
and plane tests. All three use only the Python 3.12 standard
library and sibling probes. The length-fourteen and length-sixteen
bounds used in (2) are inputs from the earlier
[thirteen-septic census](thirteen-septics.md).

~~~sh
python3 -B scripts/probes/probe_septic_six.py
python3 -B scripts/probes/probe_septic_all.py
python3 -B scripts/probes/probe_septic_planes.py
~~~
