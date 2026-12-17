# Any number of quotient words at first-prime half rate

Let \(p=365375409332725729550921208179070755120141565953\),
\(n=2^{30}=16s\), \(k=n/2\), on the subgroup of order \(n\) in
the first named field. The budget at tolerance \(2^{-128}\) is \(n\).

**Theorem.** The first error count admitting more than \(n\) distinct
MCA-bad scalars with witnesses of the following form is **313,174,699**.
Fix polynomials \(A,B,J,P,Q\) over the field. At each selected label
\(z\) allow an arbitrary polynomial \(F_z\) and the fold of the head
\[
                   (A,B)+J(P,Q)F_z(X^s).
\]
Both components of each head have degree below \(k\).
There is no restriction on the received pair, on the number of
different \(F_z\)'s, on the number of fresh hits a label needs,
or on the common direction. The result also holds on smooth cosets by
scaling. At positive interleaving width it covers vector-valued
\(A,B,P,Q\) with the same scalar \(F_z\) in all rows.

The [septic construction](rate-half-seven-twenty-fourths.md) gives
attainment and the earlier optimality proof for four heads. The
argument below removes the four-head limit. It is a written proof
with an [exact integer verifier](../../../scripts/probes/probe_first_half_quotient16.py).
The unrestricted first-prime half-rate MCA threshold remains open.

## Sampling from a selected family

Work at 313,174,698 errors and choose \(n+1\) distinct bad labels.
For each choose a witnessing support and extend it to all hits of
its folded polynomial. Put
\[
 t=760567126=(34s+2)/3,\quad
 C=\lceil11327s/1000\rceil,\quad E_0=7900000.
\]
Each hit set has at least \(t\) sites. A head's core consists of
the sites where both its words match the received rows. No witness
is contained in its core. A hit outside this core is called fresh.
Different labels on one head cannot use the same fresh site.

Subtract a selected \(F_z\) from every quotient word, absorbing it
in \(A,B\). Absorb the common factor of \(P,Q\) in \(J\).
The cases of a zero increment or just one head are immediate, since
a head has at most \(n-t+1\) labels by disjoint fresh hits. Write
\(d\) for the maximum degree of the remaining quotient words,
\(m=\max(\deg P,\deg Q)\), and \(r\) for the number of grid zeros of
\(J\). Thus \(d\le7\) and \(r+m\le(8-d)s-1\).

We first show that all but at most \(E_0\) labels can be assigned
to heads with at least \(C\) core sites. In the case of nonconstant
\(P/Q\) these are the original heads.

Write the received pair as \(u,v\). Away from zeros of \(J\) the
value required of \(F_z(x^s)\), when defined, is
\[
 \alpha_x(z)=\frac{u(x)-A(x)+z(v(x)-B(x))}
                  {J(x)(P(x)+zQ(x))}.
\]
At most \(n/10000\) selected labels have more than 10,000 denominator
exceptions, since every site contributes to at most one label.
For each remaining label with core size below \(C\) there are at
least \(t-C-10000\) fresh hits \(x\) with nonzero denominator and
\(J(x)\ne0\). At each, \(\alpha_x\) is nonconstant.

Fix such an \(x\). From its label's hit set delete the zeros of \(J\),
the denominator exceptions, its entire \(s\)-point fiber, and all
points with the same projective pole as \(\alpha_x\). The last
deletion costs at most \(m\) sites by nonconstancy of the direction.
The remaining mass is at least
\((d+2)s+t-11s-10000\). Pick \(d+1\) sites from distinct fibers
there. The number of choices is at least \(s^{d+1}D\), where
\[
 D=\binom{d+2}{d+1}+
       \frac{t-11s-10000}{s}\binom{d+2}{d}.
\]
For this counting rule, the elementary symmetric sum of group
populations is minimized by filling groups to capacity before
starting the next. Indeed, transferring mass from the smaller
of two partial groups to the larger decreases their product,
and the terms using exactly one of the groups are unchanged.

At the selected \(d+2\) sites the values of a degree-at-most-\(d\)
quotient word obey a linear dependence with all coefficients
nonzero, by interpolation at distinct nodes. Applied to the rational
functions \(\alpha\), it cannot hold identically, since the pole at
the distinguished site occurs only once. A pole at infinity is
included here. Clearing the linear denominators gives a nonzero
polynomial in the label of degree at most \(d+2\). Each fixed
choice therefore counts at most \(d+2\) labels. The number omitted
is bounded by
\[
 \frac{n}{10000}+
 \frac{n(d+2)\binom{15}{d+1}}{(t-C-10000)D}.
\]
Taking floors of the separate counts gives at most 7,793,167
over the eight degrees.

## Constant direction

For a constant direction the selected folds have the form
\(A+zB+J g_z(X^s)\) with \(\deg g_z\le d\). At any \(d+1\) hits off
the locator in distinct fibers interpolate the two required rows
separately after subtracting \(A,B\) and dividing by \(J\).
This produces a head of the form
\[
                    (A,B)+J(a(X^s),b(X^s))
\]
with \(\deg a,\deg b\le d\). Its fold at the selected label is the
original one by interpolation. Assign a label to one such head
with at least \(C\) core sites if possible.

If there is no such choice, each sample has at least \(t-C\) fresh
hits. For a fixed sample and extra fresh site, the head is fixed,
so at most one scalar can use it. The same group count bounds the
omitted population by
\[
 \frac{n\binom{16}{d+1}}{(t-C)
   [\binom{d+3}{d+1}+(t-11s)\binom{d+3}d/s]}.
\]
This is at most 451,578.

Call the assigned heads rich. Each such head with core size \(c\)
can have at most \((n-c)/\max(1,t-c)\le n-t+1\) assigned labels,
so at least four distinct rich heads are needed.

## Ruling out five rich heads

First consider any five distinct rich heads. Subtract one and
remove all common quotient roots of the differences, adding
their physical fibers to the common locator. Let \(D\) be the new
maximum quotient degree, \(0\le D\le7\).
For the constant-direction construction the quotient words now
have two components. Use one scalar linear combination preserving
every equality and inequality at all 16 grid sites and the
distinctness of the five polynomials. Each nonzero vector to retain
excludes a hyperplane, and at most 170 are needed.
For the moving direction the scalar quotient words already give
the required equality partitions. The degree bound allows at most
\((8-D)s\) physical locator sites. No quotient site has five equal
values after normalization.

The finite check below rules out every such five-head subfamily
when \(D\le6\), using only the \(C\) core sizes. Consequently if
there are six rich heads, their common degree must be seven and
no five can be equal at a raw quotient site. In fact such a
five-way coincidence would reduce that subfamily to degree at
most six. At most \(s\) physical locator sites can now support
six matches each, and the remaining sites at most four each.
This gives \(6C\le66s\), impossible. Thus there are four or five
rich heads.

This finishes the constant-direction case. Indeed any three rich
heads are collinear over the rational function field. Their
determinant has degree at most \(2(k-1)\). Core sites shared by
two heads give a root and sites shared by all three give a double
root, for a total of at least \(3C-n>2(k-1)\).
The line of the distinct rich heads has a primitive direction in
the quotient variable, so it gives at most 16 fresh scalars on
their core union. To see this, divide one nonzero difference of
the two-component quotient words by the gcd of its entries.
Every other difference is a polynomial multiple of that primitive
pair by coprimality. On a core site any fresh hit must cancel the
primitive pair at that quotient value. The common locator
contributes no additional such label on the union. Two cores
intersect in at most \(k-1\) sites, so at most \(n-2C+k-1\) sites
are outside the union. The resulting bound
\(16+5(n-2C+k-1)<n+1-E_0\) contradicts the assigned population.

For five moving-direction heads in degree seven we may therefore
use one more test. Their fresh incidences must number at least
\(n+1-E_0\). In particular the excess over \(n\), divided by
\(s\), is greater than \(-0.16\).

## The five-head computation

At each of 16 sites choose a largest block in the equality
partition, of size \(b\in\{1,2,3,4\}\). The sum of \(\binom b2\)
is at most \(10D\) by the pairwise root bound. Even granting
\(8-D\) whole locator fibers, the sum of the largest \(8+D\)
sizes plus \(5(8-D)\) must be at least \(5C/s\).

Enumerate the 4-blocks by their omitted head, sorting their five
multiplicities. Enumerate the 3-blocks by omitted pair, then
2-blocks by matched pair, decrementing the ten pair budgets.
Identify permutations preserving the sorted multiplicities.
The remaining partition at a site with a 2-block or 3-block
can add at most one further pair. Try all these choices within
the remaining budgets. A largest singleton means five singletons.

Give each head a nonnegative weight \(w_i\), with total \(W\).
For a label price \(\tau\ge0\), a nonlocator site of partition
\(\pi\) contributes at most
\[
           g(\pi)=\max\{\max_{B\in\pi}w(B),\ \tau(|\pi|-1)\}
\]
to weighted core size plus \(\tau\) times fresh incidences minus
one per site at the same price. A core site contributes at most
one selected fresh incidence because all the differences share
one direction. A hole supplies at most one per distinct value.
At a locator the possible gain is at most
\(\max(0,W-\tau-g(\pi))\), since all five heads coincide.
Thus add the \(8-D\) largest such gains to the sum of the 16 values
of \(g\). If the result plus \(0.16\tau\) falls below \(11.327W\),
discard the partition. At \(D\le6\) use only \(\tau=0\).
The program uses weights in \(\{0,2,4,6\}\), and where permitted
also the integer prices 1 through 16. Every individual rejection
is a sufficient inequality.

| Degree | Largest-block multisets | Layouts after prices | Fourth-head trials | Fifth-head trials |
|---|---:|---:|---:|---:|
| 0 to 3 | 0 | 0 | 0 | 0 |
| 4 | 1 | 0 | 0 | 0 |
| 5 | 25 | 2 | 2,360 | 0 |
| 6 | 183 | 16 | 24,204 | 384 |
| 7 | 395 | 2 | 304 | 0 |

For each surviving layout the program finds a head sharing \(D\)
sites with every other head. Among the remaining four it also
finds a spanning tree of pairs sharing \(D\) sites. Subtract the
first head and scale a second to a monic locator \(L_Z\) of its
\(D\) roots. Rotation and inversion allow one representative for
\(Z\), using \(X^D f(1/X)\) for inversion.

Along an edge of the tree the known and sought words both have
\(D\) zeros and meet each other on \(D\) sites. Remove their common
zero set \(J\), whose size is specified by the layout. The three
remaining fibers are disjoint and full, of degree \(D-|J|\le4\).
Enumerate \(J\) inside the known zero set, then the new residual
zero set disjoint from the known one. At all other points evaluate
the ratio of the two monic residual locators. A value repeated on
a full fiber supplies the relative scale. Reject any residual fiber
meeting \(J\). Compare the full equality pattern at each extension,
keeping sites unordered but the heads labeled. No fifth word passes.
The calculation uses the actual first prime throughout.

## Four heads and the remaining labels

Let \(q\le E_0\) be the number of other labels. Each of the four
main heads now has at least \(n+1-E_0-3(n-t+1)=126317728\)
labels. Thus its core has size at least \(t-2\), since a deficit of
three would allow at most \(1+(n-t)/3\) labels.

Again divide out common quotient roots. Write \(D\) for the
remaining degree and classify quotient sites as proper triples,
two pairs, one pair or all distinct. The four-head price test of
the [earlier proof](rate-half-seven-twenty-fourths.md) applies with
total core requirement \(4(t-2)\) and fresh requirement \(n+1-E_0\).
Specifically, with nonnegative prices \(u,v\) for fresh incidence
and locator cost, the upper contribution to core size plus \(u\)
times incidence minus \(v\) times locator count at a site with
largest class \(b\) and block count \(a\) is
\(\max(b+u,au,4-v)\). The raw pair cost is at most \(6D\).
Two pairs on a site imply that the number of triples plus two
is at most \(2D\), using the product of the two corresponding
differences. Also the two largest triple populations by omitted
head sum to at most \(D\).

The verifier checks these inequalities at the local price
intersections. The only survivors have the following descriptions.

* Degree six, 11 triples and at least two additional pair sites,
  or 12 triples.
* Degree seven, 13 triples, or 12 triples with exactly three more
  sites having a pair.

The same small interpolation test as in the earlier proof excludes
the 11-triple sextics and the 13-triple septics. For clarity,
subtract the head omitted in a largest triple group \(T_0\).
For the other three omission sets \(T_i\) write \(L_i\) for
their locators. The three words are
\(\alpha_i\prod_{j\ne i,\ 1\le j\le3}L_j\).
The ratios \(\alpha_i/L_i\) agree on \(T_0\).
For 11 triples the sizes are \(3,2,3,3\), so normalize the
constant \(\alpha_1\) to one and interpolate the other two affine
factors. Of the 49 surviving choices, 37 have no extra pair site
and 12 have just one. For 12 triples in degree six all sizes
are three and all factors constant. This check finds no choice.
For 13 triples in degree seven the sizes are \(4,3,3,3\).
Each other set imposes two homogeneous equations on the first
affine factor, by requiring its product with \(L_j/L_1\) to be
affine on \(T_0\). There are 2,244 ordered singular pairs, none
with a compatible disjoint third set.

Hence \(D=7\). No degree or common quotient root could have been
removed from the original family. There are exactly 12 triple,
three pair-bearing and one all-distinct quotient sites.

## The last eleven possible outsiders

Let the physical locator have \(r=s-2-u\) grid zeros, so the degree
of the direction is at most \(u+1\). Let \(h\) be the number of
sites outside the four main cores, and \(E\) the sum of their
sizes. At nonlocator sites budget three core incidences on triple
fibers and two elsewhere. Give every locator site two further
units. The total budget is \(44s+2r\). Every uncovered site costs
at least two units of slack. Thus
\[
  2h\le 44s+2r-E\le 44s+2r-4(t-2),
  \qquad h\le(s+2)/3-u .
\]
Fresh incidences for these heads are at most \(n+3h-r\le n+4\).
Here an uncovered locator gives at most one incidence, covered
locators none, and an uncovered nonlocator at most four. If any
main core were smaller than \(t-1\), its labels would each need
one extra incidence, exceeding \(n+4\). Thus \(E\ge4(t-1)\).

Write \(h=(s-4)/3-u-g\) with \(g\ge0\). Substituting again gives
\[
 q\ge3+2u+3g,\qquad 44s+2r-E\le2h+2g .
\]
In particular the number of occupied sites with just one core
membership is at most \(2g\).

An outsider has a different quotient polynomial \(F\) from the four
main words. At covered sites outside the locator and outside the
at most \(u+1\) zeros of its folded direction, \(F\) must equal
the matched block value to score a hit. It can match a block of
size at least two at no more than ten quotient sites. Indeed at
eleven such sites at least eight are triple sites, giving at least
\(8\cdot3+3\cdot2=30\) pair roots against the four polynomials,
more than \(4\cdot7=28\). Consequently
\[
      t\le10s+2g+r+(u+1)+h,\qquad g\ge3+u .
\]
It follows that \(q\ge12\). The slack in this last hit bound is
\(g-3-u\). Since \(g\le E_0/3\), each outsider needs all ten
quotient sites, with more than half a fiber occupied by its
matching nonsingleton block at each. It must also hit at least
\(h-g\) uncovered sites.

Two outsiders cannot have the same \(F\). Their common uncovered
hits would number at least \(h-2g\ge(s-4)/3-q>q/2\).
At each such site the two folds give a joint match with the
outsider pair. Thus the received pair lies on the common line
and that site contributes at most one fresh incidence for the
main heads. This costs at least two against \(n+3h-r\), even
at a locator, where a joint match would already be covered.
But the total slack against that bound is at most \(q\).

Choose a single quotient center by taking the block used on more
than half a fiber at each of the forced positions. These choices
are consistent and are largest blocks. Elsewhere choose any largest
block. All \(q\) distinct outsiders now match on at least ten sites.
Among the four main words there are 42 matches on the twelve
triple and three pair-bearing sites alone. No main word has all
15, since every head is omitted on at least two triple fibers.
Thus at least two main words have ten or more matches.
This gives at least 14 septics at ten agreements, contradicting
the [exact maximum of thirteen](thirteen-septics.md).

For the interleaved claim project all rows by the same scalar
linear functional. For each selected label the second row has no
joint fit on its witness, since the folded row does fit there.
A failed interpolation check on \(k+1\) sites gives one nonzero
vector to preserve per label. There are fewer than \(p\) such
vectors, so one functional avoids all their annihilators. The
projected witnesses have the required scalar form. Conversely
repeating rows preserves the explicit lower witness.

## Replay

Run the finite tests from the root of the checkout. The list
bound used at the last step has its own census and proof.

~~~sh
python3 -B scripts/probes/probe_first_half_quotient16.py
~~~
