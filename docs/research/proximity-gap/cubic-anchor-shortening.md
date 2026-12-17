# Cubic MCA through pairs and triples of fixed sites

The later [common-pair argument](cubic-pair-closure.md) lowers the uniform
bound to **63** and proves a sharp pair bound of 15. The earlier estimates
below provide its deletion table and geometric reductions.

On every injective grid of sixteen sites over any field, at eight errors
there are **at most 66 projective bad labels** for degree below four.
This works at every positive finite width. On smooth sixteen-site cosets
there are **at most 65** in characteristic zero or under the guard
$p^b>2^{160}$ with $b=|\langle p,-1\rangle|$ in the units modulo 16.
The first four sections improve the [uniform bound of 71](sixteen-cubic-coupled-gram.md)
without characteristic restrictions. Sections 5 and 6 improve the
[joint matching bound of 67](sixteen-cubic-joint-matchings.md) under
its original guard.
The [29-label example](sixteen-cubic-double-extra.md) remains a lower
bound where its characteristic and smoothness conditions hold.
At tolerance $2^{-128}$ this gives safety through eight errors for
budgets 65 and 66 in the guarded range, and budgets 66 through 70
relative to the previous uniform theorem. The exact maximum is open.

This is a **written argument with integer verification** for #4785.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/CubicAnchorShortening.lean)
proves general shortening, exact compatibility of two restrictions,
the child count, uniform long-support and weak-family arithmetic,
the Cauchy bound for covered pairs, the Fano coordinate obstruction
and two exterior counts. The geometric extraction and finite classifications
remain outside Lean.
No production-length endpoint follows.

Choose one witness per distinct projective label, using its full hit set
of size at least eight. A head is the pair of cubics interpolating both
rows on four sites. Its core is its full simultaneous agreement set.
Each selected decoder through those four sites is the corresponding
linear combination of that head. Keep all labels, including infinity.
A bad decoder must have a hit outside its core by nonjointness.
Distinct labels through one head have disjoint hits away from the core.
Two distinct heads have at most three common sites.

## 1. Exact shortening

For an anchor C of b<k distinct evaluation sites, interpolate each received row there by degree <b, taking zero if b=0. Write Iu,Iv for the two interpolants and W for the product of the b linear factors. Away from C use rows (u-Iu)/W and (v-Iv)/W. For every [s:t] represented through C the decoder P has P-sIu-tIv divisible by W, giving a decoder of degree <k-b. All hits away from C are preserved both ways. A joint explanation on the original set likewise shortens in both coordinates, and any residual joint explanation lifts by multiplication and addition of the interpolants. The support with C included is therefore nonjoint precisely when its complement of C is nonjoint after shortening. This proof also handles [0:1] and holds componentwise for vector messages. If scalar arguments are needed, scalarize with a transcendental generic linear form as in the existing proofs, retaining all hits and detecting noninterpolability using one discrepancy vector after interpolating on k points. This works over an extension but the upper bound is field-uniform. Shortening at a second disjoint anchor equals shortening at the union, since the earlier interpolant plus W times the new one has degree below the combined anchor size and matches at every anchor site.

With x_C counting selected full supports containing C, the sum of x_{C+i} over sites i not in C is the sum of |E|-|C| over those supports. More generally the sum over all r-site additions is the sum of binom(|E|-|C|,r). This gives the usual nested integer recurrence x_C ≤ floor(sum_i x_{C+i}/(t-|C|)) if all supports have size at least t. Full length categories can be retained exactly. Shortening takes every relevant k-site head to its (k-b)-site counterpart and reduces its full joint core size by b, by the two-coordinate lifting argument.

## 2. Pair restrictions of any weak subfamily

Weak means every four-site head of every selected support has full core size at most six. After shortening at a pair C each retained support has at least six sites out of fourteen. Every joint affine line determined by two sites within a support has at most four sites in its full core. It suffices to consider lines represented by such pairs. Labels through two sites are sections of their unique joint interpolant. They contain that full core, while all their fresh hits away from it are disjoint since two distinct projective directions there would force simultaneous agreement. A line of size 2,3,4 initially contains at most 3,3,5 selected labels.

Delete all sections of a longest relevant line and all sites on that line. Each other support loses at most one site. At each step define a relevant line by a pair of residual sites occurring in some remaining support, using the original affine pair and restricting its full core to the remaining sites. Every such surviving line was relevant before the deletion. Its size can only decrease. A line with current size d has at most floor((N-d)/(s-d)) sections if d<s, for N remaining sites and s required residual hits. This follows by disjointness of residual fresh hits.

During this process **any residual line of size three costs at most three labels**. If its original size was three this is immediate. Otherwise one site was deleted when that line still had size four. By maximality the deleted block then had size four. Each remaining section of the line uses its one shared site and cannot hit the other three sites of that block. This leaves at most 14-4-3=7 available fresh sites for the original four-core, needing at least two per label. The same statement holds even after further deletions. A residual line of size four still costs at most five.

If there is no four-site line at the start, each site belongs to at most floor(13·3/5)=7 supports. Thus x_C ≤ floor(14·7/6)=16. If there is such a line, delete it at cost ≤5 and consider (N,s)=(10,5). The following table gives upper bounds by current largest line size, using longest-first deletion.

| (N,s) | 2 | 3 | 4 | maximum |
| --- | ---: | ---: | ---: | ---: |
| (3,3) | 1 | 3 | – | 3 |
| (4,3) | 4 | 3 | – | 4 |
| (6,4) | 5 | 3+3 | 5 | 6 |
| (7,4) | 7 | 3+4 | – | 7 |
| (10,5) | 9 | 3+7 | 5+6 | 11 |

The d=2 column uses floor(binom(N,2)·floor((N-2)/(s-2))/binom(s,2)). Deleting a 4-line at (6,4) leaves fewer sites than required. States reached after deleting a 3-line only allow subsequent sizes ≤3. This proves x_C≤16.

Consequently there are at most $\lfloor120\cdot16/28\rfloor=68$
weak labels. **If a relevant four-line exists**, equality $x_C=16$
in this local bound requires $5+5+6$. The first two lines are disjoint
and have full size four. Each uses five supports with disjoint fresh
pairs partitioning its ten outside sites. Lifting back, the two
six-cores meet exactly in C and each has five full eight-site sections.
Without a four-line this argument gives no such equality conclusion.

### Marked pair restriction

Suppose our weak subfamily consists of outsiders meeting a given marked
seven-core in at most three sites. If C touches it, mark six of the
remaining sites with at most two hits per label. When C hits twice,
keep all five remaining marks and add any other site. We prove
$x_C\le14$. With no four-line the eight unmarked sites have at most
seven hits each and every label needs four, as desired.

Suppose there are at least fifteen labels and delete a four-line.
At least four labels are deleted by the table. A four-line with four
or more sections has at most one mark, since with two marks it needs
eight fresh unmarked sites and has only six. More marks are impossible.

* A second four-line again has at least four sections by the table.
  The six residual sites therefore have at least four marks. A remaining
  label needs both unmarked sites, leaving at most five labels through
  that pair. To reach fifteen requires three groups of five. The last
  group has an original four-line through the two unmarked sites.
  This line cannot meet either of the first two. Otherwise the fresh
  pairs through that earlier line cover the three sites of the new line
  outside it. A section hitting one of them contains both lines, hence at
  least seven sites, whereas each of five sections has exactly six.
  The third four-line must therefore contain at least two marks, impossible.
* Without a second four-line the table forces exactly five deleted
  sections, followed by three sections through a triple and seven
  remaining labels. That triple has at most one mark. With two marks its
  three sections need six fresh unmarked sites among the seven left, of
  which at least three are marked. Thus at most three sites are unmarked
  among the seven. If all residual lines have size two, every unmarked
  pair serves at most two labels, giving at most six. Otherwise a triple
  costs exactly three by the table. Again it has at most one mark, as
  with two marks each section needs a fresh unmarked hit among at most
  two. Four residual labels now need three hits on four sites with at
  most one unmarked. A residual triple permits only three labels.
  With lines of size two, pairs through the unique unmarked site have
  capacity six and must supply eight hits counted with that site.

## 3. A coupled count using triple anchors

Assume 67 weak labels exist and retain exactly 67. All subsequent
multiplicities refer to this subfamily. Let $u$ count the relevant
six-cores and $v$ those with five sections, called saturated. Each
saturated six-core meets **any** other six-core in at most two sites.
At three common sites a fresh pair would reach a fourth site, forcing
a full eight-support to contain both cores and hence at least nine sites.
By the [critical-core count](sixteen-cubic-coupled-gram.md#4-twelve-critical-six-cores-are-impossible),
$v\le11$.

The deficit from the pair bound is at most $120\cdot16-67\cdot28=44$,
before paying $\binom m2-28$ for each longer support of size $m$.
An anchor pair in exactly one saturated core has a relevant four-line.
It cannot attain 16 since that requires two saturated cores. At least
$15v-2\binom v2$ pairs belong to exactly one saturated core, so $v\le3$.
If there are five or more relevant six-cores, choose five including all
the saturated ones. They cover at least $75-3\binom52+2v$ pairs by
inclusion-exclusion, since ordinary intersections cover at most three
pairs and every saturated intersection covers at most one. At most
$\binom v2$ pairs can then attain 16 among the covered ones. This exceeds
the available deficit, giving $u\le4$.

### A price at one triple

Fix a triple of sites and shorten again, leaving dimension one and
thirteen sites. Write $m$ for the label count through the triple.
Sites with identical shortened row pairs form classes. A witness
contains a whole class whenever it hits one member. Distinct labels
share at most one class, since independent projective directions
determine one pair of values. A used class has size one, two or three,
as it lifts to a core of size four, five or six. Its multiplicity $r$
is at most three, three or five respectively by disjoint fresh hits.
Count unused sites as singleton classes of multiplicity zero.

Let $D$ and $T$ be the multisets of multiplicities of the used
double and triple classes respectively. The key local inequality is

$$
 6(m-5)\le
 \sum_{r\in D}\binom r2+2\sum_{r\in T}r
 +4|T|.                                    \tag{1}
$$

Here are complete instructions for the finite check. The case $m\le5$
is automatic. Enumerate the nondecreasing lists $T,D$ and the
singleton list $S$ with the stated ranges and
$3|T|+2|D|+|S|=13$. Reject multiple triples with a saturated one, by
the preceding intersection argument. Require at least $5m$ total
incidences weighted by class size. The sum of $\binom r2$ over all
classes **without** size weights is at most $\binom m2$.

For $T=(r)$ the other $q=m-r$ labels need at least $5q$ hits among
the other ten sites. Write $5q=10b+c$ with $0\le c<10$.
Their total pair intersections, counting sites, reach at least
$10\binom b2+bc$ by integer balancing. Each pair shares at most
two sites. Hence at least
$L=10\binom b2+bc-\binom q2$ pairs share a double class.
The $r$ triple users occupy at least $2r$ of the ten sites disjointly.
At most $5-r$ double classes can therefore be untouched by them,
contributing at most $3(5-r)$ outsider pairs, allowing even three
outsiders on a single double. Each remaining shared double has one
triple user and two outsiders, paying three in (1) for one outsider
pair. Consequently we can require
$$
 \sum_{j\in D}\binom j2\ge L+2\max(0,L-3(5-r)).
$$

Of 3,097 surviving histogram tests, two fail the proposed inequality.
Both have $m=7$, no triple classes and exactly 35 incidences.

| D | S |
| --- | --- |
| 2,3,3,3 | 2,2,3,3,3 |
| 2,2,3,3,3 | 3,3,3 |

Neither is realizable even as a row incidence pattern. To reproduce,
place each class of multiplicity $r$ on any $r$ of the seven rows,
giving every row on it the class size. Reject repeated unordered row
pairs between classes and any row exceeding five. The first subset can
be fixed by permuting rows, and for identical types take strictly
increasing subsets since all classes here have multiplicity at least
two. Neither recursion reaches seven sums of five.

An independent exclusion is short. In the first profile all 21 row
pairs must occur. The three classes of multiplicity two are edges of
a triangle, since all other pair contributions at each vertex are even.
Each row outside the triangle lies in three classes and needs two
of the three double classes of multiplicity three. Thus those classes
contain eight of their nine incidences outside the triangle. Two
of them would share at least two of the four outside rows. In the
second profile every row requires an odd number of singleton classes.
Their nine incidences force one row to lie on all three. It already
shares a class with each of the six other rows and needs another
double class, all of which have multiplicity at least two.

### Summing the inequality

Sum (1) over $\binom{16}3=560$ anchors. The left side is
$6(\sum_E\binom{|E|}3-2800)$. Each five-core of multiplicity $r$
costs $10\binom r2$, at most ten per user since $r\le3$.
Each six-core of multiplicity $r$ costs $20(2r+4)$, or forty per
user plus eighty once. A core contributes at each triple inside it,
with the same section multiplicity at every such triple.

On a support of size eight there are at most eight five-cores. Their
complementary triples meet in at most one point by the three-site
intersection bound on distinct cores, so each site lies on at most
three triples. If a six-core occurs it is unique. Each five-core uses
both sites outside the six-core and three inside it. The inside triples
meet in at most one and thus number at most four by the same degree
count on six sites. Either case costs at most 80 per short support.
A support of size $m>8$ containing $r$ six-cores costs at most
$$
 40r+10\left\lfloor(\tbinom m4-15r)/5\right\rfloor
$$
since different heads use disjoint four-subsets.

Enumerate $0\le v\le3$ and $v\le u\le4$. For every multiset of at
most five lengths $9\le m\le16$ require
$$
 15u-3\binom u2-\binom v2+\sum_m(\tbinom m2-28)\le44 .
$$
The first terms reserve one deficit for every pair in any relevant
six-core except possible intersections of saturated cores. Complete
the 67 rows with eights. For each of these 55 tests the left side of
the summed (1) exceeds the upper just proved, including $80u$ once
and maximizing independently over $0\le r\le u$ per long support.
The minimum excess is 32. This proves **at most 66 weak labels**.

There is a second way to finish this sum. No length exceeds twelve,
since $\binom{13}2-28>44$. For $9\le m\le12$, $0\le r\le u\le4$
the displayed long-support price is at most
$$
 80+6\left(\binom m3-56\right)+{\bf1}_{m=9}(4+10u).
$$
Writing $n_9$ for the number of nines, the pair reserve gives
$8n_9+15u\le47+3\binom u2$. For $u=0,1,2,3,4$ the respective upper
bounds on $n_9$ are $5,4,2,1,0$. In every case
$$
 80\cdot67+80u+(4+10u)n_9+32\le6(67\cdot56-5\cdot560).
$$
The length terms cancel, leaving a contradiction. These two arithmetic
steps are the Lean theorems `long_price` and `weak_slack`.

## 4. Rich heads

A rich head has at least seven simultaneous hits. Remove sections of
all such heads, leaving a weak family of outsiders. Each outsider has
at most three hits in each marked seven-core by polynomial uniqueness.
A rich head contributes at most nine bad labels from its fresh sites.

* **One head.** Every outsider hits at least five of nine exterior
  sites. Their pairs give at most $\lfloor36\cdot16/10\rfloor=57$
  outsiders.
* **Two heads.** Write $t$ for the intersection size of the marked
  cores. Price a pair in opposite exclusive cells by 8, a pair between
  an exclusive cell and the exterior by 9, and a pair within the
  exterior by 20. Every eight-mark meeting each core at most three
  times pays at least 200. The verifier checks all literal subsets
  for $0\le t\le3$. By the marked pair restriction the total is at
  most $14(8(7-t)^2+18(7-t)(2+t))+320\binom{2+t}2$.
  When $t=3$ the two heads differ by a constant pair times the cubic
  vanisher. Sites in either core outside the intersection therefore
  supply only one common projective direction to the other head.
  At most five sites lie outside their union, giving at most
  $1+2\cdot5=11$ labels together. Otherwise allow eighteen.
  These bounds give at most 66 in total.
* **Three noncollinear heads, or three collinear heads with nonconstant
  reduced direction.** Use the [thirteen stencil rows](sixteen-cubic-anchored-prices.md#site-populations-and-the-complete-certificate-table).
  If a marked pair intersection has size three, there are at most
  $44+11+9=64$ labels. For other rows the maximum outsider price is
  37 except at cell vector $(0,4,4,1,4,1,1,1)$. Here use the
  [Gram test](sixteen-cubic-coupled-gram.md#6-rich-heads-and-the-global-theorem)
  averaging the three orbits obtained by permuting the heads in
  $(0,2,2,1,3,0,0,0)$. Its squared norm is $11885/5664$.
  The six eligible eight-mark orbits have inner products either that
  value or $26135/11328$, as verified by hypergeometric convolution
  and by literal subsets. Since the upper energy is at most
  $(8595/118)M$ for $M$ outsiders, Cauchy gives $M\le34$.
  Larger supports average over eligible marks. Adding 27 suffices.
* **Other configurations.** Keep the cases and bounds of the
  [coupled Gram proof §6](sixteen-cubic-coupled-gram.md#6-rich-heads-and-the-global-theorem),
  including the all-constant-direction case on 13 or more zero sites.
  The only remaining bound above 66 there is a constant-direction
  triple on twelve zero sites with a transverse fourth head. The
  marked triple has three singleton and nine double sites.
  The transverse core contains all four exterior sites. If an outsider
  eight-mark hits $x$ exterior sites, $x\le3$. Its remaining sites
  contribute at least $2(8-x)-3$ to the three core hit counts, at most
  nine. Thus $x=2$ or $3$, and $x=2$ forces all three singletons.
  At most 14 labels can use that alternative by a singleton pair.
  Exterior pairs serve at most fourteen each because of the transverse
  head. Consequently there are at most
  $\lfloor(6\cdot14+2\cdot14)/3\rfloor=37$ outsiders. These and
  the earlier 22 head labels suffice.

## 5. A guarded bound of 65 for weak families

Now assume the coset and characteristic conditions in the introduction.
The [two local matching certificates](sixteen-cubic-matching-prices.md#1-two-local-certificates-and-their-characteristic-transfer)
will be the only uses of smoothness. Take **66** weak labels.
Call a length-eight support short and any other long. We need the
stronger version of (1)
$$
 6(m-5)\le \sum_{r\in D}\binom r2+\sum_{r\in T} A_r,\qquad
 (A_1,A_2,A_3,A_4,A_5)=(0,2,8,12,12).
$$
The identical 3,097 histogram tests give the identical two exceptions.
Both versions of the histogram verifier check this stronger statement.

### Covering pairs by the most used six-cores

A six-core is critical when it has at least four short sections.
Each of its disjoint fresh pairs has two sites outside the core.
If another six-core met the first in three sites, one of those pairs
would hit the other core again and force it inside an eight-support
containing the first. This is impossible. There are at most eleven
critical cores by the same [twelve-core exclusion](sixteen-cubic-coupled-gram.md#4-twelve-critical-six-cores-are-impossible)
as before. Use the counts

* $p$ critical cores, of which $v$ are saturated with five sections,
* $q$ further six-cores with at least three sections, of which $w$
  have four. Each of those $w$ needs at least one long section.

The count $p$ in this section is unrelated to the characteristic.
No six-core with five sections has a long one by disjointness.
Also $15(p+q)\le\binom{16}4$ since distinct heads have disjoint four-subsets.

Let $R$ be the number of anchor pairs covered by these $p+q$ cores.
At a covered pair with no saturated core, the deletion argument
in §2 costs at most four for the first four-line, then at most ten.
Indeed every second four-line also costs at most four, and the two
smaller branches of the $(10,5)$ table already give at most ten.
Thus such a pair loses at least two from sixteen. With just one
saturated core it still loses at least one. Summing gives a loss
of at least $2R-15v$. Counting singly saturated pairs separately
gives the lower bound $v(16-v)$ from §3.

Critical cores alone cover at least $15p-\binom p2$ pairs. Keep those
cores and any $i$ of the $q$ others. Their pair degrees have sum
$B=15(p+i)$. Their sum of squares is at most
$B+2(\binom{p+i}2+2\binom i2)$, since two cores have at most one
pair in common unless both are noncritical, in which case at most
three are common. Cauchy gives a lower bound on $R$ for every $i$.
The verifier uses the maximum
$$
 R_0=\max\left(15p-\binom p2,\
 \max_{\substack{0\le i\le q\\ p+i>0}}
 \left\lceil\frac{B^2}{B+2(\binom{p+i}2+2\binom i2)}\right\rceil\right)
$$
with an empty inner maximum contributing zero. For the multiset of long
lengths $L$, we therefore require
$$
 \max(2R_0-15v,\ v(16-v))+\sum_{m\in L}\left(\binom m2-28\right)
 \le 120\cdot16-66\cdot28=72.                                      \tag{2}
$$
There are at most nine long rows and each has length at most fourteen.

### Charging five- and six-cores together

Summing the strengthened triple inequality costs at most ten per
five-core user and $20A_r$ per six-core with $r$ users. By the first
matching certificate a short support without a six-core has at most
seven five-cores. Use a baseline of 70 per short support. Around a
single six-core with $s$ short users, the second matching certificate
bounds the sum of their five-core counts by
$(W_0,\dots,W_5)=(0,4,7,10,13,15)$.
The total excess attributed to the six-core and these short users is
$$
 20A_r+10W_s-70s \le
 \begin{cases}
  20(r-s)&r\le2,\\
  50+40(r-s)&r=3,\\
  90+40(r-s)&r=4,\\
  40&r=s=5.
 \end{cases}
$$
No short user can belong to two six-cores. The constant terms sum to
$90p-50v+50q+40w$, leaving a cost of at most 40 for each long membership
in a $q$-core and 20 for each other long membership.

On a support of length $m=9,10,11,12,13,14$ the number of six-cores
is at most $K_m=3,7,16,33,47,66$, respectively. For the first three
lengths their complements have disjoint sites, pairs or triples,
respectively, by the at-most-three intersection bound. For larger
lengths count disjoint four-subsets of cores. With $r$ six-cores
the number of five-cores has upper bound
$$
 B_m(r)=
 \begin{cases}
 \lfloor(84-19r)/4\rfloor&m=9,\\
 \lfloor(\binom m4-15r)/5\rfloor&m\ge10 .
 \end{cases}
$$
For nine sites, the complements of the five-cores are four-sets sharing
no triple, each meeting every complementary three-set of a six-core
in at most one site. Each such three-set forbids
$1+6\binom32=19$ triples. Those forbidden lists are disjoint.

Put $k_m=\min(q,K_m)$. If a long support uses $i$ of the $q$ cores
and $j$ other six-cores, its cost is at most
$10B_m(i+j)+40i+20j$. Increasing $j$ costs at least three five-core
slots each time, so it suffices to maximize at $j=0$. Relative to
the baseline of 70 and the extra left side of the triple inequality,
each long support therefore saves at least
$$
 H_m=70+6\left(\binom m3-56\right)-
     \max_{0\le i\le k_m}\left(10B_m(i)+40i\right).
$$
This signed quantity can be negative. We retain its full value.

Enumerate $0\le v\le p\le11$, $0\le w\le q\le\lfloor\binom{16}4/15\rfloor-p$
and all the multisets $L$ satisfying (2). Keep
$$
 w\le\sum_{m\in L} k_m,\qquad
 4p+v+3q+w\le66-|L|+\sum_{m\in L} k_m
$$
by counting memberships among the $p+q$ cores. The 340 remaining cases give
$$
 90p-50v+50q+40w-\sum_{m\in L} H_m \le742
 <756=6(66\cdot56-5\cdot560)-70\cdot66 .
$$
The maximum in this relaxation occurs at $(p,v,q,w,L)=(10,10,5,3,(9))$
with $R_0=107$. This contradicts the summed triple inequality and proves
**at most 65 weak labels** under the guard.

## 6. Rich families at 65

The following refinements need only odd characteristic. Work with scalar
rows after generic projection. If a head contributes all nine distinct
labels it has precisely seven core sites. Subtract its interpolants.
The received vectors vanish on those seven marks. The nine exterior
vectors are nonzero and have distinct projective directions since each
supplies one of the nine labels.

### At most one collapsed pair

Shorten on any triple $T$ of exterior sites. Two marks give the same
shortened vector exactly when there exists a cubic pair through $T$
vanishing at both marks. Factor out the monic quadratic $Q$ with these
two roots. The remaining affine pair has independent components since
the directions on $T$ are distinct.

There is at most one such $Q$. Indeed, any two resulting affine pairs
have determinant of degree at most two with three roots. Their coefficient
matrices are invertible and proportional, since a projectivity of a line
fixing three distinct points is the identity. Thus the two quadratics
are proportional on $T$ and hence identical by degree and monicity.
In particular no three marks can collapse together.

### One rich head

If the head contributes at most eight labels the 57 outsiders in §4
suffice. Otherwise split the outsiders into $s$ using exactly five exterior
sites and $\ell$ using more. The first group has exactly three marks
and eight hits. For fixed $T$, each of its labels through $T$ imposes an
affine line on shortened vectors, since the residual decoder is constant.
Distinct labels have distinct line directions.

If all seven mark vectors are distinct, every line uses three of the
seven points and no pair is repeated. Seven such lines would use all
21 pairs and give the Fano plane. To see the obstruction, choose a
noncollinear triangle as projective coordinate vertices. Its three
remaining side points have coordinates
$(a,b,0),(c,0,d),(0,e,f)$ with the displayed letters nonzero. The
opposite cevians contain the seventh point $(x,y,z)$ off every side.
Indeed, the third point on a cevian cannot be any of the other side
points, by uniqueness of the line through a pair. The three side points
must themselves be collinear by the remaining pairs. Concurrency
gives $ade=bcf$ whereas collinearity gives $ade+bcf=0$, impossible in
odd characteristic.

If two marks collapse, lines avoiding their common point use triples
on the five remaining marks with no repeated pair. There are at most
two since their complementary pairs are disjoint. Lines through the
collapsed point use its full class of at most three sites by weakness.
If it has size two the users need three disjoint fresh hits each on
eleven sites. If it has size three, at most five users are possible,
with five forcing a saturated six-core containing $T$, the two marks
and one further exterior site.

Thus at most six short outsiders use $T$ except for at most one extra
per triple in the exterior part of such a saturated core. There are
at most eleven saturated cores, each exception-producing core covering
four such triples. Counting exterior pairs and triples respectively gives
$$
 10s+15\ell\le36\cdot16,\qquad 10s\le6\cdot84+4\cdot11.
$$
Hence $s+\ell\le56$, giving at most 65 labels in total.

### Remaining rich cases

For two heads, only intersection size two in §4 could give 66.
This requires nine labels from each head, so both cores have size seven.
Of the sixteen sites, four lie outside both, five are exclusive to
each head and two are common. Each outsider uses at least two of the
four exterior sites. With exactly two it must use three sites in each
exclusive cell and no common site. Fix its triple in the second exclusive
cell and shorten there. The common pair of marks of the first head
collapses by the interpolants of the second. By uniqueness, the five
exclusive marks of the first head stay distinct. As above at most two
lines use triples of these five. Thus at most $2\binom53=20$ rows use
exactly two exterior sites. Every other row uses at least three exterior
pairs, so 48 rows would need at least $20+28\cdot3>6\cdot16$.

For three heads the thirteen-stencil and Gram cases in §4 already give
at most 64. In the [constant-direction cases](sixteen-cubic-anchored-prices.md#any-number-of-constant-direction-rich-heads),
only fourteen zero sites could still give 66. Every finite outsider
there must use both exterior sites, so the pair bound gives at most
sixteen. At most eight old cubics give two finite labels apiece and
infinity contributes at most one. All other cases in §4 have bound at
most 65. This proves the **guarded global bound of 65**.

## A common-pair check at saturation

The [fifteen-label example](saturated-cubic-pair.md) realizes three
six-cores simultaneously, each carrying all five sections. It includes
the locator checks on the original grid and on two restrictions. The
[29-label control](locator-pencil.md) gives a separate pencil of rank
four. The two failed histograms in §3 cannot reach this test because
they fail already as row incidences.

## Reproduction

Run with assertions enabled because the prior certificates use them.

```sh
python3 -B scripts/probes/probe_cubic_anchor_shortening.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/CubicAnchorShortening.lean
```

The [verifier](../../../scripts/probes/probe_cubic_anchor_shortening.py)
reconstructs the [two outside decoders](sixteen-cubic-double-extra.md)
over $\mathbb F_{65537}$ and checks all 29 labels through each applicable
anchor. It independently replays the triple prices by grouping classes
by their multiplicity frequencies, the two-head invoice by cell counts,
and the three-head certificates by literal subsets. It tests successive
shortening at dimensions two, three and four
in characteristics 17, 97 and 65537, including the projective point at
infinity. These are checks of the algebra on actual pairs. The uniform
proof uses no inference from small characteristics. For §5 the verifier
reruns both matching certificates, including 369,600 minor tests and
the two independent matching algorithms. For §6 it enumerates all
30 labeled seven-point triple systems and checks the incidences used in
the coordinate obstruction.
