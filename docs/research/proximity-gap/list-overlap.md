# When can several large lists share the same received word?

Take the [eighth-rate problem](list-fibre-clocks.md), so that
$n=256h=2^{30}$, the scalar degree is below $32h$, each message
hits at least $34h$ physical sites, and $B$ denotes the minimum
production budget $154095187621958656428822154526901524485$.
Normalize the evaluation coset to the group. All results below
allow arbitrary received symbols at every physical site. Use $K$
for the algebraic closure of the prime field and $u=X^{h/2}$.

A possible route around a classification theorem is to use several
families. The ratio field of their union can have very small index
even when each family has a natural parameter of high degree.
Indeed [one extra message can suffice](list-fibre-clocks.md#5-why-extracting-the-first-scale-can-cost-many-messages).
What prevents this from happening in a very large list?

Here are two answers, with different hypotheses. The first says
that the large families have to share much of the same data.
Even the rational function through which they meet can be
recovered. The second says that genuine dispersion has to survive
simultaneously prescribing seven physical hits. A separate parameter
for each such sublist does not in general bypass the classification.

## 1. A common rational function

Consider any collection of sublists against the same word $W$, each
of size at least $B/3$, whose difference-ratio fields have index at
least $h$. Then each has the form
$$
 F=A_i+C_i(X)D_i(u)^{q_i} f(R_i(u)),\qquad
 \deg f\le q_i,\quad q_i\in\{30,31\},\quad
 \deg C_i<(32-q_i)h,
$$
where the parameters and denominators are
$$
 (R_i,D_i)=(u^2,1)\quad\text{or}\quad(u+c_i/u,u),\qquad
 c_i\in\mu_{512}.
$$

**Theorem.** Either all affine lines $A_i+C_i K(u)$ coincide,
or there is a unique common point $V$ on them. In the second case
$V$ agrees with $W$ on **more than $158h$ physical sites**.
Moreover for each $i$,
$$
 V=A_i+C_i D_i^{q_i}\,\frac{H_i(R_i)}{Q_i(R_i)},\qquad
 \deg H_i\le q_i+r_i,\quad\deg Q_i\le r_i,\quad r_i\le3 .
$$
For a pair of distinct lines one can use $r_i,r_j\le
(32-q_i)+(32-q_j)-1$. In particular two degree-31 families
on distinct lines have pole degree at most **one** in their respective
parameters. The function need not be a polynomial.

### Classification at a third of the budget

Put $t=d/h$ for the index $d$. The [short interpolation recurrence](list-projective-blocks.md#remove-common-zeros)
excludes $q\le29$ at $t\ge1$, so $q=30,31$ and $1\le t<16/15$.
The [collision estimate](list-fibre-clocks.md#1-collisions-outside-the-symmetry-group)
continues to hold up to $t=2$, since $n/(2d)>5$ and $10nd<p$
there. Unless the grid symmetries have order $d$, their normalized
order $s$ is at most $1/2$ by dyadic divisibility. Thus the fibre
masses $w_i$ measured in units of $d$ satisfy
$$
 \sum w_i^2\le(256s+512(t-s)/7+34(t-s)^2)/t^2<174 .
$$
The right side increases with $s$ and decreases with $t$ here.
Apply [weighted interpolation](list-projective-blocks.md#5-a-second-route-with-no-bound-on-the-number-of-blocks)
with $a(x)=(4^x-1)/3$. The Taylor coefficients give
$a(x)\le0.463x+0.537x^2$ on $[0,1]$, so $\sum a(w_i)<212$.
The earlier lower bound of 25 on the weight of each message gives
$M\le212^{q+1}/(25(q+1)!)<B/3$. This forces the full group of
order $d$, whence $d=h$ and the two indicated parameters.

### Clocks on individual predictions

Different physical sites in a single fibre can predict different
values. Run the clocks on these predictions separately. Write
$p_{z,v}$ for the number of sites in the label $z=R(u)$ where
$C$ is nonzero and the word prescribes $f(z)=v$, divided by $h$.
Each label has total mass at most one and their sum is at most
256. There are at most 257 labels, since a reflection on 512 sheets
has at most two fixed points. Define
$$
 S=\sum_{z,v}(2p_{z,v}-1)_+ .
$$
Only the most frequent value in a label can contribute. We claim
$$
 S>208 \text{ for }q=31,\qquad S>232 \text{ for }q=30. \tag{1}
$$

Every message has more than $q+2$ hit units off the zeros of its
multiplier. Trim to exactly that mass. The [arrival identity](list-fibre-clocks.md#2-an-exact-interpolation-identity)
applies with rates equal to each message's retained hit masses by
label. At time $b$ put $A_z(b)=\sum_v(e^{bp_{z,v}}-1)$. Summing
over this family gives
$$
 M\le256\int_0^\infty e^{-b(q+2)} e_q(A_z(b))\,db. \tag{2}
$$
Indeed, for a set of $q$ earlier labels and one distinguished
last label, expand by predicted values. Each choice specifies
at most one polynomial. The retained mass at each label is at
most the mass predicting that polynomial's value there. The sum
of the available masses for the last arrival is at most 256.

The benefit of separating the predictions is that the price of
ambiguity now has a simple formula. Write $w=e^{b/2}$. Convexity
on each of $[0,1/2],[1/2,1]$ gives
$$
 e^{bx}-1\le 2x(w-1)+(2x-1)_+(w-1)^2 .
$$
Thus $\sum_z A_z(b)\le512(w-1)+S(w-1)^2$.
Pad to 257 labels and use
$e_q(A_z)\le\binom{257}q(\sum A_z/257)^q$ by averaging pairs of
entries. If $S\le s$, substitute $t=e^{-b/2}$ in (2), obtaining
$$
 M\le\frac{512\binom{257}q}{257^q}
 \int_0^1 t^3(1-t)^q\big(s+(512-s)t\big)^q\,dt .
$$
The integral equals
$$
 \sum_{j=0}^q
 \frac{\binom qj s^{q-j}(512-s)^j}
      {(q+1)\binom{q+j+4}{q+1}},
$$
by integrating each monomial against $(1-t)^q$. At $(q,s)=(31,208)$
and $(30,232)$ the bounds divided by $B$ are below $0.325712$
and $0.323997$ respectively. Both contradict $M\ge B/3$.

### Two lines must intersect

Choose one most frequent prediction per label and call sites making
this prediction modal. Put $p_z=\max_v p_{z,v}$.
Let $\sigma X=\omega X$ generate the rotations fixing $u$. At
least $\sum_z(3p_z-2)_+$ units of sites have three consecutive
modal sites under this rotation. This follows by the union bound
inside each parameter label. The sum is at least
$1.5\sum_z(2p_z-1)_+-128$ since at most 256 labels have over
half a unit. Thus for two families more than $112h$ starting
sites work simultaneously.

For these starts the matrix with columns $C_i,C_j,A_i-A_j$ evaluated
in the three rows $X,\sigma X,\sigma^2 X$ has determinant zero.
Indeed the two modal predictions are constant over the rows.
The degree is below $36h$, so the determinant vanishes identically.
If $C_i,C_j$ are proportional over $K(u)$, use the same argument
on the first two rows with columns $C_i,A_i-A_j$ to see that the
lines coincide. Otherwise the first two rows of the first two
columns are independent over $K(X)$ since the fixed field is
$K(u)$. Solve the two equations for $v_i,v_j$ in
$$
 A_i+C_i v_i=A_j+C_j v_j .
$$
The third equation holds by the determinant. The last two rows are
also independent, so shifting the solution by $\sigma$ preserves it.
Thus $v_i,v_j\in K(u)$ and the lines meet at one point $V$.

Write $a_i=32-q_i$. In the basis $1,X,\ldots,X^{h/2-1}$ over
$K(u)$, entries of $A_i$ have degree at most 63 in $u$, and those
of $C_i$ have degree at most $2a_i-1$. Solving in two independent
coefficient rows shows that $v_i$ has numerator degree at most
$62+2a_j$ and denominator degree at most $2(a_i+a_j-1)$.
In physical coordinates $V$ therefore has numerator degree below
$35h$ and denominator degree at most $3h$.

Now use just two consecutive modal sites. For each family there
are at least $Sh$ starts giving such a pair, by inclusion-exclusion
inside each label. For two distinct lines there are more than
$(160+24(a_i+a_j-2))h$ simultaneous starts. Fewer than $(a_i+a_j)h$
are roots of the nonzero two-row determinant of $C_i,C_j$. On the
remaining **more than $158h$ sites** the solution is regular by
the two equations, equals both modal coefficients including their
$D_i^{q_i}$ factors, and gives $V=W$ at the initial site.

Any two candidate rational functions therefore agree on more than
$60h$ sites, while their cross product has degree below $38h$.
They coincide. This proves concurrence for the whole collection.
Only the generating rotation is used. Counting every rotation
as though it gave a nonzero determinant would fail when some
nonidentity rotations preserve $C_i/C_j$.

### Recovering the parameter of each family

A solution in the larger field $K(u)$ need not a priori respect
the involution defining $R_i$. The independent starts occupy more
than 316 distinct sheets $u$, since each has $h/2$ sites. On each
of those sheets $v_i$ takes the modal value times $D_i^{q_i}$.
Represent $v_i$ by a coprime homogeneous pair of degrees
$2q_i+2r,2r$ with $r\le a_i+a_j-1$ as shown by the two coefficient
rows. Write $(U,T)$ for homogeneous coordinates. The involution on the
sheets has a linear lift preserving both homogeneous quadratics of
$R_i$. Use $(-U,T)$ for the power map and
$(\sqrt{c_i}T,U/\sqrt{c_i})$ for reflection. The two forms of
the ratio $v_i$ and their transforms give a cross product of degree
at most $66+6=72$. It vanishes wherever a sheet and its mate both
give the modal prediction, since the denominator quadratic of
$R_i$ is preserved as well. More than $2\cdot316-512=120$ sheets do so.

When the cross product vanishes identically, $v_i/D_i^{q_i}$ is
invariant under the involution. Its fixed field is $K(R_i)$ by
degree two. The reduced homogeneous pair representing the descended
fraction with degrees $q_i+r_i,r_i$ pulls back under the two
quadratics to a coprime pair of degrees $2q_i+2r_i,2r_i$ for
$v_i$, since the quadratics have no common root. Thus $r_i\le a_i+a_j-1$.
This also covers the zero solution by taking denominator one.

### Exactly which extra poles can occur for degree 31?

Take two distinct lines above with $q_1=q_2=31$. Either $V$ belongs
to both ambient polynomial spaces $A_i+C_iD_i^{31} K[R_i]_{\le31}$,
or **both maps are reflections** with $c_1^{32}\ne c_2^{32}$.
In the second case, up to separate constant rescalings of the
multipliers, there are independent polynomials $L,M$ of degrees
below $H=h/2$ and a polynomial $G$ of degree below $32h$ such that
$$
 V=G+L/u+u^{64}M,\qquad C_i=c_i^{-32}L+uM .
$$
For every message in family $i$ we then have
$$
 V-F=C_i u^{31}P_F(R_i)
$$
with $P_F$ monic of degree 32. In particular, among concurrent
degree-31 families with the second type of $V$ there are at most
16 distinct directions, since $c^{32}\in\mu_{16}$.

To prove this, use the basis $1,X,\ldots,X^{H-1}$ and homogenize
entries of $A_i$ to degree 63 and $C_i$ to degree one in $(U,T)$.
If either descended denominator has degree one, the corresponding
$v_i$ has reduced homogeneous form $N_i/Q_i$ of degrees 64 and two.
In the two independent coefficient rows above the determinant of
$C_1,C_2$ is quadratic. Cramer's rule makes $Q_i$ equal to that
determinant up to scale. The other description of $V$ must also
have a pole, since no nonzero linear entry of $C_i$ can cancel a
whole quadratic. Thus use a common $Q$ for both descriptions.
Then $C_1 N_1\equiv C_2 N_2\bmod Q$ componentwise.
The residues of $N_1,N_2$ cannot be proportional by a constant.
If they were, coprimality would give proportional linear forms
$C_1,C_2$, contradicting independence.

For each map its homogeneous quadratics span a pencil, and $Q$
belongs to both pencils. Modulo $Q$ the numerator of each
description is a nonzero scalar times the 32nd power of a second
generator of that pencil, by the parameter descent. Equal pencils
therefore fail the nonproportionality test. For the power and
reflection pencils the only common quadratic is $U^2+cT^2$.
But $(UT)^{32}\equiv c^{16}T^{64}$ modulo it, which also fails.

For distinct reflections the only common quadratic is $UT$.
The numerator residues are proportional to
$U^{64}+c_i^{32}T^{64}$ modulo $UT$. Thus $c_1^{32}\ne c_2^{32}$.
Absorb the two nonzero constants in the multipliers. Comparing
the coefficients at the two endpoints now gives the same $L$ and
$M$ for both, and independence follows from that of the multipliers.
Dividing by $UT$ gives the displayed form in the affine chart.
The difference between $N_i$ and $(U^2+c_iT^2)^{32}$ is divisible
by $UT$ within the reflection pencil, which gives the monic
description after subtracting any message.

The exception is algebraically real. For independent $L,M$ as
above, take $A_i=V-C_i u^{31}R_i^{32}$. The two extreme powers
cancel and $A_i$ has degree below $32h$. This constructs the
ambient spaces. It makes no assertion about their populations
against a common word.

There is also a field consequence. For these two families together
the difference ratios generate exactly $K(u,L/M)$. Each family's
ratios generate its stated reflection field and the two fields
together generate $K(u)$ by subtraction of the parameters. A
ratio of two nonzero within-family differences from opposite
families then recovers $C_1/C_2$, hence $L/M$. Conversely all
differences from $V$ have the displayed form, giving the reverse
inclusion. The combined index equals the number of rotations
fixing $u$ and $L/M$ by the cyclic Galois correspondence.

## 2. Dispersion must survive seven physical hits

Return to a full list $\mathcal L$ of $M\ge B$ messages. Mark
exactly $34h$ hits $S_F$ of each message arbitrarily. For a
seven-site set $J$ let $\mathcal L_J=\{F:J\subseteq S_F\}$.
Call a sublist dispersed when its difference-ratio field has index
at most $32h/37$. Treat empty lists, singletons and affine lines
as nondispersed.

**Theorem.** Either the full list has one of the two degree-$h$
parameters of the [clock classification](list-fibre-clocks.md), or
there is a message $G$ with
$$
 \mathbb E_{J\in\binom{S_G}{7}}
 \big[|\mathcal L_J|\mathbf1_{\mathcal L_J\text{ dispersed}}\big]
   >2^{-58} M. \tag{3}
$$
In particular there is then a dispersed slice with more than
$2^{68}$ messages. This is a conclusion about arbitrary physical
hits, without any hypothesis about a preferred partition.

### Intersections and punctures

Call an inclusion-maximal nondispersed sublist a family in this
section. Distinct families intersect in fewer than $2^{70}$ messages.
For a proof, discard the trivial case of an intersection on an
affine line, which has at most 112 members. Use two common messages
as the origin and direction, expressing the families as subsets of
affine lines with coefficient fields $E_1,E_2$. Neither field
contains the other since then the union would be nondispersed.
The common coefficient field for the intersection has index
strictly greater than $64h/37$ by the tower law, since the ratios of
the intersection generate a proper subfield in each.

Here and below write $t=d/h$ for the index in units of $h$.
If $t\ge2$, use the ordinary bound
$\prod_{j=0}^{15}(224+2j)/(2+2j)<2^{67}$.
For $64/37<t<2$ the grid symmetry order in units of $h$ is at most
$1/4$ by divisibility. Thus the second moment bound in Section 1
is below 83, and the clock bound below gives fewer than $2^{70}$
messages.

We also need population bounds if every member of a nondispersed
sublist loses at most $bh$ marked hits on removal of $mh$ grid
sites. After deletion discard $32h-qd$ more sites containing any
remaining multiplier zeros. For $t\ge1$ use ordinary interpolation
on the remaining sites, obtaining
$$
 \prod_{j=0}^{q}\frac{224-m+jt}{2-b+jt}
 \le\prod_{j=0}^{31}\frac{224-m+j}{2-b+j}.
$$
For $32/37<t<1$ use the clock estimate with the same upper
bound on the second moment as before deletion. The cases of lines
or singletons already satisfy the estimates from the unpunctured
count. Here are the inputs to
[the clock integral](list-fibre-clocks.md#3-paying-for-3-with-the-collision-count).
The indicated upper bound on $q$ replaces 36 in both the power
and factorial, and $N_*,S_*,G_*$ bound the mass, second moment
and surplus as before. Use exactly the same mesh and $\theta$.

| Application | $q$ at most | $N_*$ | $S_*$ | $G_*$ | Strict upper bound |
|---|---:|---:|---:|---:|---:|
| Intersection | 18 | 148 | 83 | 1 | $2^{70}$ |
| $m=34,\ b=0.30$ | 36 | 257 | 139 | 1.70 | $0.20B$ |
| $m=57,\ b=0.65$ | 36 | 231 | 139 | 1.35 | $0.063B$ |

The last two rows give the same strict bounds for the ordinary
interpolation estimate at $t\ge1$. The mass bound used in each
puncture row is $(224-m)/t+q$, with surplus $(2-b)/t$.

### How much can an outsider share?

Suppose (3) fails for every $G$. If $A$ is a family and $G\notin A$,
then
$$
 \sum_{F\in A}
 \frac{\binom{|S_F\cap S_G|}7}{\binom{34h}7}
 \le 2^{70}+2^{-58}M<2^{-56}M . \tag{4}
$$
Indeed choose seven marked hits of $G$. A nondispersed slice
through $G$ lies in a family different from $A$, and so contributes
at most the intersection bound. For dispersed slices use the
assumed failure of (3).

In any $R\subseteq\mathcal L$ with $|R|\ge0.6M$ there must now be
a family containing more than $0.10|R|$ of its members. Choose $F$
uniformly from $R$, $J$ uniformly from its marked seven-subsets,
and $G$ independently uniformly from $R$. The expected marked
intersection of $F,G$ in units of $h$ is at least $34^2/256$,
by summing squares of the inclusion probabilities. Write
$K_7=\binom{34h}7$, $D_7=\binom{256h}7/K_7$ and
$m_J=|\mathcal L_J\cap R|$. The probability of $J$ is
$m_J/(K_7|R|)$. Conditional on $J$, $F$ is uniform on that slice
inside $R$.

* The probability of a dispersed slice is at most
  $\sqrt{D_7 2^{-58}M/|R|}<10^{-5}$. Indeed summing the assumed
  failure of (3) over $G\in R$ gives
  $\sum_{J\ {\rm dispersed}}m_J^2\le 2^{-58}M|R|K_7$,
  and we apply Cauchy.
* For each nondispersed slice fix a containing family. For $G$
  outside that family, (4) bounds the conditional expected overlap
  in units of $h$ by
  $6/h+34(2^{-56}M/m_J)^{1/7}$.
  Use $\binom{z}7/K_7\ge ((z-6)_+/(34h))^7$ and convexity.
  The unconditional contribution from outsiders is therefore at most
  $6/h+34(2^{-56}MD_7/|R|)^{1/7}<6/h+1.1$, by concavity of the
  seventh root and $\mathbb E(1/m_J)\le D_7/|R|$.
* If every family had at most a tenth of $R$, insiders would
  contribute at most $32/10+34/B$. Two different messages have
  at most $32h$ common hits. The correction suffices for the
  diagonal since the excess there is at most $2/|R|$.

The sum of these three upper bounds for the expectation is below
$34^2/256$, proving the claim.

### One or three outsiders suffice

Take a largest family $A$, of size above $0.10M$. Suppose it does
not exhaust the list. If $|A|>0.4M$, use any outsider $G$. From
(4) the proportion of the original list lying in $A$ and losing
more than $0.30h$ hits on deleting $S_G$ is bounded by
$2^{-56}(34/(0.30-6/h))^7$. This leaves more than $0.20M$
members of $A$, contradicting the first puncture estimate.

Otherwise apply the preceding claim to the complement. A second
family contains more than $0.06M$ outsiders. Choose three such
outsiders whose marked union has at least $57h$ sites, as follows.
After the first one, choose the second to add at least $13h$ sites.
Retain $47h$ sites of this union and choose the third to add at
least $10h$ sites to those retained. In each step the number of
members of the second family adding at most $bh$ hits to a given
$mh$ sites, for $(m,b)=(34,13),(47,10)$, is at most
$$
 \prod_{j=0}^{36}
 \min\left(\frac{224+v}{2+v},\frac{m}{2+v-b}\right)
 <2^{117},\qquad v=32j/37 .
$$
Omit the second fraction if its denominator is nonpositive. To
verify this, after removing the common zeros with padding as in
the interpolation argument, fixing $q-j$ labels leaves at least
$(2+jt)h$ hits, of which at least $(2+jt-b)h$ are on the specified
sites. One may count either all remaining hits or just those in
the specified set at each step. The first ratio uses the actual
sizes of the fixed labels, each at most $th$, before maximizing.
Both ratios decrease with $jt$, and $t>32/37$. All added factors
for $j>q$ are at least one since $m\ge34$.

On this union the fraction of the original list lying in $A$
and losing over $0.65h$ hits is at most
$$
 2^{-56}\left(\frac{3\cdot34}{0.65-18/h}\right)^7 .
$$
Apply (4) separately to each intersection, subtracting six sites
from each before taking the positive part. The seventh-power
triangle inequality on the three resulting vectors gives the
bound. It is below $0.033$, leaving more than
$0.067M$ messages. Delete any $57h$ sites of the union to contradict
the second puncture bound. Therefore $A$ exhausts the list and the
clock classification applies to the list as a whole.

## Verification and limitations

The [numerical replay](../../../scripts/probes/probe_list_overlap.py)
uses rational bounds for the exponential and the symmetric
polynomials. Run it with
`python3 -B scripts/probes/probe_list_overlap.py`.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListOverlap.lean)
checks the two exponential chords, summation over prediction masses,
the overlap margin, solving an independent pair and shift invariance.
The rest is written mathematics. Section 2 does not exclude a
large dispersed slice, and Section 1 does not give a bound for
one arbitrary quotient word. Neither assertion pins the prize
endpoint.
