# Dispersion under replacement of a physical hit

Use the [overlap theorem](list-overlap.md) setup. On $256h=2^{30}$
physical sites take $M\ge B$ distinct scalar polynomials of degree
below $32h$ with at least $34h$ agreements each. Here $B$ is the
minimum sponsor budget. Call a sublist dispersed if the index of
its difference-ratio field is at most $32h/37$. A line or a singleton
is nondispersed. Mark exactly $34h$ hits $S_F$ per message $F$.
For a site set $J$ write
$$
 L(J)=\{F:F(x)=W(x)\text{ for all }x\in J\}.
$$
This includes **all actual hits**, even unmarked ones. The marks are
used only to sample the sets.

**Theorem.** Unless the whole list has the classified degree-$h$
power or reflection parameter, at least one of the following holds,
with $I=2^{69}$.

* Some set of **32 physical sites** gives a dispersed $L(J)$ of size
  above $I$.
* For uniform $F$ and then a uniform **17-element subset** $J$ of
  $S_F$, the probability that $L(J)$ is dispersed and has size above
  $I$ exceeds $1/1000$.

The second case gives more than $2^{402}$ distinct 17-site sets,
since $\binom{34h}{17}>1000\cdot2^{402}$. Each set has probability
at most $1/\binom{34h}{17}$. In either case one can prescribe 17
sites with over $I$ dispersed survivors. In the first case take
any 17 of the 32, since a larger sublist still has low index.

### The idea

If a small sample consistently identifies a large structured
family, replacing one site of the sample should almost never change
which family is identified. This lets us hide one hit from the
choice of parameter and still test that hit in the chosen parameter.
A single extra hit suffices for **all** the replacements. All the
comparisons are made on the same 18-site set, so the loss from a
small intersection is paid just once.

If another message hits many sites with exactly the same prediction,
the sample can be enlarged cheaply. The absence of this possibility
forces the large families to use substantially disjoint parts of
the physical grid. Deleting a region used by one leaves almost all
the agreements of the other families intact. The interpolation
clock bounds are much stronger on this shorter grid.

## 1. A common prediction has a physical support

Suppose both conclusions fail. As in the overlap argument, take
inclusion-maximal nondispersed sublists, called families. Distinct
families intersect in fewer than $I$ members. Indeed the
[intersection calculation](list-overlap.md#intersections-and-punctures)
gives the stronger upper bound $580885640253057691820<2^{69}$,
and the ordinary recurrence at index at least $2h$ is even smaller.

Consider just families of size above $I$. Each has parameter degree
$d=th$, $32/37<t<2$, with $q\le36$, and representation
$F=A+CD^q f(R)$ as in the [parameter extraction](list-projective-blocks.md).
Choose parameter coordinates finite at the grid. Partition the sites
where $C\ne0$ according to the pair consisting of the parameter
label and the predicted value of $f$. A member hitting one site
of a class hits the whole class. Also include one class comprising
all the sites where $C=0$ and $A=W$. Ignore sites where nobody hits.

A class is **popular** if more than $I$ members of that family hit
it. It is **broad** if it contains at least $h/16$ sites. Define
$m_Ah$ to be the total size of the broad popular classes of family
$A$, using the family name as a subscript.

Every outsider hits at most 31 sites of any popular class. Indeed
32 such sites would have over $I$ survivors, including the outsider.
By our assumption these survivors lie in some maximal nondispersed
family. That family would intersect the first in more than $I$
members, impossible. Thus broad popular classes of different families
intersect in at most 31 sites, since each has a supporter outside
the other family.

Write $Z=\sum_A m_A$. There are at most $16Z$ broad popular
classes. Cauchy applied to the multiplicity with which the sites
are covered gives
$$
 (Zh)^2\le256h\big(Zh+31(16Z)^2\big),\qquad
 Z\le\frac{256}{1-256\cdot31\cdot16^2/h}<497. \tag{1}
$$

## 2. A sample usually finds a family with positive $m_A$

We use this statement twice. Take a sublist of size $L$ and
retain $b$ marked hits per member among $n'$ available sites,
where either
$$
 (n',b,L)=(256h,34h,M)
 \quad\text{or}\quad
 n'=186h,\quad b=34h-41943,\quad L\ge0.14M.
$$
When using the second row we will exhibit the sublist and sites.
The survivor lists $L(J)$ and families are always computed in the
original problem.

Take a uniform member of the sublist and sample an ordered sequence
of 18 distinct retained hits uniformly. For the 17-element sets
obtained by omitting one of the 18 entries, the probability of
a dispersed list larger than $I$ for any **one** specified omission
is at most
$$
 \gamma=\frac{M}{1000L}\frac{\binom{34h}{17}}{\binom b{17}} .
$$
This follows by comparison with the original marked sampling.
Put $e_j=I\binom{n'}j/(L\binom bj)$. The probability that the
18-site list has size at most $I$ is at most $e_{18}$ by counting
the possible supporting messages per set.

Give any nondispersed 17-site list of size above $I$ the identity
of its unique containing family as its color. Except for an event
of probability at most $18\gamma+e_{18}$, all 18 sets have a
color and all colors agree. They contain the same 18-site list
of more than $I$ members.

Consider the first 17 entries. We bound the probability of a common
color $A$ with $m_A=0$. Every observation in these entries is
popular in $A$, since all the members of the corresponding survivor
list support it. In particular each such observation belongs to
a class of size below $h/16$.

For entry $i$, condition on the sampled message and on the other
17 entries including the spare one. These specify the color of
the set omitting entry $i$, if it has one. When this color is
$A$ with $m_A=0$, the chance that entry $i$ uses a narrow popular
class from a previous entry or the constant class is at most
$i h/(16(b-17))$. A hit in a parameter label always uses the same
predicted value for the sampled message. We can impose this bound
before testing whether the colors coincide. Summing for $i=1$
through 17 costs $153h/(16(b-17))$.

It remains to bound the probability of 17 distinct variable
observations at distinct labels of a color with $m_A=0$. Fix
the set $J$ of the first 17 sites. Its color if any is fixed.
Among that family's members, those hitting more than $7h$ sites
of unpopular classes number at most $256I/7$, by summing incidences
over the physical sites. Others have at least $b-7h$ retained
hits in popular classes if they belong to the sampled population.
The 17 observations fix 17 scalar values. Interpolating by further
hits takes at most 20 steps since $q\le36$. Before any step we
exclude at most 36 fixed labels and the constant class, costing
less than $37h/16$ hits. Thus ordinary double counting at each
step bounds the remaining population by
$(n'/(b-7h-37h/16))^{20}$. If $q<17$ the fixed observations
already determine at most one member.

After summing over $J$ we have the following upper bound on failure
to obtain a color with $m_A>0$ for the first 17 entries:
$$
 18\gamma+e_{18}+\frac{153h}{16(b-17)}+
 e_{17}\left(\frac{256}7+
 \frac1I\left(\frac{n'}{b-7h-37h/16}\right)^{20}\right).
$$
The two upper bounds are $0.436055,0.414619$, respectively. In
both cases the union of families with $m_A>0$ contains **more than
$0.49L$** sampled members.

## 3. How much grid must a large family use?

Discard from each family the members hitting even one unpopular
site. This costs at most $256hI$ per family. The remaining members
use only popular classes. We give two bounds, including the cost
of the discarded members.

**Full grid.** For $0<m_A\le70$,
$$
 |A|<0.0008m_A B . \tag{2}
$$
For $1/16\le m_A\le1$ remove common zeros using padding as in
the interpolation proof and ignore the broad classes. At step $j$
the remaining hits number at least
$(2+qt-m_A-j/16)h$. Thus an upper bound before restoring discarded
members is
$$
 \prod_{j=0}^q\frac{224+qt}{1+qt-j/16}.
$$
The factors decrease with $t$. Use $t=32/37$ and $1\le q\le36$.
The case $q=0$ was already excluded by the line bound.

For larger $m_A$, take clocks on **individual popular predictions**
on the remaining sites after the common-zero padding, in units of $d$.
We may enlarge the elementary symmetric polynomial to allow selecting
different predictions on the same label. To justify this, first use
only distinct labels in the interpolation count as in the overlap
theorem, then add the other nonnegative terms to its upper bound.
The mass of every class is at most one. The sum of squared masses
is at most
$$
 \frac{m_A}t+\frac{N}{16t}
$$
since narrow classes have mass below $1/(16t)$ and the total mass
is at most $N$. At $t<1$, take $N=295,G=2,q\le36$ in
[the clock bound](list-fibre-clocks.md#3-paying-for-3-with-the-collision-count).
The following upper endpoints and moment caps suffice. The replay
compares to (2) at the lower endpoint in each row.

| Range of $m_A$ | Second moment at most |
|---|---:|
| 1 to 5 | 28 |
| 5 to 20 | 46 |
| 20 to 40 | 69 |
| 40 to 60 | 92 |
| 60 to 68 | 101 |
| 68 to 70 | 103 |

At $t\ge1$ use $N=255,G=1,q\le31$ and second moment at most 86.
This costs less than $0.000002B$ even with discarded members restored.

**Shortened grid.** Suppose $70h$ sites are deleted and consider only
the members of a family losing at most $0.01h$ hits. For $m_A>0$
their count is below
$$
 0.000096m_A B . \tag{3}
$$
At $t<1$ use $N=215,G=1.99,q\le36$. Indeed after the deletion
and then the common-zero padding the mass is $(224-70)/t+q$ or
less. Use moment caps 69 for $m_A\le40$, 103 for $40<m_A\le70$,
and the grid collision bound 139 above 70. For $t\ge1$ and
$m_A\le70$ the full-grid bound just given for that range of $t$
already suffices. For $t\ge1$ and $m_A>70$ the ordinary punctured
bound before restoring discarded members is
$\prod_{j=0}^{31}(154+j)/(1.99+j)$.

## 4. Absorption

From (1), (2) and the first sampling result there must be a family
with $m_A>70$. Delete $70h$ sites from its broad popular classes,
using at most $70\cdot16$ such classes. An outsider loses at most
$31\cdot70\cdot16<41943<0.01h$ hits. If there were $0.14M$ or
more outsiders, we could take them as the second sample population
of Section 2. The resulting coverage exceeds $0.49\cdot0.14M$.
Yet (1) and (3) give less than $497\cdot0.000096B$, a contradiction.

Thus $|A|>0.86M$. The full-grid clocks exclude $32/37<t<1$
already at $0.86B$, and the common-point calculation classifies
every family above $B/3$ with $t\ge1$. Hence this family has a
power or reflection parameter of degree $h$ with at most 257 labels.
Suppose even one outsider remains. Delete its $34h$ marked hits.
After discarding members of $A$ hitting unpopular classes, each
remaining member uses at most one popular prediction per label
and at most one constant class. It loses at most $258\cdot31$
hits to deletion, less than $0.30h$. The
[punctured bound](list-overlap.md#intersections-and-punctures)
of $0.20B$ contradicts the remaining population, which exceeds
$0.86M-256hI$. This proves the theorem.

## Checks

Run `python3 -B scripts/probes/probe_list_overlap.py`.
The [rational replay](../../../scripts/probes/probe_list_overlap.py)
checks the seven-site argument, the family intersection cap,
the two replacement estimates and every interpolation comparison
used here. For the larger exponential arguments the clock replay
squares outward bounds at half the argument. These are written
proofs with arithmetic checks. No bound on all large dispersed
slices has been established.
