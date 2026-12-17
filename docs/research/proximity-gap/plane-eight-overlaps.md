# Eight units of deficit are impossible on the smooth 32-site grid

At dimension two, at every positive finite width, and on every smooth
32-site coset with $1367\le\lfloor q/2^{128}\rfloor\le4959$, the first
MCA failure is **29 errors** and the first list failure is **31 errors**.
The safe radii at tolerance $2^{-128}$ are respectively $[0,29/32)$
and $[0,31/32)$. This adds budget 1367 to the
[preceding interval](plane-seven-overlaps.md).

We prove that **at most 1367** spanned planes contain at least four
of the sites in the geometric reduction. We use the
[line-pencil account](affine-line-pencils.md), the
[local exclusions](tight-plane-exclusion.md) including the Hesse
exclusion, and the new restrictions on
[eleven](plane-eleven-exclusion.md) and
[twelve and thirteen](plane-twelve-exclusion.md) planar sites.
These restrictions apply throughout the required band of budgets
1128 to 1412. The [disjoint argument](plane-eight-disjoint.md) handles
all cases without a meeting between large planes.

## Prices and conventions

Write $M$ for the number of planes, $D=1376-M$. Assume $D\le8$,
so there is no [line with four sites](plane-external-components.md#long-line-extension-through-eight-units).
The fully collinear case already has $M=0$. A triple means a full
three-site line. Call a plane with $x$ sites and $a$ triples an
owner if $(x,a)$ is $(7,6)$ or $(9,10)$. These are the only large
types left by the exclusions. Keep the
[ordinary types](plane-exact-sites.md) and call all remaining planes
exceptions. An ordinary join of two intersecting triples has type
$(5,2)$, a Pasch join has type $(6,4)$. At a seven-owner the three
low sites have degree two and the four high sites have degree three.
Every triple has one low and two high sites. In a nine-owner all
degrees are at least three.

Use the [previous prices](plane-seven-overlaps.md#local-inequalities).
Select a triple in a nonisolated owner if it has at least three
active planes, meaning planes containing another triple meeting it.
Such a costly triple pays $L=35/48$, an extra $3/4$ for every active
plane beyond three, and $11/24$ if we choose its owner of size nine.
Count each triple just once. At each selected incidence of global
degree $d\ge4$ also charge
$$
e(d)=\frac{17}{4d}+\frac{d-1}4-\frac{29}{16}.
$$
This is increasing from $e(4)=0$ to $e(5)=3/80$ and $e(6)=7/48$
and beyond. These estimates use $1/4$ per incident line from an
ordinary join and $1/20$ from a Pasch, and the previous nine-owner
shares.

For an exception $X$ take $\lambda_X$ to be the maximum positive part
of $(3+c)/4-p(c)$ over its allowed active line shapes, where $c$ is
the number of other triples in $X$ meeting the line. Use zero for
an empty maximum. If the selected lines lie in $k$ specified owners,
deduct at most $k\lambda_X$, since $X$ shares at most one triple
with each. The profile calculation gives
$$
b_X-k\lambda_X\ \ge\ 11/5-3k/20\qquad(2\le k\le6).
$$
This lower bound is taken over whole profiles. Individual losses can
reach $1/4$. At most three exceptions occur by their full plane charges.

Write $u,v$ for the numbers of isolated seven- and nine-owners,
and $R$ for an upper bound on the union size of the other owners.
The [outside and parity bound](plane-overlap-exclusion.md#a-single-meeting-site)
contributes at least
$$
\frac{3u+9v-t+\max(0,z_0)}4,\qquad
z_0=32-R-7u-9v-\sum_X |X|+2t.                         \tag{1}
$$
Here $t$ counts demands paid by exceptions. It is at most $3u+6v$
and at most $u+v$ times the number of odd exceptions. In addition
every incidence in an owner of a line in no owner or exception pays
at least $1/12$, rising to $11/48$ at a local high site. Such an
incidence there has global degree at least four. These payments
use the Pasch shares on those lines and do not use ordinary join
shares. A $(5,2)$ partner of an isolated demand cannot contain
any selected line, since every two-site line of a $(5,2)$ partner
uses one noncentral site of each triple. A $(5,1)$ partner is
inactive on its only triple and no share is used there.

## Two owners share a triple

Let $A,B$ share $K$. Any nonshared triple through a site high on
the opposite side has at least two further active planes, by joining
to the nonshared triples there. The joins are distinct because two
such opposite triples span their own plane. If either size is nine,
at least nine triples qualify, at least four on a nine-owner.
Thus $9L+4(11/24)>8$ already.

For two seven-owners the basic charge outside $K$ depends on whether
the low sites on $K$ agree. If they do, it is $8(L+3/80)$. Otherwise
it is
$$
b=6L+4(3/80)=181/40,
$$
using the four triples through the common high site. In the first
case no exception can fit. In the second case at most one can fit.
Call a costly triple in a further owner **new** when it is outside
both $A$ and $B$. Every further nonisolated owner contains at least
two new triples. Indeed if it shares a triple with a side it has at
least three costly triples outside that side, at most one on the other.
If it shares neither, any meeting gives at least two costly triples.

With one exception, three new triples would cost at least
$b+3L+11/5-5(3/20)>8$ together with the initial charges.
With at most two new triples there is at most one further nonisolated
owner, since two distinct planes cannot share two triples. In (1)
try $R=11+9j$ for $j=0,1$ further owners, and charge
$b+2jL+b_X-(2+j)\lambda_X$. Neither case survives, even allowing
the upper bound for coverage to exceed 32.

### The four additional lines

There are now no exceptions. On $K$ with two active planes the degree
vectors are $(3,5,5)$ or $(4,4,5)$ and the line costs $1/5$ or
$7/120$ respectively. With more active planes use $L$.
For different low sites there are four more lines, two on each side
at the site low only on the opposite side. Each of these lines meets
the opposite nonshared triple there and so has at least two active
planes. With just two its second plane can be ordinary or Pasch,
giving costs $31/48$ or $1/12$ from degrees $(4,2,3)$ or $(4,3,4)$.
A second owner gives at least $7/120$ by the same shared-line
calculation. Hence in either low-site case the initial cost including
$K$ is at least $b+5(7/120)=289/60$.

Let $n$ be the number of new triples and let $S_C$ be the set of these
in a further nonisolated owner $C$. We have $n\le4$, $|S_C|\ge2$,
and two sets intersect in at most one triple. The next table gives
coverage bounds to use in (1) in addition to the price $289/60+nL$.

| $n$ | Further nonisolated owners | $R$ | Additional price |
|---:|---|---:|---:|
| 2 | One seven-owner | 17 | 0 |
| 2 | One nine-owner | 19 | $2(11/24)$ |
| 3 | One | 20 | 0 |
| 3 | At least two | 23 | 0 |
| 4 | At most two | 25 | 0 |
| 4 | At least three | 25 | 0 |

With one owner it must meet a side. For $n=3$ and at least two
owners, each set has size two and shares a new triple with another.
Outside this shared triple the owner must have at least three costly
triples. At most one of these is new, so it shares one with each
side. Their union uses at least five sites. At most three owners
fit by counting pairs of new triples, giving $R\le11+3(9-5)$.

For $n=4$ the nine-owner surcharge on two new lines is unaffordable.
If at least three sets occur, each must meet another. Otherwise the
two remaining elements would have to contain two distinct sets.
Each set of size two adds at most two sites as before. At most
one set has size three and it must share at least one triple with
a side, adding at most four sites. No set of size four is possible.
Thus $R\le11+2\binom42+2=25$. Every row of the table exceeds eight
after (1).

If there are no new triples the 21 remaining sites demand at least
$9/4$ by (1). This suffices for matching low sites. Otherwise the
four additional lines can only have ordinary or Pasch joins across
$K$. For each such Pasch the two other triples use the four
noncentral sites of the joined lines, three high and one low.
They belong to no owner. A further triple can occur in this count
at most three times since it and the center on $K$ determine the
Pasch. Thus each of the four lines pays at least
$$
\min\left(\frac{31}{48},\frac1{12}+
              \frac{3(11/48)+1/12}{3}\right).
$$
Four such payments, $b+7/120$ and $9/4$ exceed eight. This finishes
the shared-triple case.

## Distinct meetings without a shared triple

At each meeting choose two participants. Every incident triple
in either owner pays at least $L$ before losses. Joining it to all
incident triples in the opposite owner gives distinct active planes.
A high role on one side therefore adds at least $3/4$ to each of
at least two lines on the other.

Choose three distinct meetings if possible. Let $h$ count high roles
among the six chosen roles. There are at least $12+h$ incidences
of chosen triples at meetings. A repeated line uses a pair of meetings
and must be high at one or both ends since a triple has at most one
low site. At most one line uses a given pair and at most two pairs
use a given high role. Thus there are at least
$12+h-\min(3,2h)\ge11$ distinct costly lines. This already exceeds
eight, including the positive net contribution of any exceptions
on at most six chosen owners.

For two meetings there are at least eight such lines, by the same
low-site observation. With three participants at one meeting and
two at the other there are at least ten, since a duplication needs
a high role. The six lines at the first meeting also receive $e(6)$,
so this is impossible. Now take exactly two participants at each.

* A nine-owner contributes $3(11/24)$ in addition to the two
  $3/4$ increments forced by a high role. This exceeds the allowance.
* For a high role in a seven-owner, the five lines at that meeting
  each gain $3/80$. The bill is at least
  $8L+2(3/4)+5(3/80)$. No ninth line or exception fits. To stay at
  eight lines there must be a repeated owner, leaving $R\le19$.
  The outside and isolated payments (1) suffice.
* For four low roles and $j=2,3,4$ distinct owners use $R=7j-2$
  and $8L$ in (1). Only four owners survive, with no isolated
  owners. Either there is no exception, leaving $2/3$, or there is
  one $(6,3)$, leaving $17/30$. If the latter contains any selected
  line, it repeats three sites and increases the outside bill by
  $3/4$. Otherwise restore $4(3/20)$ in unused losses.

For the last case without exceptions, look at one meeting. A Pasch
across the meeting adds four high incidences on the other two
triples, paying $4(11/48)$. If all four joins are ordinary, each of
the four selected lines pays $15/16$ instead of $L$. Indeed with
just these two joins and its owner, its degrees are $(4,3,3)$.
With more active planes the $3/4$ gain is stronger. Either
alternative exceeds $2/3$.

## Only one meeting site

For $j$ participants let $k$ count nine-owners and $h$ count all
high roles there. Write $r=2j+h$. Use $R=6j+1+2k$ in (1), so
$j\le5$. Select all incident triples of the participants, at least
$r$ in number. Charge at least
$$
r(L+e(r))+3k(11/24)+
\frac34\left(2(j-h){\bf1}_{h>0}+3h{\bf1}_{h>1}\right)
+\sum_X (b_X-j\lambda_X).                            \tag{2}
$$
Only a single opposite high role is needed for each extra payment.
The estimate allows a plane through the center to contain triples
from several different owners.

The [replay](../../../scripts/probes/probe_plane_eight_overlaps.py)
runs over all $2\le j\le5$, $0\le k\le h\le j$, $0\le u\le4$,
$0\le v\le3$, all exception multisets of length at most three
and the allowed $t$. Equations (1) and (2) leave 27 tuples, all
with $h=k=0$. With three participants there is at most one
exception, of type $(6,3)$. It cannot contain any selected line
since the three repeated sites would cost more than the slack.
Each selected line then has four different joins to the other
two owners. Coincidence between two such joins would require
three concurrent triples, impossible in an ordinary or a Pasch
join. This exceeds the remaining slack. Thus only two seven-owners
$A,B$ at a common low site $i$ remain.

### At least one exception

With two exceptions either three sites are repeated from a selected
line or all losses on those lines can be restored. Each alternative
excludes every two-exception tuple.

For the one exception $X$ let $j'$ be the number of selected lines
in $X$. Add $0,3,5$ to $z_0$ for $j'=0,1,2$ respectively before
taking the positive part. These sites are disjoint from the $2t$
sites of isolated demands. Restore $(2-j')\lambda_X$ as well.

* If $j'=0$, no central join is exceptional. With no Pasch the four
  lines gain $4(15/16-L)$. With one Pasch at least two lines still
  gain $15/16-L$ each and at least one further triple receives
  two high payments $11/48$. Indeed $X$ can contain at most one
  of the two further triples. With two or more Pasches count at
  least four high payments. The further triples are distinct across
  Pasches since each such line together with $i$ determines its plane.
* If $j'=1$, an active $X$ gives a fourth active plane on that
  selected line, gaining $3/4$. It cannot be one of the two central
  joins. Only $(6,2)$ among the remaining types can be inactive
  there, in which case restore the remaining loss instead.
* If $j'=2$, $X$ is one central join. In the absence of any other
  central Pasch, the two selected lines off $X$ each gain $15/16-L$.
  Any other central Pasch yields four high payments, since $X$
  contains the center and cannot share a further line with it.

Where these payments alone do not suffice, $X$ is $(6,3)$ or
$(7,5)$. Take the exact multisets and prices from the
[disjoint replay](plane-eight-disjoint.md#two-exceptions). If the
exact plane price has not already settled the case, every two lines
of $X$ meet. Thus at most $\max(1,j')$ of its lines can be in
owners. Two such owners must meet at $i$, forcing both shared lines
to be selected. Sum the smallest $a-\max(1,j')$ unshared line bounds
from the [line recurrence](plane-external-components.md). These use
the individual line charges only. The earlier high payments were on
lines outside $X$. Every tuple now exceeds eight.

### No exception at a single low meeting

Here use the [exact identity](plane-exact-sites.md#a-second-exact-count)
instead of adding anything to (2). Put $U=u+2$, the total number
of seven-owners. The baseline after reserving parity payments is
$8-U$. At $i$ the equality $g(4)=2g(2)$ makes the substitution of
both owners' internal degrees exact. Any higher degree at $i$ only
increases the bill. Account for the following possible overpayment
of the parity reserve.

A three-site partner might pay for demands from both $A$ and $B$.
Each such demand uses $i$, and each owner has just two demands
there. Thus a deduction of $1/2$ suffices for all such partners.
A five-site partner contains at most three demand pairs. Only two
can share an endpoint, and every five-site partner pays at least
one in the exact identity. No ordinary join between $A$ and $B$
serves a demand because it already contains a triple of each and
every two-site line joins the two sides.

Let $t'$ of the four central joins be Pasches. The others contribute
$4-t'$. At seven-owners away from $i$, count extra incident triples
with multiplicity by their high and low sites, giving totals $H,L_0$.
A triple through sites of different owners is counted separately at
each of its sites. Let $P$ count ordinary joins of these low crossings
with internal lines through the low site. Such an internal line
cannot pass through $i$, since it already has a low site. All its
sites belong to this owner alone. In the ordinary join every two-site
line uses one of those sites, so it serves no demand. Nor can the
second triple be internal to another owner. These charges are distinct
from one another and from the central payments.

Each low crossing makes two joins, each Pasch among them requiring
two high crossings. Each high crossing can supply at most three such
joins. Thus
$$
4L_0-2P\le3H.
$$
By the site increment formula the additional charges away from $i$
are at least
$$
(2H-L_0)/3+P\ge5H/12+5P/6.
$$
Here we have dropped nonnegative quadratic increments, outside
charges and increments at nine-owners.

A central Pasch supplies four high incidences. They are distinct
across central Pasches because the further line and $i$ determine
the Pasch. Consequently $H\ge4t'$. The remaining allowance after
the central payments is at most $U+1/2-(4-t')\le t'+1/2$. For
$t'\ge1$ the high incidences already exceed this. For $t'=0$ we
must have $U=4$ and no nine-owner, leaving $1/2$. Then $P=0$ and
$H\le1$, which forces $L_0=0$. Even one high crossing would cost
$2/3$ by the original increment formula.

Thus any further triple meeting an owner can do so only at $i$.
An additional incidence at $i$ would increase $g$ by
$g(5)-g(4)=5/3$. The five outside sites must therefore use only
one another, giving degree at most two at each, and at least
$5g(2)=5/3$ in total. This is the final contradiction.

## Consequence and checks

Together with the [disjoint case](plane-eight-disjoint.md) this proves
$D\ge9$. Use the [field sieve](hesse-budget-sieve.md), the
[projection and circuit construction](affine-line-pencils.md) and
the [bound above the sieve band](affine-four-hit-rigidity.md) to get
the operational statements at the start. The exact maximum number
of four-agreement planes is still open.

    python3 -B scripts/probes/probe_plane_eight_overlaps.py
    python3 -BO scripts/probes/probe_plane_eight_overlaps.py
    python3 -B scripts/probes/probe_plane_eight_disjoint.py
    python3 -BO scripts/probes/probe_plane_eight_disjoint.py

The numerical alternatives use exact rational arithmetic. The incidence
arguments and the assembly into a decoding bound are written proofs.
