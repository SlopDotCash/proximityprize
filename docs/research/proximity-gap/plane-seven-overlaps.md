# Seven units of plane deficit are impossible

For every smooth 32-site coset at dimension two and positive finite
width, the first MCA failure is **29 errors** and the first list
failure is **31 errors** whenever
$1368\le\lfloor q/2^{128}\rfloor\le4959$. The good radii are exactly
$[0,29/32)$ and $[0,31/32)$ respectively.

We prove **at most 1368** spanned planes on at least four sites
under the [same local exclusions](plane-overlap-exclusion.md).
Two ingredients give the improvement. The [exact site identity](plane-exact-sites.md)
accounts for all intersections in the disjoint case. For overlaps,
one can account for the lines meeting the low sites of a shared triple
even when those lines have only two active planes.

## Local inequalities

Use the terminology, line charges and outside and parity allocations
of [the six-unit proof](plane-overlap-exclusion.md). Assume
$D=1376-M\le7$, the collinear case being immediate. By the
[longest-line argument](plane-external-components.md#long-line-extension-through-eight-units)
no line contains four sites. The profile replay admits more exceptional
planes but leaves the ordinary and large types unchanged. In the old
account every exception now costs at least $11/5$ after using the exact
eight-site price. Each can reduce a selected triple's charge by at
most $1/4$, and contains at most one triple from each large plane.

As before, a selected triple in a large plane with three active planes
costs at least $L=35/48$ before exceptional losses. Each further active
plane adds at least $3/4$. A site of global degree at least five adds
$3/80$ per selected incidence, rising to $7/48$ at degree at least six.
A chosen large plane of size nine adds at least $11/24$ per selected
triple, since $6\le c\le9$ there and
$p(c)\ge(3+c)/4+1/24+11/24$. At sizes eleven and thirteen keep the
old $1/3$ addition and the entire plane charge.

## Two large planes share a triple

Let $A,B$ share $K$. If either has at least nine sites then the
opposite side contributes at least five costly triples outside $K$
and that side contributes at least four. Indeed the larger side has
only high sites on $K$, and the opposite side has at least two.
Thus $9L+4/3>7$, and the exceptions have positive net cost.

Both planes have seven sites. If their low sites on $K$ agree,
eight costly triples each get the additional $3/80$. This excludes
any exception. With two active planes $K$ has degrees $3,5,5$ and
costs $1/5$. With more it costs at least $L$. Hence a ninth costly
triple outside $K$ is impossible. All further large planes are
isolated, since a third one sharing a triple with a side supplies
three costly triples outside that side with at most one in the
opposite side, and any other meeting supplies at least two.

If the low sites differ, there are six forced costly triples and
four high increments. Write $b=6L+4\cdot3/80$. Since
$b+2(11/5-2/4)>7$ at most one exception occurs. If present, its
charge is at most $7-b+2/4<3$ and its size at most seven by the
profile table. No further meeting is possible because the two
extra costly triples it would supply from one further large plane
cost at least $2L-1/4$, more than the remaining allowance.
Each isolated plane needs at least $1/2$ even allowing the exception
to serve a demand. At most one fits, of size at most nine. Thus at
least $32-11-9-7=5$ sites are outside, too many.

Consider different low sites and no exception. The common line
costs at least $7/120$ as in the previous proof. Together this gives
$b+7/120=55/12$, leaving room for at most three costly triples outside
$A,B$. Each further nonisolated large plane contains at least two
of these. If it shares a triple with a side, take three forced
triples outside that side and discard at most one on the other.
Otherwise a meeting with any large plane supplies at least two.

* With two further costly triples there is at most one further
  nonisolated plane since distinct planes share at most one triple.
  Its size is at most nine. At most one isolated plane of size at most
  nine fits. With one isolated plane there are at least three outside
  sites and at least $3/4$ in isolated payments, too much together.
  Without one at least twelve sites are outside.
* With three further costly triples there is no isolated plane and
  every further large plane has size seven, since even $1/3$ would
  exceed the remainder. There are at most three further planes by
  counting pairs of the three triples. At most two such planes leave
  seven or more sites outside. With three, each contains exactly two
  of the triples and shares each with another such plane. For a
  shared one the plane must contain at least three other costly
  triples. At most one of those is outside $A,B$, so it shares
  a triple with each side and adds at most four sites. Thus at least
  $32-11-3\cdot4=9$ sites are outside.

It remains to consider only isolated planes besides $A,B$, including
the earlier case of coincident low sites. The 21 other sites cost at
least $9/4$ by summing the outside and isolated prices. Indeed a
seven-plane requires $3/4$, a nine-plane $9/4$, and the two larger
types at least $9/4$ apiece. With coincident low sites this suffices.

For different low sites, at each site low on just one side the other
side has two further triples through it outside $K$. These four lines
are distinct from the six already selected. Each has at least one
further active plane by joining with the opposite nonshared triple
there. With exactly one further active plane it is ordinary or Pasch.
The local degree vector $3,2,3$ becomes $4,2,3$ or $4,3,4$ respectively.
Using the fixed shares, the line pays at least $1/12$ in either case.
With more active planes it pays at least $L$. No five-site partner
of an isolated plane can contain a selected line on either side.
Now $55/12+9/4+4/12>7$.

## Distinct meeting sites without shared triples

Take two participants at each meeting site. They supply at least four
costly triples through that site. Choosing three sites gives at least
nine costly triples, since at most one passes through each pair.
An exception would add at least $11/5-6/4$, too much. For exactly
nine, equality requires four incidences at each site and all three
pairwise duplications. All participants would be seven-planes, low at
their meeting sites. A duplicated line would belong to the same
participant at both ends, impossible since each such line has only
one low site. Ten triples already exceed seven.

With two meeting sites this same observation gives at least eight
costly triples. Indeed the only way to have seven would require a
duplication joining two low sites. An exception would add at least
$11/5-1$, too much. All participants are seven-planes, by the extra
$3\cdot11/24$ for a nine-plane or the whole charge of a larger plane.
There are only two participants at either site, since three at one
and two at the other would need ten incidences and a low-low
duplication to stay below ten triples.

Four distinct participants cover 26 sites, leaving six outside.
With two or three participants the union has size at most 19.
At most one isolated plane fits, of size at most nine. This leaves
at least four sites outside in addition to the isolated payment,
or at least thirteen with no isolated plane. All cases exceed seven.

## A single meeting site

Choose all incident triples in the participating large planes. Five
participants would already cost $10L$ before exceptions, each of
which still costs more than the five possible losses. An eleven- or
thirteen-site participant would require five lines in total, three
large-plane increments of $1/3$ and its entire charge. This leaves
less than $1/4$. There can be no exception, isolated plane or sixth
line, leaving at least six outside sites. Thus all participants have
size seven or nine.

Repeat the [single-site enumeration](plane-overlap-exclusion.md#a-single-meeting-site)
with the new exceptional inventory. Allow three exceptions and planes
of size eleven or thirteen in total. Replace the extra $k$ for $k$
nine-site participants by $3k\cdot11/24$. The replay gives 51,238
tuples and 17 survivors. All participants have size seven. Three or
four participants are excluded by adding $7/48$ per selected line
at the site of degree at least six.

Write $A,B$ for the remaining pair, and $i$ for their common site.
With no exception and slack at most $1/3$, the end of the
[six-unit proof](plane-overlap-exclusion.md#a-single-meeting-site)
applies unchanged.

With an exception $X$ the remaining slack is at most $53/60$. Its type
is $(6,3)$ or $(7,5)$. Both participants must be low at $i$, since a
fifth line and five increments of $3/80$ exceed this slack.
If $X$ contains a selected line from each participant, their union
uses five sites already covered, disjoint from the isolated demands.
Adding five to the coverage correction $2t$ in the lower bound for
the outside count excludes every such tuple. If $X$ contains just
one selected line, it is active on it in both possible types.
That line has at least four active planes, since $X$ is distinct
from the two joins across $i$. This adds $3/4$ and saves one loss of
$1/4$. So $X$ contains no selected line, restoring $1/2$. At most
$23/60$ remains. A Pasch join across $i$ supplies two further lines,
at most one in $X$. The other has two inside high incidences costing
$22/48$. With all joins ordinary the four selected lines instead gain
$4(15/16-L)$ as before. Both exceed the remainder.

## Two participants and five outside sites

The last tuple has two more isolated seven-planes, no exceptions and
slack $4/3$ after the four basic line payments. Two high sites at
the meeting would give two additional lines, too much. With one high
role at $i$ there is an additional line and five high increments.
A Pasch across $i$ would give at least two high and two further inside
incidences at cost at least $2(11/48+1/12)$. With all joins ordinary
a line on the low side instead has at least four active planes.
Both alternatives exceed $4/3$ in total.

Thus $i$ is low on both sides. Each Pasch across $i$ supplies four
high incidences on two further triples. Such triples from different
Pasches are distinct since the triple and $i$ determine the Pasch.
Two Pasches cost too much. With one, the two selected triples not
in that Pasch each gain at least $15/16-L$ from their ordinary joins.
This uses exactly
$$
4(11/48)+2(15/16-L)=4/3.
$$
But consider one of the two further triples of this Pasch, at its
high site on $A$. Join it to another internal line of $A$ through
that site. An ordinary join adds $1/4$ on the further triple. A Pasch
supplies new inside incidences, since the two Pasches can share only
the chosen triple. Neither is affordable.

Finally, with all four joins ordinary, the four gains leave $1/2$.
No selected triple can have a fourth active plane, since its gain
would rise to at least $3/4$ from $15/16-L$. Thus no further triple
crosses any participant at $i$ or at a high site, all of which lie on
selected lines. A crossing at another low site would give either an
ordinary join costing an extra $3/4$ or a Pasch forcing a high
crossing. Here the ordinary join cannot serve an isolated demand
since each of its full pairs meets the participant. The isolated
seven-planes have no crossings by the
[external graph bound](plane-external-components.md#two-units-of-slack-allow-no-crossings).
On the five outside sites alone every degree is at most two and costs
at least $1/3$ beyond baseline. This contradicts the last $1/2$.

## Scope and checks

The [disjoint proof](plane-exact-sites.md) completes $D\ge8$, hence
$M\le1368$. Apply the [field-size sieve](hesse-budget-sieve.md),
[projection and circuit example](affine-line-pencils.md) and
[odd-characteristic bound](affine-four-hit-rigidity.md) above the
sieve band. The exact four-agreement maximum is open.

    python3 -B scripts/probes/probe_plane_exact_sites.py
    python3 -BO scripts/probes/probe_plane_exact_sites.py
    python3 -B scripts/probes/probe_plane_seven_overlaps.py
    python3 -BO scripts/probes/probe_plane_seven_overlaps.py

The scripts check the finite inventories and numerical alternatives
with rational arithmetic. The geometry and assembly are written.
