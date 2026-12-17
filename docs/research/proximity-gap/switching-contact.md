# Half-rate joint LIST safety through 351,459,876 errors

At length $n=2^{30}$ and dimension $k=2^{29}$, let $p$ be any prime at
least the BLS12-381 scalar prime. For every injective evaluation grid in
$\mathbb F_p$, positive finite interleaving width and received word, at
most $\lfloor p/2^{128}\rfloor$ messages have **722,281,948 or more
joint agreements**. The first LIST failure is at least **351,459,877
errors**. This adds **1,052** safe errors to the
[joint boundary bound](joint-boundary-list.md) of 351,458,824.

This is a written result with an [exact replay](../../../scripts/probes/fourth_order_lists/switching_contact.py).
The gains from alternative schedules cannot be added. The previous
boundary proof and the coefficient argument below both reach the
previous marking. To pass it, we use the coefficient argument together
with the [switching descent](joint-caps-half.md#five-sections-instead-of-thirty-two),
reprice the degree-26 contact orders, and change one primary comparison.

## Common reduction

Set $A=722281948$, $D=k-1$ and $\gamma=A-D+4$.
An overflow retains the same population at 722 million hits.
[Residual synthesis](residual-synthesis.md) with transcendental packing
then gives a single primitive irreducible equation $H$ and at least

$$R=146759943553630590310599705471681762236$$

distinct regular trajectories, still retaining their available joint
hits. Use its nonzero evaluated separant, independent tail differentials
and proper-section bounds. For a given comparison, choose its prescribed
number of hits separately for each trajectory and keep those marks
fixed. The triple $(q,w,d)$ records the last jet degree, derivative
weight and total jet degree of $H$. Write $t$ for monomial jet degree,
$x$ for positive-slot length, $\delta=dD-w$, and
$\Delta(H)=\delta+e$ for the discounted height, with $e\ge0$.

For a free forward contact $g_a\in[0,d+w]$ use local order $b-\rho g_a$.
The [signed quotient](affine-degree-schedule.md#exact-comparison) uses
the minimum order sum over the finite population as its common cutoff.
Let $I$ be a marking attaining that minimum. Then
$u=\delta+\gamma+e-\sum_{a\in I}g_a\ge0$ by the separant budget.
With source and multiplier counts $Z,Y$, set $z=Z-Y$ and
$\sigma=Y-\rho z$. Write

$$C(g)=R_M(b-\rho g)-R_{M'}(b-(\rho+1)g),\qquad
  \ell_g=\max_i C(i)-C(g).$$

Here $R_M$ is the triangular rank. If $F$ is the raw numerator using
the maximum debit at every site and $e=u=0$, the actual numerator is

$$F+\sigma e+\rho z u+\sum_a\ell_{g_a}.\tag{1}$$

Strict positivity yields a proper section for the whole population.
This identity is the [marked histogram formula](contact-histogram.md#one-fixed-factor-and-one-marking-per-trajectory).

## A coefficient that controls unmarked sites too

For the two weight-eight comparisons below, write
$H(X,Y_0,Y_1,0,0,0)=\sum_{i=0}^8 B_i(X,Y_0)Y_1^i$ and let $j$ be
the ordinate degree of $B_8\ne0$. Let $P(X)$ be its leading ordinate
coefficient. Then

$$\deg P\le\Delta(H)-jD-8(D-1)=(d-8-j)D+e.$$

Specialize the free forward chart at site $a$ to $X=a+T$,
$Y_0=y_a+TU$, $Y_1=U$, and the higher jets zero. The coefficient
of $T^j U^{j+8}$ is **exactly** $P(a)$. For $i<8$, the remaining
$j+8-i$ powers of $U$ would require more than $j$ powers of $T$.
For $i=8$ the top ordinate term is the only contributor. Thus
$g_a\le j$ wherever $P(a)\ne0$. This argument works even at a site
outside every chosen marking.

Put $h=(d-8-j)D$. At most $h+e$ grid sites are roots of $P$.
If $\min_{g\le j}\ell_g\ge\sigma>0$ then

$$\sigma e+\sum_a\ell_{g_a}\ \ge\ \sigma(n-h).$$

This is valid even if $h+e>n$. The two applications use the following
unchanged supports from [the weight-eight affine cuts](eight-7224.md).

* At $d=22$, the exceptional pattern has length eight and thirteen
  simple ordinate roots. Since the groups are by exact multiplicity,
  any discarded group must have multiplicity at least two. The
  ordinate degree is at most 14, hence exactly $j=13$. Use the
  ungraded support $(b,W,V,c,\rho)=(64195,43030,67183,8831,835)$.
  This single comparison covers all its excesses. The other direct
  tests still use the recomputed cutoff 530225634.
* At $d=23$, grade $\max_H(2t+x)=54$ requires both $t=23$ and
  $x=8$ at the same monomial. Weight at most eight forces every
  positive slot there to be $Y_1$. This gives $Y_0^{15}Y_1^8$
  and $j=15$. Use $(b,W,V,c,\rho)=(182066,120492,188109,24727,2337)$
  with $2t+x\le429000$ and multiplier grade cap $429000-54$.
  The eight other grades have raw normalized floors at least 5838.

| $d$ | $\sigma$ | Minimum saving through $j$ | Raw deficit $-F$ | Corrected surplus |
|---:|---:|---:|---:|---:|
| 22 | 18518201089972786080 | 57993932323548371163 | 9818824897561953624662281167 | 123058628729331183261009873 |
| 23 | 1388166807303772350929 | 2951237638771699699076 | 38882211129657403894637301535 | 1451650548560951642272635252961 |

The relaxed histogram alone fails at grade 54 for this support.
The root count adds a constraint on the entire grid. There are no
additional excluded trajectories and no enlargement of the charged caps.

## Two grade-34 comparisons

At $(w,d)=(11,26)$, use the [existing affine supports](affine-degree-schedule.md#fixed-schedules).
All 24 rows use the exact histogram price. The only nonpositive
raw numerators have grade $\nu=\max_H(t+x)=34$.
For both last degrees the largest debit is at 20. Set
$\lambda=\ell_{19}$. The finite loss tables give
$0\le\lambda\le\sigma$ and $\ell_g\ge\lambda(20-g)$ at every
contact. Summing over $I$ in (1) therefore adds at least

$$\lambda(20A-\delta-\gamma)=301584244\lambda.$$

The two raw deficits and gains are strict in the following comparisons.

| $q$ | $-F$ | $\lambda$ | Corrected floor in agreements |
|---:|---:|---:|---:|
| 1 | 2908941107417665084365010379 | 524045068427032270066 | 34459 |
| 2 | 10029255340455486980092778912827 | 1649381413487842533970267 | 34586 |

The degree-26 schedule now works down to 722265293 hits. Degree 25
uses all 46 [weighted comparisons](degree25-weighted.md) at the
current marking, with smallest normalized floor 358. For the inventory
indexed by $\nu$, each row covers the possible grades
$\max(75,3\nu-11)\le\max_H(3t+2x)\le2\nu+25$ by the
[mixed-grade inequalities](multigrade-contact.md#two-grades-of-one-factor).
A factor has one weighted grade, so the enclosing charge is a maximum.

## The primary comparison at weight twelve

The [initial cuts and boundary proof](initial-degree-bridge.md) retain
their degree cuts and graded case split. At $(w,d)=(12,26)$ and
$\max_H(3t+2x)\ge93$, replace the source by

$$(m,W,V,c,H_{\rm cap})=(20000000,14800000,26901750,2772500,93980000).$$

Use height slope $29/84$, valid since $29D\le84\gamma$. At shift $l$
the multiplier caps subtract $26l,12l,l,93l$ from $V,W,c,H_{\rm cap}$
respectively. Impose also

$$84t+(84\cdot26+29)l\le\lfloor84(mA+W+\gamma)/D\rfloor.$$

Indeed for positive deficit $j$ and $l=\lceil j/\gamma\rceil$,
polynomial quotient generators obey $Dt+j+l(26D+e)\le mA+W$.
Use $j+\gamma>l\gamma$ as in the
[height argument](late-eleven.md#three-tests). The jet support restriction
survives taking the function-field span.

For surplus $S=mAZ-DT+U-nR_M(m)$, with $T,U$ the source degree
and weight sums, and shifted mass $M$, a witness outside the charged
section would force $S\le\gamma M$. The exact counts are

| $A$ | $S$ | $M$ | $\lceil S/M\rceil-\gamma$ |
|---:|---:|---:|---:|
| 722281948 | 60508344332623225314046395194111334590189288606 | 326347007576978290441446663924684138053 | 19 |
| 722281947 | 60508310609057275345557962333743092293089288606 | 326347007213355774748574575195477336303 | −83 |

The selected section costs $53005805658292305382027245348755228445<R$.
Only the first row is needed. The second shows that this specific
comparison stops working, with the shifted mass recomputed.

## Schedules and coverage

The [full-fibre moment proof](fibre-low-weight.md) uses the
[two valid quadratic prices](joint-caps-half.md#five-sections-instead-of-thirty-two)
for $r=6,\pi=1^{11}2^3$ at retained degree 23. Both are verified
on 7849 states. After the initial uniform step, use price indices
$0,1,1,1$ at variance thresholds $(2096,3766,6872,12648)/10^7$.
The resulting deficit caps are $37344638,29262572,22637178,10314739,0$.
There are five charged sections for that pattern. In all, 1208
moment patterns, 567386 inherited states and 482 signed comparisons
pass. The maximum moment schedule has 22 sections. The weight-eight
Newton schedules use 2000 units of rounding slack, reach zero in
8 and 39 sections, and charge every section at its actual caps.

The disjoint accounting follows the [joint boundary partition](joint-boundary-list.md#assembly-and-proof-boundary).
The six primary cuts, fourteen affine and fourteen other boundary
triples account for $172+14+14=200$ cases. The other 68 consist of
48 low weights, six [early weight-eleven](graded-eleven.md) triples,
eight weight-eleven triples at degrees 25–28 and six
[weight-twelve](twelve-weight-specific.md) triples. The upper weights
at degree 22 and the last six weight-twelve cases use 722 million hits.
All other cases use $A$. The three separate preliminary low-weight cuts
are unnecessary because the initial comparison covers their complement.
The 55 terminal low-weight checks include seven duplicates already
assigned to the initial boundary.

The largest charge among the 68 is
$8105174203549275596866914616930938362$.
The largest over all 268 triples is
$135716351763242027709850028243660800000<R$. Thus no extracted
factor supports the required population.

## Checking the result

```sh
python3 -B -m scripts.probes.fourth_order_lists.switching_contact --jobs 8 --report /tmp/switching-contact.json
python3 -B -m scripts.probes.fourth_order_lists.switching_contact_audit /tmp/switching-contact.json
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SwitchingContact.lean
```

Use assertions for the inherited checks. The first command runs each
component in a fresh worker. The second checks the fresh report against
the Lean tables, both primary margins, the grade cover and the switching
steps. [SwitchingContact.lean](../../../ArkLib/Research/ProximityGap/Frontier/SwitchingContact.lean)
proves the top-grade implication, polynomial coefficient identity, root
count and charges, degree-26 price bounds and primary arithmetic.
The chart reduction from the full jet equation, rank and cone counts,
residual synthesis and proper-section geometry remain written inputs.
The exact LIST threshold, nonjoint MCA and an end-to-end Lean theorem
remain open.
