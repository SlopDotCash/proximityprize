# Half-rate lists at 722,389,251 agreements

Let $n=2^{30}$ and $D=2^{29}-1$. For every injective evaluation grid over
a prime field with $p\ge P_{\rm BLS}$, every centre and every positive
finite interleaving width, at most $\lfloor p/2^{128}\rfloor$ distinct
degree-at-most-$D$ messages have at least **722,389,251** joint hits.
Thus the first failing error count is at least **351,352,574**.
This is a written proof with exact integer checks. The exact crossing
and a Lean proof of this bound remain open.

## Why weaken an intermediate bound?

The [previous proof](focused-grades.md) made the highest derivative
weight easy by forcing every retained coefficient to have degree at
most 21 after counting its positive-order letters. At the smaller
marking that implication fails. The exception has exactly 22 letters
and only two possible lengths in the positive slots. Both lengths
are already present in the calculation at weight eleven. Paying one
more unit of contact there allows the **same** calculation to cover
these exceptions. The distinction is between the degree of the
equation and the degree retained after stripping individual roots.

## The primary comparisons

Assume an overflow at $A=722389251$, so $\gamma=A-D+4=185518344$.
By the [722-million-hit census](residual-synthesis.md) one irreducible
fourth-order equation $H$ has at least
$$
R=146759943553630590310599705471681762236
$$
regular trajectories from this list. Each still has $A$ hits.
Use [separate cofactor witnesses](focused-grades.md#six-degrees-and-four-grades)
on this same $H$. Write $q,w,d$ for last degree, derivative weight
and total jet degree. For a monomial with total degree $t$ and
positive-slot degree $x$ use the grade $3t+2x$ and let $\mu$ be the
maximum grade of $H$.

In the table each test excludes the simultaneous lower bounds
$(w_0,d_0,3d_0+e)$ on $(w,d,\mu)$. For positive $e$ we need the
test only at exactly $(w_0,d_0)$. Take $a/b=1/3$ except in row four
where $a/b=19/55$. Both satisfy $aD\le b\gamma$.
Each support is in $(m,W,v,c,h)$ order. The margin is
$\lceil S/M\rceil-\gamma$ using the surplus and shifted monomial
mass of the cited proof, with height cutoff
$bt+(bd_0+a)l\le\lfloor b(mA+W+\gamma)/D\rfloor$ at shift $l$.

| $w_0$ | $d_0$ | $e$ | Support | Margin |
|---:|---:|---:|---|---:|
|8|36|0|$(20000000,14860000,26910000,2760000,94120000)$|208714|
|9|34|0|$(20000000,14860000,26910000,2760000,94120000)$|1840656|
|10|31|0|$(20000000,14818000,26910000,2760000,94160000)$|1427424|
|11|27|0|$(26000000,19214000,34983000,3595800,122605600)$|89|
|12|23|0|$(20000000,14734000,26910000,2760000,94278000)$|905530|
|13|22|0|$(20000000,14734000,26910000,2760000,94278000)$|9977426|
|11|24|22|$(20000000,14822000,26910000,2778000,93720000)$|201280|
|11|25|18|$(20000000,14816000,26910000,2776000,93812000)$|55917|
|11|26|14|$(20000000,14798000,26910000,2772000,94032000)$|348159|
|12|22|11|$(20000000,14744000,26910000,2760000,94160000)$|32767|

The maximum cofactor charge over the relevant triples is
$139117813912270834627378140436787655112<R$. For row four, for example,
$M=1662665492365923585366842603840254328847$ and
$S-\gamma M=146711844411551663366547809740243084543682$.
The same [55 triples](primary-7224.md) remain after the six degree
cuts. The grade increments $\mu-3d$ are at most $21,17,13$ at weight
eleven and degrees $24,25,26$ respectively, and at most $10$ at
weight twelve and degree $22$. We need no other grade restrictions.

## Closing all 55 cases

Use the [previous population comparisons](focused-grades.md#checking-the-regular-population)
with the following changes. The counters always use the current
$A,\gamma$ and hit fraction $A/n$ where applicable.

* At weight eight the affine excess cutoff for degree 22 is $409695376$.
  The [reserve calculation](eight-7224.md) with reference $285294329$
  gives the two forced excesses $388561771$ and $926932051$. The four
  uniform cases pass. The affine minimum floors for degree 23 and
  degrees 24 through 35 are $96774$ and $131982$. Use the schedules
  below for the 790 and 984 remaining partitions. The maximum charge
  is $182568899566693091476070331610453347$.
* For the [nineteen affine rows](combined-7224.md#affine-orders-at-weights-nine-and-ten)
  change only the $(q,w,d)=(1,10,26)$ support. Use
  $(m,W,v,c)=(280000,240984,376218,49454)$, $j=20$ and $\rho=3966$.
  The maximum local debit occurs at contact 19 and leaves floor 705.
  The minimum across all nineteen rows is 703 at $(2,10,26)$.
  The doubled support costs $189615994407571476870283031803854848$,
  below the largest affine charge $220449009986438626617427683402137600$.
* For the [remaining weight-nine and weight-ten cases](signed-7224.md)
  the surplus increases over the 722-million calculation by
  $320000\cdot389251Z$. The same six sections cover 1,208 moment
  partitions with 567,386 local states. The 480 signed comparisons
  have least floors $16611343,50696560,5427025,543014$ at
  $(w,d)=(9,24),(10,23),(10,24),(10,25)$ respectively.
* At weights eleven and twelve use the [extended moment and signed
  calculation](higher-7224.md#extension-to-722389251-agreements).
  The one-unit adjustment covers the two new lengths. With three
  extra retained partitions handled by signed comparisons, the
  other 1,527 partitions use 763,373 local states. The least moment
  and signed floors are $4460997$ and $673521$ respectively.

| Weight-eight degree | Successive $(a,j)$ |
|---:|---|
|21|$(48134418,0),(36440024,3523),(23754074,7279),(9994075,11353),(0,15772)$|
|22|$(45424878,0),(40122902,1600),(34257551,3303),(27768812,5187),(20594693,7270),(12659420,9574),(3880336,12123),(0,14942)$|

A single $H$ has one triple. The largest charge of any triple is
$7757159263955670273527207422825267248$ at $(1,9,24)$, strictly
less than $R$. This contradicts the required regular population.

The [coverage check](../../../scripts/probes/fourth_order_lists/retained_722389.py)
is fast. Include `--full` for the residual census, both cone
specializations on the ten primary tests and all terminal checks.

    python3 -B scripts/probes/fourth_order_lists/retained_722389.py --full
