# Half-rate list safety at 722,382,500 agreements

Let $n=2^{30}$, $D=2^{29}-1$. On any injective grid over a prime
field of order $p\ge P_{\rm BLS}$, at any positive interleaving
width and any centre, at most $\lfloor p/2^{128}\rfloor$ distinct
messages of degree at most $D$ have at least $A=722382500$ joint
agreements. The written first-failure floor is therefore
**351,359,325**, up 6,751 from the [previous bound](retained-722389.md).

## Why keep the extra equations?

The earlier proof excluded degree 27 at derivative weight eleven.
At the new agreement count the same exclusion is too expensive.
What matters in the coefficient test is how much of that degree
survives after removing the singleton groups. If the last derivative
occurs only linearly, weight eleven needs at least four positive
slots. If it occurs quadratically, three slots may suffice, but
each divisor extracted from the interpolation space uses **two**
units of last degree. In the first case the minimum slot count
saves a degree. In the second case we can afford a stronger grade
bound that gives the same saving. We can then use the coefficient
test through retained degree 26 in both cases.

## Primary tests

Suppose a list exceeds the budget. By the [residual census](residual-synthesis.md)
with 722 million marks, one primitive irreducible equation $H$
has at least $R=146759943553630590310599705471681762236$ regular
trajectories in the list. Use all $A$ marks on each such trajectory
for the new tests, so $\gamma=A-D+4=185511593$. Write $q,w,d$ for
last degree, derivative weight and total jet degree, and $\mu$ for
the maximum of $3t+2x$ over monomials of degree $t$ with $x$
positive-order letters.

Use the [separate cofactor argument](focused-grades.md#six-degrees-and-four-grades)
with slope $1/3$ throughout, since $3\gamma>D$. At shift $l$
the height condition is
$$
 3t+(3d_0+1)l\le\lfloor 3(mA+W+\gamma)/D\rfloor.
$$
The first six tests exclude $w\ge w_0,d\ge d_0$. The other tests
exclude $\mu\ge 3d_0+e$ at $(w,d)=(w_0,d_0)$, subject to the
indicated lower bound on $q$. The multiplier last exponent is
at most $c-lq_0$. Use the [previous support table](retained-722389.md#the-primary-comparisons)
by weight for the first six tests, by weight and degree for the
grade tests at degrees 25, 26 and 22, and the weight-eleven
degree-test support for both grade tests at degree 27.
The margin is $\lceil S/M\rceil-\gamma$.

| $q_0$ | $w_0$ | $d_0$ | $e$ | Margin |
|---:|---:|---:|---:|---:|
| 1 | 8 | 37 | 0 | 2916775 |
| 1 | 9 | 34 | 0 | 1186377 |
| 1 | 10 | 31 | 0 | 773663 |
| 1 | 11 | 28 | 0 | 1979679 |
| 1 | 12 | 23 | 0 | 250788 |
| 1 | 13 | 22 | 0 | 9290414 |
| 1 | 11 | 25 | 19 | 70176 |
| 1 | 11 | 26 | 15 | 207967 |
| 1 | 11 | 27 | 7 | 144292 |
| 1 | 12 | 22 | 14 | 249101 |
| 2 | 11 | 27 | 6 | 376865 |

Each individual cofactor section contains at most
$139117813912270834627378140436787655112<R$ regular trajectories.
Thus every applicable test has its own witness outside that section.
The strict inequalities $S>\gamma M$ rule out all the tested
possibilities without spending any of the $R$ trajectories.

The remaining 58 triples consist of the [previous 55](primary-7224.md)
and $(1,8,36),(1,11,27),(2,11,27)$. For a shortest weight-$w$
term of positive length $r$, let $d'$ be its retained degree as in
[the higher weight count](extended-higher.md#retained-degree-and-grade).
Then $w\le3r+q$ and $3d'+2r\le\mu$. At $(11,27)$, $q=1$ gives
$r\ge4,\mu\le87$, while $q=2$ gives $r\ge3,\mu\le86$.
Both force $d'\le26$. At $(12,22)$, $d'=22$ forces $4\le r\le6$.

## Counting all 58 triples

* At weight eight use [the reserve and Newton comparisons](eight-7224.md)
  with excess cutoff $417278572$ for degree 22. The two forced
  excesses are $380251336$ and $918557593$ relative to the previous
  reference $285294329$. Use the schedules below. The least affine
  margins are $90023$ in degree 23 and $125231$ in degrees 24–35.
  For degree 36 use $(m,W,v,c,j,\rho)=(140000,120492,188109,24727,27,1991)$.
  Maximizing over all contacts gives margin $1321670$. The greatest
  population charge is $182568899566693091476070331610453347$.
* In the [nineteen affine tests](combined-7224.md#affine-orders-at-weights-nine-and-ten)
  change only the two degree-26 supports at weight ten. Use
  $(141150,120492,188109,24727,20,1992-4q)$ in the same order.
  The two margins are $16821$ and $16640$. The maximum charge is
  $220449009986438626617427683402137600$.
* In the [other weight-nine and weight-ten tests](signed-7224.md)
  increase the 722-million surplus by $320000\cdot382500Z$
  and use the new hit fraction and deficit throughout.
  The 1,208 moment partitions take 567,386 local states.
  Up to seven sections are needed, inside the existing allowances
  of 59 and 19. Among 480 signed comparisons the least margins
  for $(w,d)=(9,24),(10,23),(10,24),(10,25)$ are respectively
  $16186342,50246751,4966218,58547$.
* At weights eleven and twelve apply [the extended estimates](extended-higher.md).
  The 1,607 moment partitions and 542 signed comparisons have
  least margins $1244467$ and $156052$. The maximum population
  charge here is $2843267528633303010229784037129453612$.

| Weight-eight degree | Successive $(a,j)$ |
|---:|---|
| 21 | $(48620474,0),(37348268,3398),(25121661,7018),(11861533,10944),(0,15203)$ |
| 22 | $(45920653,0),(41028527,1481),(35617801,3052),(29631906,4790),(23012290,6712),(15690073,8838),(7589482,11190),(0,13791)$ |

The one equation $H$ has just one triple. The largest population
bound over all triples, including exceptional trajectories, is
$7757159263955670273527207422825267248$ at $(1,9,24)$.
This is strictly below $R$, a contradiction.

## Reproduction and formal scope

The [verifier](../../../scripts/probes/fourth_order_lists/extended_722382.py)
checks the triple cover and charges. Include `--full` to recompute
the residual census, primary masses, affine tests, moments and
signed comparisons.

    python3 -B scripts/probes/fourth_order_lists/extended_722382.py --full

[ExtendedGradeBudget](../../../ArkLib/Research/ProximityGap/Frontier/ExtendedGradeBudget.lean)
checks the eleven strict comparisons, the reduction from 268 triples
to 58, the retained-degree implications and the final budget in Lean.
The [direct comparison and factor budget](extended-reduction.md) now
formalize more of the reduction. Constructing the residual family,
establishing its count and geometric hypotheses, and proving the
terminal population bounds remain open in Lean.
The exact first failure and an end-to-end formalization remain open.
