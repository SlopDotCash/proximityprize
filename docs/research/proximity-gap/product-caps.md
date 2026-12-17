# Choosing the auxiliary support after fixing the product

Fix $n=2^{30}$, a prime $p\ge P_{\rm BLS}$ as in
[the compressed calculation](compressed-contact.md), an injective
grid, and any positive interleaving width. At dimension $n/r$ the
number of words agreeing with a received word in at least $A$ sites
is at most $\lfloor p/2^{128}\rfloor$ for the following choices.

| $r$ | $A$ | First failure at least | Gain over compressed calculation |
|---:|---:|---:|---:|
| 2 | 724,077,938 | 349,663,887 | 103,006 |
| 4 | 475,641,313 | 598,100,512 | 110,661 |
| 8 | 312,850,697 | 760,891,128 | 142,392 |
| 16 | 206,881,940 | 866,859,885 | 40,229 |

These are computer-assisted written bounds using the same primary
interpolation and incidence theorems as [coupled incidence](coupled-incidence.md).
The primary calculation is unchanged in form. Two changes to the auxiliary
argument make the new profiles possible.

## Which choices must be simultaneous?

The exact [Taylor ranks](taylor-compression.md) leave little room to
improve the local count on a fixed support. But the last degree $q$ of
the remaining squarefree product $G$ affects how many columns are lost
at each quotient. A last-variable cap $c$ buys different amounts of
useful space at $q=1$ and $q=2$. Requiring one value of $c$ to work
for both can needlessly increase the agreement threshold.

Start with a single primary collection as in (1) of
[coupled incidence](coupled-incidence.md). At each deletion step fix
the current nonempty product $G$ and its **actual** last degree $q$.
Choose the first cap below for $q=1$, the second for $q\ge2$.
Throughout this quotient chain use this one cap, reduced to $c-iq$
at stage $i$. Thus multiplication by $G$ relates consecutive spaces
and all intermediate local ranks still cancel. Changing the cap
between two stages of this chain would require a new proof.

When the chain supplies an equation $Q$ missing some irreducible
factor $H$, charge the words solving only $H$ among the remaining
factors and delete $H$. Only then can a fresh chain choose a new cap.
Words at intersections wait until they solve a unique remaining
factor. This gives one sequence of deletions and one terminal product.
The charge for a deletion uses only the two degrees $(v,W)$, which
are common to the choices of $c$. Hence (26)–(28) of coupled incidence
apply once. Summing the bounds for two hypothetical terminal products
would count alternatives twice.

## Removing the zero trajectories of the quadratic coefficient

The sixteenth-rate case needs a derivative-weight-ten test. Write
$G=B Y_4^2+L Y_4+P$ with $B\ne0$. For a regular word solving a unique
factor, apply the [shared-contact estimates](shared-contact.md#2-a-second-derivative-forces-a-larger-actual-degree)
only when $B(X,j_4 f)\ne0$. Indeed $G_{Y_4Y_4}=2B$, and the proofs of
(3)–(6) there require precisely the nonvanishing of the two specialized
derivatives. They impose no weight restriction. Use the first failed
threshold for this whole retained family. The empty family satisfies
every contact bound. The usual quotient argument then gives $Q$
vanishing on that family, with $G\nmid Q$.

Choose a prime factor $H$ of $G$ omitted by $Q$. Each such factor
depends on $Y_4$, whereas $B$ is independent of $Y_4$. Thus $H\nmid QB$.
Any regular word solving only $H$ either annihilates $B$ or annihilates
$Q$. The proper intersection of $H$ with $QB$ therefore covers the
whole population to be charged for this deletion. This argument avoids
a separate count of trajectories for a second-order differential equation.

For any quadratic product of total degree $d$ and weight $w$,
$$
   d(QB)\le v+d-2,\qquad w(QB)\le W+w-8.
$$
Here $d\le\lfloor v_4/l\rfloor\le150$. At sixteenth rate charge all
deletions with $(v+150,W+2)$. This covers the weight-ten multiplication
and all ordinary deletions. Formula (27) has nonnegative coefficients
in the checked chamber, so these enlarged bounds are valid. All quotient
and rank tests retain the original $(v,W)$. The previous treatment
of weights eight and nine and its exceptional allowances remain valid.
For a different way of handling weight ten see
[the multiplicity transfer](list-multiplicity-transfer.md).

## Exact inputs and checks

The columns give $(m_4,W_4,v_4,l,b)$ for the primary interpolation
and $(m,W,v,c_1,c_{\ge2})$ for the auxiliary interpolation.

| $r$ | Primary | Auxiliary |
|---:|---|---|
| 2 | 2330,1628,3109,39,50 | 18811,13438,25048,2434,1747 |
| 4 | 2330,2215,4089,44,47 | 12155,11787,21495,2060,1709 |
| 8 | 3200,3776,7367,70,52 | 70300,82926,163863,12654,10605 |
| 16 | 2850,3734,8642,61,67 | 8000,10600,24662,1248,1248 |

The following are the degrees through which a terminal product is
allowed, beginning at weights four and eight respectively. A zero
uses the frequency test through degree eleven and the quotient test
from degree twelve. The half-rate mixed test at weight seven keeps
only the direct chart at degrees nine and ten.

| $r$ | Last degree one | Last degree two |
|---:|---|---|
| 2 | 23,20,16,10,4 | empty |
| 4 | 27,25,22,19,14,9 | 0,4 |
| 8 | 31,28,26,23,19,14,7 | 0,5,3 |
| 16 | 43,40,38,34,31,26,20,13,3 | 24,13,9,3 |

Use the following positive thresholds in the first-failure alternative
of [shared contact](shared-contact.md#multiple-thresholds-for-one-product).

| $r$ | Weight | Thresholds |
|---:|---:|---|
| 4 | 8 | 2000000,6000000,14000000 |
| 4,8 | 9 | 15000000 |
| 8 | 8 | 1,7,40,200,1000,5000,25000,120000,550000,2400000,11000000 |
| 16 | 9 | 1,5,25,125,625,3000,15000,75000,375000,1800000,6000000 |
| 16 | 10 | 6000000 |

At every rate the final quadratic test is ordinary, starting at weight
8, 10, 11 or 12 respectively. It covers all higher last degrees since
$q\ge3$ implies $w\ge12$, and ordinary loss decreases weakly with
each degree. No quadratic derivative estimate is applied at $q\ge3$.

The [verifier](../../../scripts/probes/fourth_order_lists/product_caps.py)
regenerates the eleven local ranks by the [cone sum](brion-bands.md)
and signed base calculation. It checks agreement of the combined
case list with the entire boundary. Each primary contact margin is
$m_4 A-L_4-(l-1)(A-k+1)$. The minimum quotient margin includes every
cap and every threshold at that rate.

| $r$ | $L_4$ | Contact margin | Cases | Minimum quotient margin |
|---:|---:|---:|---:|---:|
| 2 | 1679985831617 | 1896897 | 8 | 4496059284902299052139 |
| 4 | 1099334363126 | 44270 | 15 | 3736577256057741708136 |
| 8 | 988791106580 | 5448890 | 25 | 373440615620369878285078964 |
| 16 | 581194578864 | 32565516 | 27 | 513595294928518517330 |

| $r$ | Maximizing terminal $(d,w,q)$ | Complete charge ceiling |
|---:|---|---:|
| 2 | (8,7,1) | 154092001526122910468456957881389047710 |
| 4 | (14,8,1) | 154092029311781822846229536326295372054 |
| 8 | empty | 154063007786099306691540348849610124269 |
| 16 | (9,10,2) | 149431644506011387506983648744828846168 |

All four ceilings are strictly below the minimum budget
$154095187621958656428822154526901524485$. The inherited scalar
packing preserves joint hits and distinct words. This proves safety
through $n-A$ errors and the stated lower bounds on first failure.

Run from the repository root with assertions enabled.

```sh
python3 -B scripts/probes/fourth_order_lists/product_caps.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ProductCaps.lean
```

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ProductCaps.lean)
proves the quadratic coefficient deletion lemma for a product of
pairwise relatively prime prime factors over a coefficient domain.
It checks the seven terminal inequalities using the supplied rank,
moment, loss and charge data. The global incidence argument, ranks,
and case maximizations are external. These bounds do not determine
the production first failures.
