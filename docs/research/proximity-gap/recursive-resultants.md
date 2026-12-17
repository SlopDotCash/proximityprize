# Counting the singular locus at every derivative order

The [single elimination](all-order-resultant-counting.md) reduces the
derivative order by one. Its estimate for the lower equation can now be
replaced by the result of a second elimination, continuing until there
are no derivatives. The last step then counts roots of a nonzero
univariate polynomial over $F[X]$.

## Statement

Fix an injective grid of $n$ sites, a received word, degree bound $k$
and at least $A$ agreements, with $k \le A \le n$. Let $d<K$ and $k\le K$.
For a nonzero differential polynomial $Q$ of order at most $d$ write
$\mu$ for its total jet degree. Only the dependent variable and its
Hasse derivatives contribute to $\mu$. Take positive integer bounds
$\nu\ge\mu$ and $c$ at least the degree in the last jet. Define
$$
P_j=\prod_{i=1}^j\frac{n-k+i}{A-k+i},\quad
J(t)=1+2K(t-1),\quad R=2c\nu.
$$
Use the following price per unit of actual jet degree and characteristic guard.
$$
\begin{aligned}
U_0(c,\nu)&=1, & G_0(c,\nu)&=0,\\
U_{j+1}(c,\nu)&=P_{j+1}J(\nu)^{j+1}+2c\,U_j(R,R),
& G_{j+1}(c,\nu)&=\max\{R,G_j(R,R)\}.
\end{aligned}
$$
In characteristic zero or characteristic greater than
$\max\{K-1,G_d(c,\nu)\}$, every finite set of solutions of degree
less than $k$ with the required agreements has cardinality at most
$\mu U_d(c,\nu)$. This includes equations with repeated factors.

## How the degree budget survives elimination

1. Factor $Q$ and cover its solutions by the union over distinct
   irreducible factors. Their actual jet degrees sum to at most $\mu$.
2. For an irreducible factor of degree $t$, the regular solutions cost at
   most $tP_dJ(\nu)^d$. Each singular solution satisfies the nonzero
   resultant of the factor and its derivative in the highest active jet
   when the jet at order $d$ is active. Its total jet degree is at most
   $2ct\le R$. The inductive bound therefore charges at most
   $2ct U_{d-1}(R,R)$ for all singular solutions on that factor.
3. If the top jet is inactive the constant coefficient in that jet
   is already a nonzero lower equation of degree at most $t$. In that
   case the lower-order allowance covers every solution on the factor.
4. At order zero exchange the two variables to obtain a nonzero
   polynomial in the unknown, with coefficients in $F[X]$. Every
   solution gives a distinct root in the integral domain $F[X]$.
   The degree in the unknown is at most the jet degree.

The key is to distinguish the shared cap $R$ from the actual degree
of each equation under it. Charging $R$ roots to every small factor
would lose the sum-of-degrees estimate. Repeated elimination grows the
characteristic guard, so it can be preferable to stop at the
[single-step bound](all-order-resultant-counting.md) over smaller fields.

## Lean verification

[The elimination step](../../../ArkLib/Research/ProximityGap/Frontier/AllOrderResultantList.lean)
accepts any valid lower-order price. The previous single-step API remains
available. [The recursive theorem](../../../ArkLib/Research/ProximityGap/Frontier/RecursiveResultantList.lean)
proves `order_zero_card`, `degree_card` and the supported-certificate
application `close_list_le`. [The application to saturated counts](../../../ArkLib/Research/ProximityGap/Frontier/RecursiveCappedList.lean)
transfers the scalar result to every finite interleaving width over prime
fields above the guard. Its source evaluator needs $W+1<216$.

```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.RecursiveCappedList
```

## Production certificates

Take $n=2^{30}$, $K=k$, tolerance $2^{-128}$ and primes at least
the BLS scalar prime. For any injective grid the following closed
error counts are safe for list decoding, at every interleaving width.
For a smooth domain, positive width and $p<2^{256}$, the two
`bracket` theorems also prove existence and bounds on the operational
first failure.

| Rate | Agreements | Safe through | First failure at least | Gain |
|---|---:|---:|---:|---:|
| [1/2](../../../ArkLib/Research/ProximityGap/Frontier/RecursiveHalf.lean) | 727,179,293 | 346,562,531 | 346,562,532 | 5,028 |
| [1/4](../../../ArkLib/Research/ProximityGap/Frontier/RecursiveQuarter.lean) | 480,325,332 | 593,416,492 | 593,416,493 | 39,482 |

The profiles $(m,W,\nu,c)$ are $(203,119,273,39)$ and
$(206,166,367,55)$. Write $R=2c\nu$, $T=2R^2$ and $V=2T^2$.
The expanded bound on the list size is
$$
  \nu P_3 J(\nu)^3 + R P_2 J(R)^2 + T P_1 J(T) + V.
$$
In the previous bound the last three terms were replaced by
$R^2P_2J(R)^2$. That bound exceeds the BLS budget on both new profiles.
The new integer ceilings are
$152688064847577740546876680236246011208$ and
$152852480866451515624835690687749554366$,
both below $154095187621958656428822154526901524485$.

The following table checks the strict interpolation inequality. The
deficit column decreases $A$ by one while holding the support fixed.
It gives no upper bound on the actual list threshold.

| Rate | Local rank bound | Source size | Surplus | Deficit at $A-1$ |
|---|---:|---:|---:|---:|
| 1/2 | 627,245,396 | 673,499,616,526,687,275 | 930,044,971 | 1,343,173,389 |
| 1/4 | 1,463,260,527 | 1,571,164,027,876,276,029 | 628,094,781 | 7,502,515,511 |

```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.RecursiveHalf ArkLib.Research.ProximityGap.Frontier.RecursiveQuarter
python3 scripts/probes/replay_recursive_results.py
```

The replay sums the individual contact terms, recomputes the source by
degree and by triple, and compares the recursive charge with its expansion
using exact fractions. The two Lean proofs use only the usual kernel
axioms `propext`, `Classical.choice` and `Quot.sound`.
