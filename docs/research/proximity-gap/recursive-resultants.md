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
