# Bounded-degree equations modulo powers of a divisor

At the [half-rate comparison](hermite-half.md), take **all** equations
on the list with multiplicity 40 in the primary support and discounted
degree below $1,787,406,879,477$. In their common factorization over
$F(X)$ consider the squarefree product of factors involving $Y_4$
whose minimum exponent is at least 40. The bounds on this product are

| Quantity | From the support alone | From the degree layers |
|---|---:|---:|
| Total jet degree | 82 | 60 |
| Derivative weight | 46 | 24 |
| Degree in $Y_4$ | 10 | 6 |

This applies to **every** nonempty list at $A=723170000$ agreements
on any injective length-$2^{30}$ grid over any prime field
$p\ge P_{\rm BLS}$, $k=2^{29}$, with any positive interleaving
width by [scalar packing](coupled-incidence.md#1-fields-degrees-and-the-primary-input).
The new cutoff is slightly larger than the two-equation cutoff
in the earlier comparison. The larger space is used here to keep
many independent classes after reduction. This is a constraint
on the equations, leaving the unrestricted list threshold open.

## Why count degree layers?

A large nullspace might consist mainly of multiples of one cheap
equation. [The full sequence of ranks](hermite-hilbert-obstruction.md)
shows the difficulty of ruling this out by counting trajectories.
Instead count scalar polynomial coefficients still available below
each successive degree cutoff. Every time we reduce that cutoff by
$A-D+4$, the equations with free contact acquire another order of
vanishing on the marked trajectories. A common factor through all
these layers would consume more and more monomials, because the
derivatives would have to be divisible too. The resulting estimate
keeps the degree in $X$ of the equations used to test the factor.

## The source and heights

Use order four in [Hermite trajectory rank](hermite-trajectory-rank.md)
including its characteristic and support hypotheses. Write $F$ for
the coefficient field, $K=F(X)$, $D=k-1$ and $A>D$. Let the support
be defined by upper bounds on nonnegative additive jet gradings,
including total jet degree. Use the notation
$$
 Z=|\mathcal M|,\quad C_*=DP-U+nR(m),\quad
 \gamma=A-D+4,\qquad M=mA.
$$
Here $R(m)$ bounds each enlarged local rank. Fix multiplicity
$\ell\ge1$, put $k_0=\ell-1$, and take
$$
 a=\lfloor k_0\gamma/6\rfloor,\qquad
 L=M-k_0\gamma+a>0.
$$
For a nonconstant squarefree $G\in K[Y_0,\ldots,Y_4]$ of total
degree less than the characteristic, let $p_G$ be the $K$-dimension
of the span modulo $G^\ell$ of equations

* supported in $\mathcal M$ with coefficients in $F[X]$,
* of discounted degree $\Delta_*<L$,
* vanishing on all listed jets to multiplicity at least $\ell$.

The individual generators have this height bound. Combinations
over $K$ need not have it. Free contact is required on the source
of our argument. The equations defining $p_G$ need only satisfy
the three displayed requirements.

The module of source equations has free contact $m$ at every
site and multiplicity at least $\ell$ on the list, without a
degree cutoff in $X$. Take the shifted reduced basis of the
[complementary minor argument](hermite-trajectory-rank.md#recovering-small-polynomial-coefficients)
and let $\delta_i$ be its discounted degrees. For evaluation rank $r$
there are $Z-r$ basis elements and
$$
 \sum_i\delta_i\le C_*-r(M-5k_0\gamma/6)\le C_*-rL.
$$
Consequently the scalar dimension $T$ below $L$ satisfies
$$
           T=\sum_i(L-\delta_i)_+\ge LZ-C_*.                  \tag{1}
$$
Independence of the shifted leading vectors gives the equality,
since the highest degree terms of any polynomial combination cannot
cancel. This also identifies the rank over $K$ below any integral
cutoff $l$ with the number of $\delta_i<l$.

## A single direction suffices for all the layers

Write $Z_i$ for the count after subtracting $i$ times each
grading of $G$ from its corresponding cap. Lower bounds for these
gradings give upper bounds on $Z_i$. Take $J\ge k_0$ with
$Z_{J+1}=0$ and $M-J\gamma>0$. For $k_0\le j\le J$, write
$b_j$ for the rank of source equations at cutoff $M-j\gamma$.
They have multiplicity at least $j+1$ on the actual list by
[descent in the jet indices](kernel-slicing.md#from-contact-to-common-vanishing).
Let $b_*$ be the rank at cutoff $L$.

We claim
$$
 b_*\le Z_\ell+p_G,\qquad
 b_j\le Z_{j+1}+(1+\lfloor j/\ell\rfloor)p_G.                \tag{2}
$$
The first follows by reduction modulo $G^\ell$, since every
grading is additive on nonzero products. To prove the second choose
one directional derivative $\partial$ over $K$ with
$\gcd(G,\partial G)=1$. Each irreducible factor has a nonzero
partial of lower total degree, and the field $K$ is infinite, so
finitely many proper linear subspaces of choices can be avoided.

Consider the maps $Q\mapsto\partial^i Q\bmod G^\ell$ for
$0\le i\le j-k_0$. Each has image of dimension at most $p_G$ on
the $K$-span defining $b_j$. Indeed each mixed partial of an original
generator stays in the support by downward closure, has no larger
discounted degree and still vanishes to order $\ell$ or higher.
The directional derivative is a $K$-linear combination of these
mixed partials. This order of operations avoids a height assumption
on the direction itself.

Take only the indices
$$
       0,\ell,2\ell,\ldots\le j+1-\ell,\qquad
       \text{and also }j+1-\ell
$$
without duplication. There are $\lceil(j+1)/\ell\rceil$ indices.
Their intervals $[i,i+\ell-1]$ cover every integer from $0$ to $j$.
If a nonzero $Q$ in their common kernel had exact $G$-divisibility
$s\le j$, take an interval containing $s$. Writing $Q=G^s H$ gives
$$
 \partial^i Q\equiv s(s-1)\cdots(s-i+1)
   G^{s-i}(\partial G)^i H\pmod{G^{s-i+1}}.
$$
Since $s$ is at most the total degree of $Q$ and $G\nmid H$,
this has exact $G$-divisibility $s-i<\ell$, a contradiction.
Thus the kernel consists of multiples of $G^{j+1}$ and has dimension
at most $Z_{j+1}$. Rank-nullity proves (2). No regularity of the
individual jets on $G$ is required.

## The resulting estimate

Each basis column counted by $b_*$ contributes at most $a$
scalar degrees above the cutoff $M-k_0\gamma$. Each subsequent
interval costs at most $\gamma b_j$, with $(M-J\gamma)b_J$ left
at the bottom. Applying (1)–(2) yields
$$
 p_G\ge\left\lceil
 \frac{LZ-C_*-aZ_\ell-\gamma\sum_{i=\ell}^{J} Z_i}
 {a+\gamma\sum_{j=k_0}^{J-1}(1+\lfloor j/\ell\rfloor)
            +(M-J\gamma)(1+\lfloor J/\ell\rfloor)}
 \right\rceil .                                               \tag{3}
$$
In particular this bounds independent classes of equations with
the specified coefficient height, even if the original equation
$G$ has coefficients of arbitrarily high degree in $X$.

## Primary arithmetic

Use $m=2480$ and the caps $(3317,1843,401,11681)$ on total degree,
derivative weight, last degree and $3t+2x$, where $t$ is total degree
and $x$ counts positive-slot factors. We have $Z=50822371600969$,
$C_*=90834015852885212596530261$ and $\gamma=186299093$ at
$A=723170000$. Here are sufficient lower bounds on the four gradings
of $G$, in that order.

| $\ell$ | Grading lower bounds | $L$ | $J$ | $p_G$ at least |
|---:|---|---:|---:|---:|
| 5 | $(38,0,0,114)$ | 1792840603023 | 87 | 280147 |
| 16 | $(3,12,0,15)$ | 1791132861337 | 153 | 76917013 |
| 29 | $(40,4,1,120)$ | 1789114621163 | 82 | 373815241 |
| 40 | $(61,4,1,183)$ | 1787406879477 | 54 | 211804426 |
| 40 | $(7,25,1,35)$ | 1787406879477 | 73 | 1904644 |
| 40 | $(7,28,7,35)$ | 1787406879477 | 57 | 913892260 |

Apply the last three rows to the squarefree product in the opening
statement whenever it is nonconstant. Its fortieth power divides
every generator. Thus $p_G=0$. A term of weight at least 25 has
at least seven positive factors, and a term with last degree at least
seven has weight at least 28. The three contradictions give all
three claimed caps. The same common-factor exponents can be realized
by two independent equations. Pick a first nonzero generator.
For each of its finitely many irreducible factors, avoid the proper
linear subspace having higher than minimum exponent when picking
the second, and also avoid dependence over $K$ on the first.
The scalar field can be enlarged by indeterminates for these choices.
There are at least two independent equations by the original
determinant bound, and scalar combinations preserve the height.

For multiplicity one, the weight alone gives the following
consequences even at fewer agreements. Use grading lower bounds
$(d,w,0,5d)$ with $d=\lceil w/4\rceil$. Here $L=mA$.

| $A$ | Weight at least | $p_G$ at least |
|---:|---:|---:|
| 723170000 | 12 | 69085838 |
| 723000000 | 13 | 90735012 |
| 722500000 | 16 | 49384063 |
| 722000000 | 21 | 11240098 |
| 721500000 | 33 | 4146022 |
| 721000000 | 79 | 486801 |

The [verifier](../../../scripts/probes/fourth_order_lists/hermite_layers.py)
counts the sum of shifted supports in one polytope with the shift
as an extra coordinate. It independently checks the initial count
by specializing the original dimension formula. Run it with
`python3 -B scripts/probes/fourth_order_lists/hermite_layers.py`.

[HermiteLayers.lean](../../../ArkLib/Research/ProximityGap/Frontier/HermiteLayers.lean)
checks the degree decomposition, the projected rank bound given
the strip inequalities, and the three final numerical implications
for multiplicity 40. The determinant, directional derivative and
lattice counts in this application remain written or computational.
