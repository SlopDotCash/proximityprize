# Linear weight-eight factors at 722,800,000 agreements

Take an injective grid of size $n=2^{30}$ over a prime field of
size at least the BLS scalar prime, any positive interleaving width,
one centre and [scalar packing](coupled-incidence.md#1-fields-degrees-and-the-primary-input).
Write $D=2^{29}-1$, $A=722800000$, $\gamma=A-D+4=185929093$.

Suppose a primitive irreducible equation over the packed function
field has derivative weight eight, last degree one and total jet
degree $21\le d\le25$. **One proper section with degree and weight
caps $(3400000,1947150)$ covers all its regular trajectories with
at least $A$ hits**, without root exceptions. The statement is
independent of the grade and discounted degree excess. This is a
written terminal comparison. The primary reduction and singular
solutions are separate.

## Signed comparison

Use the [signed test](linear-w-half.md#six-single-comparisons) with
order anchor and support caps
$$
 (m,W,v,c,C)=(2517750,1947150,3400000,385650,11910050).
$$
For every grade $3d\le\mu\le3d+16$ on total jet degree $t$ and
positive-slot degree $x$ with grading $3t+2x$, use multiplier
caps $(W-8,v-d,c-1,C-\mu)$. This includes every possible grade
since $x\le8$. Let $Z,P,U$ count jets and sum their total degrees
and weights, $R$ be the exact triangular rank as a function of
order and primes denote multiplier quantities.

Take centre $j=\lfloor(3d+2)/4\rfloor$. Choose the price $\alpha$
by the [secant rule](repriced-half.md#signed-tests) at
$A_0=723000000$ for degree 21, retaining the
[previous price](eight-linear.md#signed-and-uniform-comparisons).
For degrees 22 through 25 take $A_0=A$. Put $b=m+j\alpha$.
The verifier checks $b>(\alpha+1)(d+8)$ and
$0<\alpha\le Z'/(Z-Z')$. For discounted degree
$\Delta=dD-8+e$ with $e\ge0$, the last partial is nonzero on
each regular trajectory. Therefore the forward orders $g_a$
sum to at most $\Delta+\gamma$ on any $A$ hits. The site orders
$b-\alpha g_a$ have hit sum at least $bA-\alpha(\Delta+\gamma)$.

The signed surplus is bounded below by
$$
 \begin{aligned}
 &(bA-\alpha(\Delta+\gamma))(Z-Z')-D(P-P')+U-U'+\Delta Z'\\
 &\qquad -n\max_{0\le g\le d+8}
 \big(R(b-\alpha g)-R'(b-(\alpha+1)g)\big).
 \end{aligned}
$$
The excess slope $Z'-\alpha(Z-Z')$ is nonnegative. At fixed prices
the slope in agreements is $(b-\alpha)(Z-Z')>0$. Divide by this
slope and round down at $e=0$, adding $A-A_0$ to the reference
floor. The [verifier](../../../scripts/probes/fourth_order_lists/eight_middle.py)
checks all 85 grades and 2720 integral contact cases.

| $d$ | Centre | Worst grade | Contact | Price | Intercept | Floor |
|---:|---:|---:|---:|---:|---:|---:|
| 21 | 16 | 63 | 16 | 42607 | 3199462 | 6292 |
| 22 | 17 | 66 | 17 | 41544 | 3223998 | 36085 |
| 23 | 17 | 85 | 17 | 39909 | 3196203 | 205535 |
| 24 | 18 | 88 | 19 | 38967 | 3219156 | 269020 |
| 25 | 19 | 75 | 19 | 39526 | 3268744 | 310913 |

## Population

By the [regular linear charge](linear-last-half.md#population-charge-and-replay)
the largest ceiling for a single factor in this table is
$215783627440885858516174893062186666$ at degree 25.
The common section caps fit the [primary allowance](primary-7228.md).
Together with the [degree-17 result](seventeen-ranges.md) and
[degrees 18–20](eight-ranges.md), applied to just 722000000 of
the hits, this covers the full linear weight-eight row of the
primary reduction. Each of the latter results gives a population
ceiling below the population required by that reduction.

~~~sh
python3 -B scripts/probes/fourth_order_lists/eight_middle.py
~~~
