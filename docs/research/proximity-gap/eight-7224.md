# Linear weight-eight cuts at 722,400,000 agreements

Let $n=2^{30}$, $D=2^{29}-1$, $A=722400000$ and
$\gamma=A-D+4=185529093$. Take any injective grid over a prime
field of size at least the BLS scalar prime, any positive
interleaving width and one centre. In the
[packed scalar setting](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
let $H$ be a primitive irreducible factor of derivative weight
eight, linear in $Y_4$, total jet degree $21\le d\le35$ and
discounted degree $\Delta=dD-8+e$, $e\ge0$. Count trajectories
of degree at most $D$ on $H$ with at least $A$ hits and nonzero
evaluated last partial.

At every grade and discounted degree the **regular population per
factor** is at most **159747787120856455041561540159146681**.
The largest charge occurs in degree 22. This written bound leaves
the primary reduction and singular population to the enclosing proof.

## Signed sections

Use the [affine orders](eight-ungraded.md#the-affine-orders)
with local order $b-\rho g$ at forward contact $g$,
$b=m+\rho j$. Mark $A$ hits per trajectory. Their contacts sum
to at most $\Delta+\gamma$. For weight, total degree and last
exponent caps $(W,v,c)$ put $(W',v',c')=(W-8,v-d,c-1)$.
Write $Z,T,U$ for the jet count and sums of degree and weight,
$R$ for the triangular rank, and primes for the corresponding
multiplier data. Set $z=Z-Z'$. The
[signed quotient](tilted-sixteenth.md#signed-quotient) gives a
proper section for positive surplus
$$
 (Ab-\rho(\Delta+\gamma))z-D(T-T')+U-U'+\Delta Z'
 -n\max_{0\le g\le d+8}
 \bigl(R(b-\rho g)-R'(b-(\rho+1)g)\bigr).
$$
The verifier checks $b>(\rho+1)(d+8)$ and positive excess slope
$Z'-\rho z$ in every case. Floors below divide the surplus at
zero excess by $(b-\rho)z$ and round down.

For $24\le d\le35$ use $(m,W,v,c)=(140000,120492,188109,24727)$.
Keep the previous $(j,\rho)$ through degree 33. Append
$(25,1911)$ and $(26,1869)$ in degrees 34 and 35. The least
floor is 142731 in degree 24.

In degree 23 the previous ungraded floor falls to $-25633$.
On the same support impose $2t+x\le429000$, where $t$ denotes
total degree and $x$ positive-slot degree. The actual maximum
$\mu$ of $2t+x$ on $H$ lies between 46 and 54 since $t$ attains
23 and $x\le8$. Impose $2t+x\le429000-\mu$ on the multiplier.
This uses additivity of the new grading. At each fixed $t$ both
caps are upper bounds on $x$, so the
[triangular equality](triangular-contact.md#optional-equality-proof)
applies. The verifier checks all 32 contacts at each of the nine
possible grades. The least floor is 107523.

| $\mu$ | $j$ | $\rho$ |
|---:|---:|---:|
| 46 | 17 | 2338 |
| 47 | 17 | 2336 |
| 48 | 17 | 2333 |
| 49 | 17 | 2331 |
| 50 | 17 | 2329 |
| 51 | 17 | 2327 |
| 52 | 17 | 2324 |
| 53 | 18 | 2340 |
| 54 | 18 | 2337 |

In degree 22 the ungraded row
$(m,W,v,c,j,\rho)=(50000,43030,67183,8831,17,835)$ gives positive
surplus at every $e\ge C=397621345$.

## Degrees 21 and 22

For all excesses in degree 21 and $e<C$ in degree 22, use the
[partition by the shortest weight-eight coefficient](eight-ranges.md#common-newton-data)
and the [six direct comparisons](eight-ungraded.md#contact-after-removing-linear-groups).
The valuation denominator is $\operatorname{lcm}(1,\ldots,19)$.
Keep the same boards, slopes and pair prices. In the notation of
the direct comparisons, four rows have $w=M$ and the verifier
checks their positive margins at the new $A$.

The other two rows have $w>M$ and $d=22$. The old test checks
all $e<C_0=285294329$. To reuse it, subtract
$$
 \left\lceil\frac{(w-M)Z'(C-C_0)}{Mmz}\right\rceil
$$
from $A$ **only in the direct margin calculation**. The margin
increases by $Mmz$ per agreement and decreases by $(w-M)Z'$
per unit of excess. Restoring $A$ therefore pays for the entire
increase from $C_0$ to $C$. The affine row above covers the rest.

On the other 790 and 984 partitions respectively, repeat the
[weighted comparison](eight-ranges.md#weighted-ranges) at the new
$A$ using the [same coefficients](eight-ungraded.md#weighted-ranges-and-cost).
The support, $X=82726$ and scale 275784 are unchanged. The verifier
rechecks each Newton quadratic, recomputes the variance intercept
and checks the strict surplus at every lower endpoint.
Entries $(a,j)$ give a lower endpoint for the deficit
$\Delta+\gamma-\sum_{I_f}g_a$ and variance threshold $j/10^7$.
Start with the uniform range. Each subsequent range ends just
below the previous lower endpoint.

| $d$ | $(a,j)$ in descending order |
|---:|---|
| 21 | $(47360515,0),(34990621,3723),(21571750,7696),(7018034,12005),(0,16679)$ |
| 22 | $(44635499,0),(38679142,1790),(32090524,3703),(24802748,5819),(16743487,8159),(7830082,10747),(0,13610)$ |

## Population and replay

Let $P_d(v,W)$ be the
[regular charge](linear-last-half.md#population-charge-and-replay)
for one section of weight cap $W$ and degree cap $v$ against
$(d,8)$. Each factor has fixed excess, grade and coefficient
partition. Consequently the comparisons give the following costs,
including the excluded coefficient roots once.

| $d$ | Charge |
|---:|---|
| 21 | $5P_{21}(431090,234300)+18=108629367603443799101718491675733348$ |
| 22 | $7P_{22}(431090,234300)+19=159747787120856455041561540159146681$ |
| 23–35 | $P_d(188109,120492)$ |

Run the [verifier](../../../scripts/probes/fourth_order_lists/eight_7224.py)
from the repository root.

~~~sh
python3 -B scripts/probes/fourth_order_lists/eight_7224.py
~~~
