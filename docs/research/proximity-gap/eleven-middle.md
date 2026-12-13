# Weight eleven at 722,500,000 agreements

Take the [packed half-rate setting](primary-7225.md) with
$n=2^{30},D=2^{29}-1$, any injective grid over a prime field of
size $p\ge P_{\rm BLS}$, any positive width and a single centre.
Let $A=722500000$ and $\gamma=A-D+4=185629093$. A primitive
irreducible fourth-order equation $H$ with derivative weight eleven,
last degree one or two and total jet degree 22 or 23 carries at most
**2337029014807832018086640180936048660** distinct regular polynomial
trajectories of degree at most $D$ with at least $A$ hits.

## A degree paid in two ways

Write $\Delta=dD-11+e$ for discounted degree. As in
[higher weights](higher-weights.md#accounting-for-contact-and-width)
take a shortest top-weight coefficient $B(X,Y_0)$ of positive length
$r\ge3$, exclude at most $d-r$ roots, and remove the degree-one
multiplicity groups in the moment estimate. Put $d_0=r+\sum\pi$
for the retained degree. Both $d\ge d_0$ and
$\mu\ge3d_0+2r$ hold for the grade $\mu=\max(3t+2x)$, since the
leading ordinate term of $B$ has at least this grade.

The long coefficients are the difficult ones in a uniform variance
test. Their length raises the grade and shrinks the space of possible
multiples. We use this directly on the original interpolation space.

* For $d_0\le21$ take only 722000000 hits per trajectory. Apply
  the [retained partition estimates](higher-weights.md) unchanged.
  The adjusted contact inequality uses $d_0$ after subtraction of the
  discarded groups and the degree shifts use lower bounds. The
  calculation therefore still gives at most four sections. Use the
  actual degree when counting roots and solutions.
* For $d_0=23$ or $d_0=22,r\ge8$, one uniform section suffices.
* For $d_0=22,3\le r\le7$, two intervals suffice.

For the last two cases take $A$ hits. Use the support
$(m,W,v,c,C)=(320000,235968,429120,43904,1510720)$ of the
[eight-interval comparison](nine-ranges.md#occupied-orders-in-eight-intervals).
Its surplus is $S=842294866445032463288787092097078892+500000mZ$,
where $Z=1744965331320349848948844$. Use the same $J,K,\ell$ since
the upper bound $m(1-A/n)$ on positive displacements has decreased.

For a grade lower bound $u$, let $\mathcal L$ sum the counts after
subtracting $j(d_0,11,1,u)$ from degree, weight, last exponent and
grade for $j\ge1$. For the uniform cases the following strict
comparisons give one proper section by [telescoping](seventeen-ranges.md#interpolation-in-each-range)
with the same markings throughout.

| $d_0$ | $u$ | $\mathcal L$ | $\lfloor S/\mathcal L\rfloor-\gamma$ |
|---:|---:|---:|---:|
| 22 | 82 | 6017396696086220635317864952 | 745410 |
| 23 | 75 | 6034135038992032577595538610 | 228418 |

## Shorter coefficients

For $d_0=22,r\le7$ weaken the grade shift to 66, giving
$\mathcal L=6136021812863055978573354252$. Put $U=4000000$ and
$V_0=1/10000$. First use uniform orders for trajectories with
deficit $u_f=\Delta+\gamma-\sum_{a\in I_f}g_a\ge U$.
The margin $\lfloor S/\mathcal L\rfloor-(\gamma-U)$ is 1142310.

For the other trajectories use the [Newton prices](nine-ranges.md#price-verification)
with the weight-eleven length losses. Write $b$ for the weight-nine
intercept at $A_0=722000000$, $s$ for the integral linear price,
$M=10^9$ and $Q$ for the quadratic price **after** division by $M$.
Substituting $A$ and weight eleven gives
$$
 \mathbb E u_f\ge b-2+(A-A_0)(1-s/M)
        -Q(A^2-A_0^2)/n-QnV .
$$
Use the weight-nine prices where given and the default prices
otherwise, except at $r=6,\pi=1^{10}2^3$, where the integral row is
$$
 (9130034090,-22000000625,29000000000,34339079,
 107327574,170258635,0,0).
$$
The [exact verifier](../../../scripts/probes/fourth_order_lists/eleven_middle.py)
checks all 174 partitions and 66398 compressed local states. The
right side at $V_0$ exceeds $U$ by at least 46564570. Thus every
distribution on the remaining trajectories has variance above $V_0$.

The [minimum-norm construction](nine-ranges.md#successive-deficit-ranges)
gives
$$
 S'=S+(\lfloor n\ell V_0\rfloor-A)Z-
        n(J\ell^2 V_0/2+K\ell/12),
 \qquad\lfloor S'/\mathcal L\rfloor-\gamma=1306002 .
$$
This supplies the second proper section. Finally use the
[regular differential charge](primary-w-half.md#regular-proper-sections)
with caps $(4v,4W)$, including the low retained degrees.
The bound is $\lceil Q_3\phi(d,11;4v,4W)\rceil+d-3$, maximized at 23.
The levels are below $k-2600$. This proves the asserted regular
count independently of the singular population.

    python3 -B scripts/probes/fourth_order_lists/eleven_middle.py
