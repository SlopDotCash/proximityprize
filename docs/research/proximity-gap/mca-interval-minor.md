# A second bound on positive jet exponents in eighth-rate MCA

On every injective grid of length $2^{30}$ over a prime field
$p\ge P_{\rm BLS}$, at every positive interleaving width and tolerance
$2^{-128}$, **322,235,000 agreements suffice**. Thus **751,506,824
errors are safe**. Any first failure is at least **751,506,825**,
a gain of 30,000 over [the two scalar heights](mca-eighth-minor.md).
This is a written argument with exact arithmetic. The previous note
also proves existence of a failure in the sponsor field range.

## Which extra inequality helps?

Write $A=322235000$, $n=2^{30}$, $k=n/8$ and $D=k-1$. In the previous
proof, the sharp obstruction to lowering $A$ occurs on a factor linear
in the third jet, with jet index six. On a monomial let $i,j,l$ be the
positive jet exponents in increasing order. We have
$$
 i+2j+3l\le6,\qquad l\le1.
$$
These two inequalities imply $j+2l\le 7/2$. Integrality improves this
to **three**. The improvement survives when taking large products of
the factor. It is therefore natural to impose a separate bound $U$
on $j+2l$ in the auxiliary, where $U$ need not be the largest value
permitted by the index cap and the last jet cap.

There are two risks. First, deleting terms can destroy cancellations
in the local Taylor calculation. The [interval rank theorem](taylor-intervals.md)
accounts for this using another determinant in the proof of its pivots.
Second, the **actual** maximum $z$ on the factor can be two or three.
It is at least two because the third jet occurs. Using the bound three
for every factor would leave out some possible multiples in the case
$z=2$. These cases need separate tests. They can also benefit from
different auxiliary sizes. For example, E1 with $U=\lfloor W/2\rfloor$
at $z=2$ gives normalized margin floor $-580441$ at the numerical
corner $h=2,d=9,\delta=9D,g=5$. Raising $U$ to $\lfloor59W/100\rfloor$
gives a positive minimum. This corner belongs to the enlarged test
box and need not correspond to an actual factor.

## The quotient calculation

Use the scalar projection, full nonjoint supports, $A$ marked hits,
strict assignment, exceptional count and regular deletions of the
[eighth-rate proof](mca-eighth-minor.md). The signed tests with the
new cap are only on single remaining factors of index six linear in
the last jet. Use that proof's notation, adding $U$ to $C$ and $z$
to the actual degree tuple $c$. The new weight is nonnegative and
additive under multiplication of nonzero polynomials, by taking
the highest weighted parts. Therefore all multiples in the auxiliary
space are exactly the image of the monomial space under $C-c$.
The new weight is unchanged by translating the zeroth jet by the
received line. In the local image, omit the jet degree cap $V$ and
retain all the others, including $U$.

Use $N,J$ for the population and the sum of jet degrees, and primes
for the corresponding counts at $C-c$. Write $b_0=N-N'$ and use
$\iota$ for the slope, to distinguish it from the first jet exponent
$i$. For each integer $g\ge0$ set
$$
 q_g=(m+\iota(b-g))_+,\qquad
 \lambda_g=R(q_g;\widehat C)-R(q_g-g;\widehat{C-c}).
$$
Here $R$ is the interval rank, equal to zero at nonpositive order.
The hat omits $V$. The sufficient strict inequality is
$$
 b_0((m+\iota b)A-\iota(\delta+\eta))
 +N'\delta-D(J-J')-n\lambda_g>0 .
$$
For $b\ne4$ take $\eta=A-D$. In both $b=4$ rows, E6 and Q1, apply
the [single-factor contact bound](mca-eighth-minor.md) to take
$\eta=\min(A-D,(\delta-4D)/3)$. This is the [signed minor](mca-signed-minor.md)
at ordinary evaluation order. In detail the complementary determinant
has degree at most $D(J-J')-N'\delta$ by the primitive multiplication
map. At a site with $v$ marked rows the order is at least
$v q_g-\lambda_g$ because the enlarged image contains all products
of the reduced image with the factor and these products vanish on
the marked lifts. Thus the same contact sum gives the displayed
inequality as a contradiction to full evaluation rank on the quotient.
The extra cap costs nothing in the last geometric count, which can
still use the containing three-cap body.

At fixed $d,g$ this inequality is separately affine in $h$ and
$\delta$ off the stated breakpoint. Indeed the new bound is independent
of these variables, and $H-h_{\max}\ge\max(V,m+\iota b+W)$. As before,
check all four corners, include $\delta=D+3A$ where needed, and
test $0\le g\le b+\lceil m/\iota\rceil$. Beyond this range both
local ranks vanish.

## Data and coverage

Start with the [earlier signed table](mca-eighth-minor.md#2-exact-signed-certificate).
Keep its numerical split $Q=1447277727$ fixed even though $A$ changed.
Extend the upper weighted-degree endpoint of E1, E2d and E3 to
$T=\lfloor53D/4\rfloor=1778384882$. Add E3x by taking E3 with
$d=13$, $13D\le\delta\le T$, $H=90000000000$ and $\iota=39000$.
Use $U=\lfloor W/2\rfloor$ and the stated slopes for every E1, E2,
E3, E3x and E6 comparison, subject to the following replacements
only for $z=2$.

| Rows | $U$ | $\iota$ |
|---|---:|---:|
| E1, E6 | $\lfloor59W/100\rfloor$ | unchanged |
| E2d | 528598 | 40236 |
| E3 | 516136 | 40281 |
| E3x | $\lfloor55W/100\rfloor$ | unchanged |

E4a, E4b, E5, Q1 and Q2 still use the original four caps. The primary
and uniform comparisons have the following parameters. The columns
are in the order of the [old table](mca-eighth-minor.md#3-coverage-and-costs).

| Role | $m$ | $W$ | $H$ | $L$ | $V$ |
|---|---:|---:|---:|---:|---:|
| Primary | 67 | 64 | 3570 | 16 | 160 |
| Early | 121 | 119 | 5000 | 29 | 290 |
| Middle | 1200 | 1200 | 42750 | 300 | 2881 |
| Peel | 2200 | 2112 | 231000 | 528 | 5281 |
| Tall | 12000 | 11490 | 20000000 | 2959 | 28810 |
| Short | 6000 | 6060 | 112000 | 1515 | 14405 |

The primary surplus is $5840327980965136$. Use the previous corners,
replacing the Tall comparison for $w=6,\delta\ge13D$ by two tests.
The first applies at $\delta\ge T$ with the same other bounds, the
second at $\delta\ge13D$ with last exponent at least two. Thus Q1 and
Q2 still suffice on quadratics below $13D$. On linear factors, the
new E3x comparison covers the extra jet degree. Keep the same pair
calculation, direct boxes, projection and price formulas. Charge
exceptions on $(3570,160,66)$. In the direct linear case at degree
ten and index six, reserve $(229,10,6)$ whenever $229\le h\le234$.
This changes only the Early price, using $(3341,150,58)$ there.
A survivor belongs to the entry product, so its three maxima can be
subtracted before summing the removed factors and choosing the base
embedding. In every other case Early uses $(3570,160,64)$.

| Case | Prefix | Maximum last charge |
|---|---:|---:|
| Ordinary | 12087928256836413157122808160407665761 | 141239447795718926055947387586755576250 |
| Reserved | 10105359028214811531353811814184008801 | 142987138309268296484434792757907077414 |

Take the larger row sum. It is below $\lfloor P_{\rm BLS}/2^{128}\rfloor$
by **767811569403317215751958779738282474**. This proves the safety
claim. The [verifier](../../../scripts/probes/probe_mca_interval_minor.py)
uses six-dimensional lattice counts for the new local ranks and for the
global population and degree sum. The latter two follow by counting
multiplicities $2V+1-2t$ and $2V+2-2t$ on each jet layer $t\le V$,
then taking the difference. It also checks the remaining strips,
coverage and degree charges. Run it from the checkout root.

```sh
python3 -B scripts/probes/probe_mca_interval_minor.py
```

The arithmetic does not certify the geometric inputs in Lean.
The exact first failure remains open.
