# Three simultaneous replies at the BLS list radii

**One batch suffices for a $2^{-128}$ overall error bound** in a modified
scalar fold at all four [pinned list radii](pinned-list-floors.md). Each
input row returns three base-field elements. The challenge selects one
linear map with three outputs. This replaces the three ordinary evaluations
in the [earlier comparison](deep-list-budget.md) and avoids waiting for
a first reply before choosing the remaining checks.

[Wang and Xiang, Proposition B.3](https://opencryptology.org/2026/2019.pdf#page=50)
give the optimal worst-case annihilation probability for a given number of
linear checks. Combining that result with the
[BEEP triple count](https://opencryptology.org/2026/2930.pdf#page=16)
shows that two simultaneous outputs cannot certify this target **via the
same estimate and list caps**. This is a limit on the estimate. It leaves
other proofs, smaller lists and other protocols open.

## The experiment

Use a length-$2^{30}$ scalar Reed–Solomon code of dimension $k$ over the
BLS scalar field $\mathbb F_q$. Fix the received words first. Send one
fresh public seed for a linear map $\Phi$ from $k$ message coefficients
to three field elements. Collect all three replies per input row before
drawing the uniform folding scalar. The same map is used for all rows.

A consistent candidate must agree on at least $n-e$ sites and map to
the folded replies. Count a failure if even one such candidate cannot
be explained by input codewords on the same sites with the individual
replies and that same folded codeword. The argument also covers any
positive finite width and any number of independent scalar coefficients,
with the optional fixed constant term in
[the projection theorem](deep-batch-directions.md).

Let $\epsilon$ upper-bound $\Pr[\Phi f=0]$ for every fixed nonzero
coefficient vector $f$. A linear map sends each triple difference of
consistent candidates to zero. That difference is fixed before the
seed when counting *all* triples in the initial lists. The one-batch
bound from the [pair and triple proof](deep-batch-directions.md) is
therefore
$$
 H\left(\frac{e+1}{q}+L\epsilon^{1/3}\right),
 \qquad H=\left(\frac q{q-1}\right)^2 .
$$
Here $L$ is the **specific** rate-dependent list cap in the
[pinned replay](../../../scripts/probes/replay_pinned_list_floors.py).
Rounding it up to the full prize budget could consume the slack needed
for the line term. Independence of the three outputs is unnecessary.
Every output must be checked.

## An explicit seed

Use $K=\mathbb F_q[T]/(T^4-5)$. The probe checks $q\equiv1\bmod4$
and $5^{(q-1)/2}=-1\bmod q$. Hence neither $5$ nor $-5$ is a square.
A linear factor would make $5$ a fourth power. In a factorization
$(T^2+aT+b)(T^2-aT+d)$ the linear coefficient forces $a=0$ or $b=d$.
The quadratic and constant coefficients would then make $5$ or $-5$
a square, respectively.

Draw $z=(z_0,z_1,z_2,z_3)$ in the power basis. The first three coordinates
are independent uniform field elements. The last is independent and
uniform on a public set of $S$ field elements, either the whole field or
the integers from zero through $2^b-1$. Independently draw three more
uniform field elements $r_0,r_1,r_2$. For $y=f(z)$ return
$$
 (y_0+r_0 y_3,\ y_1+r_1 y_3,\ y_2+r_2 y_3).
$$
This map is linear in the message. For nonzero $f$, at most $k-1$ of
the $q^3 S$ possible points are roots. For nonzero $y$ the projection is
zero for one choice of the mask if $y_3\ne0$, and for none otherwise.
Thus
$$
 \epsilon\le q^{-3}+\frac{k-1}{q^3 S}.
$$
This uses seven uniform base-field draws when $S=q$, or six such draws
and $b$ independent bits. These counts exclude the subsequent folding
coefficients. Exact uniform field sampling may require rejection of
some bit strings.

## Arithmetic and limits

Put $R=2^{128}$ and $D=(q-1)^2-Rq(e+1)>0$. Cubing gives the admissible
kernel probability $\epsilon_*=(D/(R q^2 L))^3$. Substituting the
constructed family gives the integer check
$$
 (R q L)^3(S+k-1)\le D^3 S.
$$
The middle column below gives the smallest $b$ passing this comparison
for $S=2^b$. One common implementation can take **37 extra bits**.

| Rate | Errors $e$ | Extra bits after six field draws | Lower bound on uniform seed bits |
|---|---:|---:|---:|
| 1/2 | 347,262,783 | 35 | 792 |
| 1/4 | 594,075,856 | 35 | 791 |
| 1/8 | 756,446,318 | 37 | 790 |
| 1/16 | 862,745,373 | 33 | 789 |

For any distribution of linear maps to $t<k$ coordinates, averaging
over nonzero inputs gives the [projective lower bound](https://opencryptology.org/2026/2019.pdf#page=50)
$$
 \max_{f\ne0}\Pr[\Phi f=0]\ge\frac{q^{k-t}-1}{q^k-1}
 \ge\frac1{2q^t}.
$$
For $t=2$, the list term alone is too large because
$(RL)^3>2q^2$ at every rate. For $t=3$ the explicit construction passes.

The last column concerns the size of a uniform seed space, a different
question from the number of replies. Any $\lfloor(k-1)/3\rfloor$ maps
to three coordinates have a common nonzero kernel vector by counting
the linear equations. A smaller family would have a nonzero vector
annihilated with certainty. Thus a uniform seed with $M$ possibilities
and worst-case probability at most $\epsilon_*$ must satisfy
$M\ge\lfloor(k-1)/3\rfloor/\epsilon_*$. The table lower-bounds
$\lceil\log_2 M\rceil$. The construction does not attain this lower bound.

## Verification and scope

The [Lean checks](../../../ArkLib/Research/ProximityGap/Frontier/DeepBatchLinearChecks.lean)
prove the coarse ratio inequality and integer comparisons at all four
rates, including the preceding bit choice and the seed lower bounds.
The [Python reference](../../../scripts/probes/probe_deep_linear_checks.py)
checks the arithmetic independently and implements the reply map.
It tests the quartic relation and linearity at BLS and exhausts the
projection on $\mathbb F_5^4$ and nonzero base polynomials of degree
at most two in a small example. The extension-field proof and its
application to the sampled fold are written.

~~~sh
python3 -B scripts/probes/probe_deep_linear_checks.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/DeepBatchLinearChecks.lean
~~~

The reference uses a linear pass over coefficients and quartic-extension
arithmetic. It has not been benchmarked at production length. A protocol
must enforce these linear checks on the encoded message. A scalar
point-opening interface by itself does not do that. The map need not
respect products, so the argument does not implement affine polynomial
folding. The estimate averages over the seed and the final coefficients.
It supplies no per-round knowledge guarantee, no zero-knowledge result
and no improvement to an ordinary prize threshold.
