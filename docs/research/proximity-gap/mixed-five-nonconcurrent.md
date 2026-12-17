# The two-slot contraction when the lines have no common point

This is the nonconcurrent case of [the dimension-134 argument](mixed-five-cuts.md)
for [#4783](https://github.com/SlopDotCash/proximityprize/issues/4783).
Keep its hypotheses, including the original word, its marking,
$M>B=154095187621958656428822154526901524485$, and the BLS half-rate
test at $549453955$ hits on the length-$2^{30}$ smooth grid.
The proof below only uses the two surviving strings **013036** and
**013136**. It leaves the concurrent case to the linked argument.

## The lines

Use independent generic evaluations to shorten the two spaces.
Write $K_{ij}$ for the multiplication kernel on $U_i\otimes V_j$,
with dimension $\kappa_{ij}=ij-R(i,j)$. Fix a flag through $U_5$
up to $U_8$, with the same $V_5$. In both strings
$$
 R(4,4)=15,\quad R(4,5)=R(5,4)=17,\quad R(5,5)=19 .
$$
For $5\le i\le8$ the simultaneous floors $L$ give
$L(i,4)=2i+7,\ L(i,5)=2i+9$. This uses the actual rectangles in
the [final degree test](mixed-five-cuts.md#final-degree-test).
These are also upper bounds by concavity from rows four and five.

For a fresh point $x$ let $B_x$ be the image of $K_{55}$ after
evaluating the first slot at $x$. This is a subspace of $V_5$.
Its dimension is $\kappa_{55}-\kappa_{45}=3$. The image of $K_{i5}$
is the same $B_x$ since it contains this space and
$\kappa_{i5}-\kappa_{i-1,5}=3$. Also $B_x$ lies in the kernel of
evaluation at $x$ by the diagonal condition. Thus
$$
 D_x=B_x^\perp\subset V_5^*
$$
has dimension two and contains the evaluation functional. The
projective lines $\mathbf P(D_x)$ span the entire projective
four-space because the evaluations span the dual.

If two independently generic lines meet, the whole family is
concurrent. Indeed the incidence condition is closed on the locus
of constant rank, so each generic line meets two fixed distinct
members. A line meeting both passes through their intersection or
lies in their plane. The parameter curve is irreducible and the
plane alternative contradicts spanning. Conversely a common nonzero
functional in the $D_x$ kills the second-slot support of $K_{55}$,
since contractions by evaluations span all contractions. This is
exactly the hyperplane case treated in the companion proof.

## Two orders of evaluation

Suppose now that the lines are not concurrent. For independent $x,t$,
$D_x$ and $D_t$ span four dimensions. Thus $\dim(B_x\cap B_t)=1$.
A further generic locator cut $V_4\subset V_5$, independent of both
points, misses this one-dimensional subspace. This follows by
evaluating a nonzero polynomial at a fresh point.

Take a tensor in $W_2(U_i,V_j)$ for $5\le i\le8$ and $j=4,5$.
It is symmetric in two message slots and vanishes on either
message-locator diagonal. Evaluate those slots at $x,t$ respectively.
Holding the second slot at $t$ first leaves a tensor in
$K_{ij}\subset K_{i5}$, so the double evaluation belongs to $B_x$.
Reversing the order puts the **same vector** in $B_t$.

* For $j=4$ the vector also lies in $V_4$, hence vanishes.
  In particular the first contraction has zero image.
* For $j=5$ contract at $x$ first. The resulting space lies in
  $K(U_i,V_5\cap\ker\operatorname{ev}_x)$. Its evaluation in the
  remaining message slot at each fresh $t$ costs at most one
  dimension. Evaluate at $i-3$ such points. This is injective on the
  space since the joint kernel is contained in a generic $K_{34}=0$.
  The $i-3$ cuts are independent of $x$ and of all previous cuts.
  Thus the image of the first contraction has dimension at most $i-3$.

This argument never imposes the original word anew on a shortened pair.
The word is used in bounding $M$ by the initial graded sum.

## Numerical consequence

In the usual majorant for the dimension at order two, replace its image
term $(i(j-1)-L(i,j-1))$ by zero at column four and by $i-3$ at column
five for rows five through eight. Every kernel term remains in the
recurrence. Every higher order still uses the ordinary contraction
with the improved child terms. Equivalently subtract
$$
 \sum_{i=5}^8\left[
    (3i-L(i,3))\binom{131-i}{r-i}
    +(i-4)\binom{130-i}{r-i}
 \right]
$$
from the old sum. The coefficient $i-4$ uses
$4i-L(i,4)-(i-3)=i-4$. In the summed recurrence each subtraction
propagates by Pascal from its own cell. Thus overlapping paths do
not subtract the same term twice.

| String | Surviving $(r,k_0)$ classes before this step | Largest revised bound for $M$ |
|---|---:|---:|
| 013036 | 21 | 151994523135057332690747702969965002876 |
| 013136 | 28 | 152607767263997996498960818568442309099 |

Both maxima occur at $r=67,k_0=8$ and contradict $M>B$. As in
the degree test, the last class $k_0=11$ includes larger values using
weaker pencil bounds. Run
`python3 -B scripts/probes/probe_mixed_five_nonconcurrent.py`.
The [verifier](../../../scripts/probes/probe_mixed_five_nonconcurrent.py)
checks the forced ranks, the full degree-by-degree recurrence and the
independent path calculation. The incidence and contraction arguments
are written proofs.

## Lean arithmetic

[MixedFiveCuts.lean](../../../ArkLib/Research/ProximityGap/Frontier/MixedFiveCuts.lean)
checks `two_slot_price` by kernel reduction. It uses the factorial
formula for binomial coefficients and the degree test for classes
below eleven. To check the translation, let $z=\kappa_{53}$ and
write $C(i,j)=\binom{135-i-j}{r-i}$,
$T(i,j)=\binom{136-i-j}{r-i+1}=\sum_{v\ge j}C(i,v)$.
In the following formulas $k$ denotes the degree class $k_0$, capped
at eleven. From the pencil edge subtract $\binom{131-k}{r-2}$ for
the order-one gain. The remaining first-order charges are

* $T(3,2)+\sum_{j=3}^5[T(3,j)-T(3,k+5-j)]$ on row three,
* $T(i,2)$ on each row $4\le i\le25-k$, less
  $T(i,\max(3,25-k-i))$ if $i\ge26-2k$,
* $C(4,3)+C(4,4)+(1-z)C(5,3)+zC(22-k,3)$ in addition.

The order-two subtraction above then uses $3i-L(i,3)=i-5+z$.
The verifier compares the compressed price with the expanded calculation
before testing which old totals were over budget. The Lean inequality
assumes this path price as an upper bound on the population. The formal
result does not by itself exclude dimension 134.
