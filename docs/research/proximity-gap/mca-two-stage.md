# Two auxiliary sizes in the third-order MCA bound

Take $n=2^{30}$ and tolerance $2^{-128}$. For prime fields of size
at least the BLS12-381 scalar prime, on **every injective grid** of this
length and at every positive interleaving width, we get the following
written bounds.

| Rate | Sufficient agreements $A$ | First failure at least |
|---|---:|---:|
| 1/4 | 487,250,000 | **586,491,825** |
| 1/8 | 324,550,000 | **749,191,825** |
| 1/16 | 216,150,000 | **857,591,825** |

These are lower bounds on the first failing integer, not exact thresholds.
The [rank proof](mca-third-flags.md) gives an exact formula for a local
interpolation problem. The [verifier](../../../scripts/probes/probe_mca_two_stage.py)
checks the global arithmetic. Lean checks the
[replacement recursion and polynomial identity](../../../ArkLib/Research/ProximityGap/Frontier/McaThirdFlags.lean),
[contact estimate](../../../ArkLib/Research/ProximityGap/Frontier/McaThirdTangent.lean),
[linear algebra](../../../ArkLib/Research/ProximityGap/Frontier/McaQuotient.lean)
and [numerical comparisons given the counts](../../../ArkLib/Research/ProximityGap/Frontier/McaThirdBudget.lean).
The polynomial-space argument, generating series, computed inputs, geometry
and final implication for MCA have no end-to-end Lean verification here.

## Why change the auxiliary size?

The [single auxiliary argument](mca-third-quotient.md) spends a large
degree allowance on all factors it removes. At quarter rate the few
remaining factors can require much more interpolation freedom than
the early factors. Paying for the most expensive equation from the
beginning is wasteful. We first show that any product left by a modest
interpolation fits a much smaller set of simultaneous degree bounds.
We then change the embedding and repeat the argument on that product.
The last count becomes affordable because a sufficiently small index
makes the differential equation linear in its top derivative. The
switch of embedding and the final elimination are the key additions
to the previous proof.

## 1. Inputs common to the three rates

Use the notation and proofs of [third-order interpolation](mca-third-quotient.md).
In particular $k$ is the dimension, $D=k-1$, $\gamma=A-D$, and
$\theta=kn/A$. The profile $(m,W,V,H)$ caps derivative index, total
jet degree and total jet plus scalar degree at $W,V,H$ respectively,
with strict cutoff $mA$ on $X$-degree plus $D$ times jet degree.
Replace the local rank bound there by
[the paired weight formula](mca-third-flags.md#1-formula). Only the
upper-bound part of that formula is needed. Keep the strict factor
assignment, fixed-scalar argument, component descent, graph degree
estimates and all-width reduction unchanged.

For clarity, if a surviving product $G$ has actual caps $(h,d,w)$
in scalar-plus-jet degree, jet degree and derivative index, and
$\Delta(G)\ge\delta$, a sufficient quotient test is
$$
 \gamma\sum_{i\ge1} N\left(H-ih,\,
       \min\left(V-id,\left\lfloor
       \frac{mA-1-i\delta-(i-1)\gamma}{D}\right\rfloor\right),\, W-iw\right)
       <\Sigma .
\tag{1}
$$
Here $N$ counts the scalar and four jet exponents under the displayed
caps, zero for a negative cap, and $\Sigma=mAC_*-DJ_*-nR_*$ is the
interpolation surplus. Indeed, at the $i$th strip the relaxed cutoff
is $mA-i\Delta(G)-(i-1)\gamma$ and at most $\gamma$ powers of $X$
are lost per monomial. This is [the quotient telescope](mca-third-quotient.md#3-removing-factors-with-an-auxiliary-equation)
with the degree lower bound retained. Its left side decreases weakly
in each of $h,d,w,\delta$. A test at smaller caps is safe even if
that combination of caps cannot occur. Normally take $\delta=Dd$.

For the eighth and sixteenth rates use the following two profiles
and exactly the removal and regular calculations in
[sections 4–6](mca-third-quotient.md#4-exceptional-solutions-and-the-cost-of-removal).

| Rate | Primary | Auxiliary | Scalar floor | Dilation |
|---|---|---|---:|---:|
| 1/8 | $(49,46,118,2061)$ | $(600,570,1450,30000)$ | 6 | 15 |
| 1/16 | $(56,64,179,2756)$ | $(1200,1308,3865,48000)$ | 13 | 22 |

Both primary indices plus two are divisible by six, as required for
the monomial embedding. The exact comparison at the smallest height
exceeding the regular budget gives the following numbers.

| Rate | Degree pairs | Worst $(h,d,w)$ | Maximum debit | Surplus left |
|---|---:|---|---:|---:|
| 1/8 | 4862 | $(190,8,5)$ | 728559531826476097552452 | 5097190994764862929340 |
| 1/16 | 10447 | $(207,15,7)$ | 46510366337545866987727398 | 483433717297796314107730 |

## 2. The quarter-rate transition

Use four profiles. The two final ones differ only in scalar height.

| Role | $(m,W,V,H)$ | Surplus |
|---|---|---:|
| Primary | $(53,40,96,1853)$ | 5477205610394 |
| Early | $(140,111,254,4600)$ | 24995228617580573932 |
| Short | $(1200,936,2178,18000)$ | 4562624545838309866142392 |
| Tall | $(1200,936,2178,600000)$ | 240816388416305229882626392 |

As before, charge all lower-order witnesses and all singular witnesses
of the original product separately. Retain the witnesses assigned to a
unique regular order-three factor. We can discard factors with no assigned
regular witnesses. The early test (1) passes at
$(601,1,3),(1,25,3),(1,1,10)$, each with $\delta=Dd$. Thus as long as
any of $h\le600,d\le24,w\le9$ fails, a proper auxiliary intersection
removes at least one factor. Stop when all three bounds hold or the
product becomes empty.

For the late tests we need a further degree constraint. For an assigned
strict factor $f$ let $m_x=\nu_x(f)$ and let $S$ be its evaluated
highest partial. At every agreement site $m_x\le\operatorname{ord}_x S+1$.
A loss of one requires $m_x\ge4$ by the constant-coefficient consequence
of the [triple commutator](mca-third-quotient.md#2-strict-factors-and-fixed-scalar-variations).
Thus $3m_x\le4\operatorname{ord}_x S$ even at sites with zero contact.
Summing and using strictness gives
$$
 3(\Delta(f)+1)\le3\sum_xm_x\le4\deg S\le4(\Delta(f)-D).
$$
Consequently $\Delta(f)\ge4D+3$. Any remaining product with an
assigned regular witness has $\Delta(G)\ge4D$. No strictness assertion
about the product as a whole is needed.

The tall test at $(1,1,5)$ with $\delta=4D$ therefore permits further
removals whenever $w\ge5$. Each factor remains regular at its assigned
witnesses as the other factors are removed. Strictness still refers
to the original factor. Every order-three factor has index at least
three. When $w\le4$ at most one remains.

### Charging the two rounds

Write $P_j$ and $B_j$ for the volumes and descent costs from
[the first ledger](mca-third-quotient.md#4-exceptional-solutions-and-the-cost-of-removal).
For the original embedding $(1853,96,42)$ the volumes are
$$
 (P_3,P_2,P_1,P_0)=(34035533280,1424863062,33934572,346560).
$$
For the product present at the transition, use $(600,24,12)$, of
normalized volume $P'_3=62375040$. The index 12 covers the two shifts
since $9+2\le12$. Both embeddings satisfy the integer decomposition
argument. The early equation has degree at most three in the first
embedding. Both final equations have degree at most 1000 in the second.

For each round fix the product present at its start. The removed
factor loci are distinct components of its hyperplane section, so
their degrees sum to at most the corresponding volume. Each factor
gets its own proper intersection. Recover the prolonged graph of the
fixed product, whose highest partial is nonzero at all the relevant
witnesses. The three-dimensional count from
[the removal proof](mca-third-quotient.md#regular-factors-removed-by-the-quotient-argument)
applies unchanged. In particular the terminal affine family fits the
curve charge since both heights times $k$ exceed $n-A+1$. The second
round requires no new singular allowance. Its witnesses are a subset
of the original regular ones. This applies also to a last factor removed
in section 3 below.

The combined allowance is
$$
 \mathcal E=5\cdot1853+(P_3+P_2)B_3+P_1B_2+P_0B_1
                +4(3P_3+1000P'_3)k^3 .
$$
This leaves
$$
 R=\lfloor P_{\rm BLS}/2^{128}\rfloor-\lceil\mathcal E\rceil
   =112008278060755008763499638089067262911 .
$$

## 3. Eliminate the highest derivative on the last factor

For $w=3,4$ we have
$G=S(X,Z,U_0,U_1)U_3+F(X,Z,U_0,U_1,U_2)$.
Indeed a term containing $U_3$ has remaining index at most one.
On $S\ne0$ the graph is an open subset of affine four-space.
Here $U_3=-F/S$ and the next jet is recovered by differentiation,
so this chart is isomorphic to the regular prolonged graph.
Write $\mathcal D_0=\partial_X+U_1\partial_{U_0}+U_2\partial_{U_1}$.
The higher jets are $Y_{3+i}=M_i/S^{i+1}$ with
$$
 M_0=-F,\quad
 M_{i+1}=S\mathcal D_0M_i-F\partial_{U_2}M_i-(i+1)M_i\mathcal D_0 S .
$$
The denominator grows by one power because $\partial_{U_2} S=0$.
The caps of $M_i$ are at most
$(h,d,w)+i(h-1,d-1,w-2)$. Indeed $S$ loses $(1,1,3)$ and the shifts
in $\mathcal D_0$ increase the last cap by at most one. In the middle
term $\partial_{U_2}$ loses $(1,1,2)$.

Set $a=\max(h,4)-1$, $b=\max(d,3)-1$ and $q=w-2$. The four cleared
equations of orders $k$ to $k+3$ lie in the support with caps
$(k+4)(a,b,q)$ since $i\le k$. Use the embedding of the four coordinates
with caps $2(a,b,q)$. It contains the constant and coordinate monomials
and has integer decomposition. To see this distribute the exponent of
$U_2$ first, then $U_1$, then $U_0$ and the scalar exponent, as the
index cap is even and no larger than the jet cap. All four equations
have embedding degree at most $(k+4)/2$. The first three cut properly
at the chosen points by fixed-scalar rank. A curve where the last cut
is improper has one affine family by the original argument. The degree
of a curve with varying scalar is at least $2a$ because the embedding
contains all scalar powers through $2a$. Thus the last cut covers
$(k+4)a\ge n-A+1$ labels. The constant-scalar case costs at most one.
Multiplying by the normalized volume gives a bound
$$
       C(h,d,w)=(k+4)^4\left(3q^2(2ab-b^2)-3a q^3+7q^4/8\right).
$$
If $C\le R$ count directly. Otherwise use (1) at the current caps,
with $\delta=Dd$. Use the short auxiliary for $w=3$ or $d\le8$ and
the tall one otherwise. This last proper intersection, when needed,
is already covered by the second-round charge.

## 4. Reproducing the checks

```sh
python3 -B scripts/probes/probe_mca_two_stage.py
```

The [verifier](../../../scripts/probes/probe_mca_two_stage.py) requires a
C++17 compiler. It compares each primary layer with a separate greedy
sum and uses the population controls of the
[earlier verifier](mca-third-quotient.md#exact-counts).
For quarter rate it checks 47 final degree pairs and 27,648 heights
across them. By monotonicity of (1) it needs only the smallest height
with $C>R$ in each pair. Together with the four earlier tests this gives
the following ledger.

| Auxiliary | Tests | Largest loss at $(h,d,w)$ | Largest loss | Remaining surplus |
|---|---:|---|---:|---:|
| Early | 3 | $(1,25,3)$ | 24189601307248843720 | 805627310331730212 |
| Short | 22 | $(155,8,4)$ | 4510203776895666985717615 | 52420768942642880424777 |
| Tall | 17 | $(134,9,4)$ | 239082312992539423690115595 | 1734075423765806192510797 |

Thus every removal required by the proof is possible. In all three
rates the selected bad labels number at most the BLS budget, hence at
most the field budget. A witness for a larger agreement requirement
is among those covered at $A$. This proves the stated lower bounds
$n-A+1$ including the integer rounding.
