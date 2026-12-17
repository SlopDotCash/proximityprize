# A six-cycle sieve for every smooth order-32 field in the missing budget band

Let $B=\lfloor q/2^{128}\rfloor$. On every multiplicative coset of order
32 over a finite field of size $q$ with **1128 through 1412** as budget,
no nine sites in a received plane can form a twelve-triple Hesse
configuration. The statement concerns the projection of the sites onto
the evaluation coordinate. The received ordinates are unrestricted.

Consequently, at dimension two and every positive finite interleaving
width, **every budget 1399 through 4959** has first MCA failure **29**
and first list failure **31**, both counted in errors. Indeed, use the
[1399 plane count](four-hit-hesse-exclusion.md) for the new range and the
[odd-characteristic bound](affine-four-hit-rigidity.md) from 1410 on.
The corresponding real good radii are $[0,29/32)$ and $[0,31/32)$.
This adds fourteen budgets to the [earlier 1413 result](affine-plane-defect.md).
It leaves the smooth-grid four-agreement extremum open. Without the
smoothness hypothesis [1136 is attainable](four-hit-elliptic-obstruction.md).

## Forget the order of the edges in two opposite matchings

Use the [six projected values](four-hit-hesse-exclusion.md) $a,b,c,d,e,f$
at $P_0,P_1,P_6,P_3,P_4,P_7$. They are distinct 32nd roots after
rescaling, and satisfy $A^2+AB+B^2=0$ with
$A=(a-d)(e-f)(b-c)$ and $B=(d-c)(b-e)(a-f)$.
Here $B$ denotes a product only within this calculation.
Take the cycle $a,d,c,b,e,f,a$. Write $z$ for a primitive root of order 32.
Record two multisets of nonzero exponents modulo 32,

    z^u = (a/d, c/b, e/f),       z^v = (c/d, e/b, a/f).

Each side has the same product $z^s=ace/(dbf)$. Set
$U=\prod_j (1-z^{u_j})$ and $V=\prod_j(1-z^{v_j})$.
Then $dbf U=A$ and $dbf V=-B$, including the minus sign. Thus

$$
W=z^{-s}(U^2-UV+V^2)=0.
$$

This necessary test permits every pair of three-element multisets with
equal sum, including pairs for which there is no simple six-cycle.
Permuting the three entries independently and interchanging the two
multisets leaves the test unchanged. These are the only reductions
needed for the full replay.

## Integer norms and field sizes

Lift $z$ to a primitive complex 32nd root. Conjugation sends $U,V$ to
$-z^{-s}U,-z^{-s}V$, respectively, so $W$ is real. Also $U/V$ is real
and nonzero, hence $W$ is nonzero since $t^2-t+1>0$ for real $t$.
Its norm from the degree-eight real subfield to the rationals is a
nonzero integer. If the original identity holds in characteristic $p$,
then $p$ divides this integer. Indeed $z^{16}=-1$ in the finite field,
so the homomorphism reducing the integer polynomial at the chosen root
kills one of the conjugate factors in the product.

The [verifier](../../../scripts/probes/probe_hesse_budget_sieve.py)
works in $\mathbb Z[z]/(z^{16}+1)$. For $W=E(z^2)+zO(z^2)$ the first
quadratic norm is $E(z^2)^2-z^2O(z^2)^2$. Three such steps give the norm
to $\mathbb Q(i)$. The input is real, so the result is rational and
each real conjugate occurs once. The program checks the imaginary
coefficient vanishes and the absolute bound $192^8$. The optional
symmetry reduction acts by all odd multipliers modulo 32, which permute
the norm factors.

| Exact inventory | Count |
|---|---:|
| Unordered multiset pairs | 467,856 |
| Orbits under the odd multipliers | 30,760 |
| Distinct positive norms | 10,919 |
| Distinct prime divisors by trial division | 3,492 |
| Eligible powers in the stated budget band | 38 |

The largest norm is $2^{48}$ and the largest prime divisor is
12,698,062,260,097. For each divisor $p$, enumerate every positive power
$q=p^j$ below $1413\cdot 2^{128}$. Require $q\ge1128\cdot 2^{128}$ and
$32\mid q-1$. Outside characteristic three the two roots of $s^2-s+1$
have order six, so also require $3\mid q-1$. Characteristic three is
allowed in this step. The only survivor with budget at least 1399 is
$q=162079^8$, at budget 1399.

## Complete the frames in small fields

Every remaining prime satisfies $p\equiv1\pmod 3$. Both possible
values of the frame parameter $s$ thus lie in the prime field. The roots
of order dividing 32 lie either there or in its quadratic extension.

* For $p\equiv1\pmod{32}$ the program constructs the subgroup directly.
* For $p\equiv-1\pmod{32}$ use $i^2=-1$ and the norm-one circle.
  The elements $((1-t^2)+2it)/(1+t^2)$ run through the circle except
  $-1$. The program checks the exact order of its generator. Multiply
  the subgroup by a norm-one element outside it, avoiding the pole.
  On the translated subgroup, $x+iy\mapsto y/(1+x)$ is the fractional
  linear map $w\mapsto(w-1)/(i(w+1))$. Its image is in the prime field.
  This postcomposition preserves projections by linear forms. All
  32 images are checked to be distinct.
* For the one prime $p=14449\equiv17\pmod{32}$ use a nonsquare $w$
  of order 16. The checker computes directly with pairs modulo $T^2-w$,
  and verifies that $T$ has order 32.

The group acts transitively on the projected values by postcomposition,
also after conjugating through the fractional linear map. Fix the image
of $P_0$ and try all $31\cdot30\cdot29\cdot28=755160$ ordered choices
for the other four frame values. The denominator may be normalized to one
at $P_6$. Its other two coordinates are forced to
$g=(d-c)/(a-d)$ and $h=(e-c)/(b-e)$. For a point $(l,r,t)$ the projected
value is

$$
\frac{lga+rhb+tc}{lg+rh+t}.
$$

Check $P_7=(s,1,1)$ and $P_8=(1,1-s,1)$, rejecting zero denominators,
repeated images and images outside the grid. The normalized source
coordinates are forced by the incidence relations, so no choice of
remaining numerator or denominator is suppressed. Among **57,392,160**
frames, **13,620** give a sixth distinct image. **None** give a seventh.
For $162079$ each parameter gives 300 sixth images and zero seventh
images. As a positive control over $\mathbb F_{97}$, each parameter gives
2808 full projections, including the final tests at $P_2=(s,1-s,0)$ and
$P_5=(s,1-s,1)$.

## Verification boundary

Run both replays from the repository root.

    python3 -B scripts/probes/probe_hesse_budget_sieve.py
    python3 -O -B scripts/probes/probe_hesse_budget_sieve.py --all-pairs

The second run evaluates all 467,856 pairs separately. The two inventories
and the projection counts agree. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/FourHitHesseExclusion.lean)
proves the parameter identity, the six-cycle algebra, the exceptional
field's budget, the point inequality and the numerical summation. The
norm argument, complete enumeration and application to the operational
threshold are written proofs with exact arithmetic checks.
