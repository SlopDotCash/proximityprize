# Two obstructions to deeper integer pole labels

Two exact restrictions explain why the tested extensions do not yield a new
named-prime list ceiling. Both hold at arbitrary tree height. The first forces
antipodal pairing when two uniform path charts are imposed simultaneously.
The second says that retaining the complete first and second integer labels
identifies every support, even without a uniform path condition.

These are restrictions on specified constructions. They do not exclude
collisions of the evaluated field moments, nonuniform path profiles with equal
remainders, or other received words. No list safety bound, MCA bound, or new
production first-failure ceiling is asserted.

## Simultaneous cubic charts

Let the quotient grid have order $N=2^r$, and exclude $1,-1$ from a support
$T$. The negative-doubling tree has root exponent $N/2$ and parent map
$j\mapsto-2j\bmod N$. The root label is zero. The two children of any
internal node differ by $N/2$.

Suppose both $T$ and $-T$ have constant root-to-leaf selection sums, with
possibly different targets. Then

$$
T=-T,
\qquad\text{and the two targets are equal}.                 \tag{1}
$$

Here $-T$ means multiplication of the selected roots by $-1$, or addition
of $N/2$ to their exponents. This operation swaps the root labels of the two
children at every fork. It does not exchange their whole subtrees.

For completeness, allow arbitrary integer node labels. Within a subtree
write $u$ for the ordinary uniform path sum and $v$ for the exchanged path
sum with the root omitted. A leaf of label $a$ has $(u,v)=(a,0)$.
At a fork, let the child root labels be $a,b$, the common ordinary child sum
be $w$, and the exchanged sums with their roots omitted be $x,y$. The two
uniformity conditions give

$$
w=a+x=b+y,\qquad x+b=y+a.
$$

Subtracting yields $2(a-b)=0$, hence $a=b$ and $x=y$. Induction proves
$u=\text{root}+v$ and equality of every sibling pair. This is also the
fixed-point condition for the exchange, proving (1).

[AntipodalChartRigidity.lean](../../../ArkLib/Research/ProximityGap/Frontier/AntipodalChartRigidity.lean)
formalizes the actual uniform-path predicate, the sibling-root exchange, their
joint recursion and `uniform_exchange_rigid`. The final theorem assumes the
two ordinary path conditions; the joint recursion is derived from them.
The correspondence with dyadic roots and locator remainders is written here.

The proposed application was a common remainder modulo
$Y(Y^6-1)=Y(Y^3-1)(Y^3+1)$. At fixed support size, target and expansion phase,
the cubic construction fixes the first cubic remainder. Applying it to $-T$
fixes the second one. The theorem restricts precisely this simultaneous
**uniform-path** method. It does not prove that all locators with a common
remainder modulo $Y(Y^6-1)$ are paired in either named field.

### Exact population loss

Collapse each antipodal pair to one binary choice. The resulting complete
tree has $d=r-1$ levels. Let $C(d,u,s)$ count its supports of size $s$ and
constant path target $u$. Then

$$
 C(0,0,0)=1,\qquad
 C(d,u,s)=\sum_{a=0}^1\sum_i C(d-1,u-a,i)C(d-1,u-a,s-a-i).
$$

The original support has size $2s$. An independent recursion on the two
original charts, retaining their separate root labels and path sums, gives
exactly the same counts, including all targets and all sizes. The following
counts sum over **every** target and all sizes at most $\rho N+7$.
They do not impose expansion phases or any fixed polynomial remainder, so
they generously bound a fixed-degree construction using the degree-seven
denominator and support size at most $k/h+7$.

| Rate | Quotient order $N$ | Maximum support size | All counted supports |
|---|---:|---:|---:|
| $1/2$ | 128 | 71 | 32,312,108 |
| $1/4$ | 128 | 39 | 690,542 |
| $1/8$ | 256 | 39 | 13,370,094 |
| $1/16$ | 256 | 23 | 14,790 |

Every total is below the first named budget $2^{30}$, hence also below the
second named budget $2^{31}$. In particular, changing the fixed target, the
expansion phase, or the common multiplier cannot rescue this support family
at these sizes in one fixed presentation. This does not bound unions of
varying multipliers or presentations, nor constructions with extra leading
coefficient cancellations allowing larger supports.

## Complete first and second integer labels

For a root-to-leaf path, write $a_i,b_i\in\{0,1\}$ for selection in the two
oriented components. The Cayley relations give sufficient integer labels

$$
 S=\sum_i(-2)^i(a_i-b_i),\qquad
 U=\sum_i4^i(a_i+b_i).
$$

The pair $(S,U)$ uniquely determines **both entire binary strings**. No
path target, antichain condition, fixed weight or degree restriction is needed.
Indeed the base-four digits of $U$ lie in $\{0,1,2\}$, so $U$ determines every
occupancy $a_i+b_i$. Consequently it also determines their encoding in base
$-2$, which is the sum of the two individual encodings. Combining this sum
with $S$ determines both individual encodings. Binary expansions in base
$-2$ are unique, as follows by reducing modulo two and inducting on length.

[PoleMomentDigitRigidity.lean](../../../ArkLib/Research/ProximityGap/Frontier/PoleMomentDigitRigidity.lean)
proves `joint_injective` for arbitrary equal-length binary integer lists,
including the empty lists. Applying it along every leaf path recovers every
node of the two supports. This strengthens the earlier
[one-selection-per-path result](pole-product-correction.md): the same
singleton-class obstruction holds for arbitrary binary supports when both
**complete integer vectors** are fixed.

The connection to second derivatives is exact. With
$c_j=(1+\zeta^j)/(1-\zeta^j)$, $m=|T|$, and

$$
 s=\sum_{j\in T}c_j,\qquad u=\sum_{j\in T}(c_j^2-1),
$$

the locator satisfies

$$
 2L'_T(1)/L_T(1)=m+s,\qquad
 4L''_T(1)/L_T(1)=(m+s)^2-2m-2s-u.
$$

For inverse pairs, $s$ uses the differences $a-b$, whereas $u$ uses the
occupancies $a+b$. Under negative doubling the child sums multiply the
first statistic by $-2$ and the second by $4$, as proved in
[PoleProductCorrection.lean](../../../ArkLib/Research/ProximityGap/Frontier/PoleProductCorrection.lean).
Equality of complete integer vectors suffices for equality of the evaluated
statistics, but the converse is not asserted. Fixing just the two field
values can still admit collisions. Thus this result rejects a particular
excessively fine second-order grouping, not all second-order corrections.

## Validation and remaining work

Run, with assertions enabled:

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/AntipodalChartRigidity.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PoleMomentDigitRigidity.lean
python3 -B scripts/probes/antipodal_chart_rigidity.py
```

All thirteen public Lean declarations have explicit axiom checks, using only
`propext`, `Classical.choice`, and `Quot.sound`, or fewer. The probe independently
exhausts 16,452 actual-root subsets at orders 4, 8 and 16, compares the two
production counting recurrences, and checks all 87,381 pairs of binary strings
through length eight. It also differentiates locator products for every one
of the 32,768 supports avoiding 1 at order 16, separately in each named prime,
and checks both derivative identities. These small-field-order checks use
the actual production primes; they are validation, not a transfer argument.
The production finite census and cyclotomic interpretation remain external
to Lean.

The half-rate exploratory census also tested richer first-label mergers in
four-level blocks and found no improved prefix over the earlier 2,294-site
and 820-site gains. That larger search is not part of this certificate. The
useful remaining directions require coarser evaluated moment labels, a
nonuniform chart construction, or a different common polynomial mechanism.
