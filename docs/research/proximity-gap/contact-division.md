# Dividing all the primary equations at once

There is a way to count many of the words on the exceptional
hypersurfaces in the same calculation as the words off them. A factor
which uses up local contact usually frees at least as much degree when
we divide it out. The exception of interest is a factor whose equation
has **no nonzero polynomial variation** at the word. On its regular
locus the [Taylor gradients](saturated-contact.md) can then cut all
the way down to points.

The degree convention matters here. The primary equations in
[isolated solutions at low rates](isolated-low.md) charge $D$ per
jet variable, where $D=k-1$. With this convention the division costs
no multiplicity for a regular solution having a nonzero variation.
When a support instead gives the $i$th jet a discount of $i$, a
correction is needed. We give both inequalities below. Neither
requires a generic received word.

## Contact on a single factor

Use the order-$r$ forward chart at a received pair $(a,y_a)$,
$$
 X=a+T,\qquad Y_0=y_a+TU_0,\qquad
 Y_i=U_{i-1}+TU_i\quad(1\le i\le r).
$$
Let $g_a(H)$ be the order in $T$ with all $U_i$ free and let
$\sigma_E(H)=\sum_{a\in E}g_a(H)$. We use only nonzero polynomials.
The substitution is invertible over the rational function field in
$T$, so the order is finite. Orders add on products. For a monomial
$X^bY^\alpha$ take the maxima
$$
 \Delta_0(H)=\max(b+D|\alpha|),\qquad
 \Delta_*(H)=\max(b+D|\alpha|-\textstyle\sum i\alpha_i).
$$
Both degrees add on products, by multiplying the highest homogeneous
parts in the respective gradings. Assume $1\le r\le D<A=|E|$ and
let $f$ have degree at most $D$ with $f(a)=y_a$ on $E$.

If $H(X,j_rf)\ne0$, the forward chart admits the actual jets by the
product rule applied to $f-y_a=(X-a)((f-y_a)/(X-a))$. Thus
$\sigma_E(H)\le\Delta_*(H)\le\Delta_0(H)$ by root counting.
If $H(X,j_rf)=0$, write $A_i=H_{Y_i}(X,j_rf)$ and suppose $A_r\ne0$.
Let $t$ be the dimension of the space of degree-at-most-$D$ polynomials
$v$ with $\sum_i A_i v^{[i]}=0$. When $t>0$, the
[saturated-hit argument](saturated-contact.md#1-a-sharp-contact-inequality)
gives
$$
 \sigma_E(H)\le\deg A_r+D+1-t
 \le\min(\Delta_0(H),\Delta_*(H)+r)+1-t.                 \tag{1}
$$
Indeed each saturated hit forces all variations to vanish, so at most
$D+1-t$ hits can be saturated. The other orders are covered by the
separant. In the coarse grading $H_{Y_r}$ saves the full $D$.

## How many derivatives survive division?

Let $\Delta$ denote either degree, with $\delta=D$ for $\Delta_0$
and $\delta=D-r$ for $\Delta_*$. Let $Q=PR$ be a nonzero polynomial
of $\Delta(Q)<L$ with forward order at least $m$ at every selected
hit. For any integer $h\ge0$ satisfying
$$
 \sigma_E(P)-\Delta(P)+h(A-\delta)\le mA-L,                \tag{2}
$$
every mixed jet derivative of $R$ through order $h$ vanishes on
$j_rf$. In characteristic zero or greater than $h$ this is
multiplicity at least $h+1$ over the rational function field.

To prove this, $g_a(R)\ge m-g_a(P)$ at each hit, allowing negative
right sides. For fixed derivative length $j\le h$, descend on the
sum of its slot indices as in
[mixed partial descent](frobenius-jet-lists.md#1-all-mixed-partials-vanish).
Differentiation in $U_i$ applies $T\partial_{Y_i}+\partial_{Y_{i+1}}$
to the original expression, with the last nonexistent slot zero.
After specialization every term except the desired partial times
$T^j$ is zero by descent. The resulting partial has order at least
$\max(0,m-g_a(P)-j)$ at $a$ if it is nonzero. Summing gives at least
$mA-\sigma_E(P)-jA$ roots with multiplicity. Its degree is strictly
below $L-\Delta(P)-j\delta$, contradicting (2).

Now let $P$ be the product of the distinct common exceptional factors
$H_i$ of a primary family to their actual minimum exponents $e_i$.
Use primitive representatives over the coefficient polynomial ring.
Gauss's lemma gives polynomial quotients for all family members.
Removing the same product preserves linear independence over the
rational function field. It removes every common last-slot factor
whose minimum exponent was at least $\ell$ if these are exactly the
factors selected.

For the coarse cutoff $L+(\ell-1)(A-D)\le mA$, (1) and additivity
give (2) with $h=\ell-1$ on every word for which each solved factor
is regular and has a nonzero variation. Thus **one** application of
the [proper-intersection count](graded-primary.md) to the reduced
family pays for all these words together with all words off the
exceptional product. Singular words, including intersections if
counted using the squarefree product, may be charged separately.
For a remaining regular word the zero kernel gives $r$ independent
Taylor rows under the characteristic hypotheses of
[saturated contact](saturated-contact.md#2-detecting-the-kernel-with-only-r-rows).

With the discounted degree, the same argument allows an excess
$r\sum e_i$ over the solved factors. In particular, on a single
regular factor with $\sigma_E(H)\le\Delta_*(H)+r$, removing $H^e$
leaves multiplicity at least $\ell-1$ whenever
$$
 mA-L\ge(\ell-2)(A-D+r)+er.                              \tag{3}
$$
For this last use it suffices to take one primary member attaining
the minimum exponent. Its cofactor is coprime to $H$.

## Verification boundary

[ContactDivision.lean](../../../ArkLib/Research/ProximityGap/Frontier/ContactDivision.lean)
proves the coarse zero allowance, specialization from the chart,
local order cancellation for products, and mixed derivative descent
for a supplied factored primary equation. The simultaneous theorem
takes exact forward orders, residual support and the variation
hypothesis for solved factors. [CoarseJetDegree.lean](../../../ArkLib/Research/ProximityGap/Frontier/CoarseJetDegree.lean)
derives both support hypotheses from the primary support.
[PrimaryDivision.lean](../../../ArkLib/Research/ProximityGap/Frontier/PrimaryDivision.lean)
derives exact orders and combines these results. Its theorem
`translated` takes a supplied factorization, original Taylor contact,
support, cutoff, characteristic and trajectory hypotheses and concludes
the multiplicity of the quotient. Constructing the kernel, factoring
it and deriving the variation from the Taylor rank remain external. The general signed inequality
(2), the discounted application (3) and the global incidence count
are written arguments.
