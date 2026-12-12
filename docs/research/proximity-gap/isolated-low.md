# Counting isolated solutions on the factors of a product

At length $n=2^{30}$ take any injective evaluation grid in a prime
field with $p\ge P_{\rm BLS}$ and any positive interleaving width.
In the table, every centre has at most $\lfloor p/2^{128}\rfloor$
codewords agreeing in at least $A$ positions.

| Rate | $A$ | Safe errors | First failure at least | Improvement |
|---|---:|---:|---:|---:|
| $1/8$ | 311,056,383 | 762,685,441 | **762,685,442** | 1,303,667 |
| $1/16$ | 204,768,720 | 868,973,104 | **868,973,105** | 1,226,250 |

These are computer-assisted written bounds. The improvements are over
[the separant graph bounds](separant-caps.md). We keep their small
auxiliary supports. The main change is to allow a much larger product
at the end of the deletion argument. We count polynomial solutions on
each individual factor using the [contact and rank theorem](saturated-contact.md).
We can afford this step because four independent Taylor equations have
cost of order $k^4$, as compared with the factor $(kn/A)^4$ in a
four-dimensional agreement count.

## Primary equations and cost off the regular charts

Use [scalar packing and the primary theorem](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
over $F=\mathbb F_p(Z)$, with one indeterminate for the interleaving.
Write $k=n/r$ at rate $1/r$, $D=k-1$, $B=kn/A$, $\gamma=A-D+4$ and
$\theta=2\gamma-1$. The degree triple $(d,w,q)$ denotes total jet
degree, weight for weights $0,1,2,3,4$, and last degree. Use the
following exact inputs. Primary supports give $(m_4,W_4,v_4,c_4,\ell,b)$
with power parameter $b$. Auxiliary supports give $(m,W,v,c)$.

| Input | $1/8$ | $1/16$ |
|---|---|---|
| Primary | $(2352,2799,5399,442,30,51)$ | $(1962,2813,5921,414,22,58)$ |
| Strict cutoff $L_4$ | 726476290689 | 398865369798 |
| Contact margin | 1103 | 1845 |
| Same margin at $A-1$ | −1220 | −96 |
| $(d_0,w_0,q_0)$ | $(179,93,14)$ | $(269,127,18)$ |
| $M=\lfloor(L_4-1)/\ell\rfloor$ | 24215876356 | 18130244081 |
| Small auxiliary | $(11035,13030,25681,1827)$ | $(10805,15441,33166,2135)$ |
| Transition weight $t$ | 38 | 41 |

As in [tangent interpolation](tangent-caps.md), use
$L_4=\lfloor(DP_4+nR_4)/(Z_4-1)\rfloor+1>Dv_4$ from the rank and
monomial sums. The contact margin is $m_4 A-L_4-(\ell-1)(A-D)$.
The adjacent check is a failure of this fixed interpolation test.

Let $G$ be the initial squarefree product of all common irreducible
factors involving the last slot to multiplicity at least $\ell$.
The product is over $K=F(X)$ with primitive representatives over
$F[X]$. Its $\ell$th power divides each primary polynomial. Hence its
three degrees are bounded by the integer quotients of $v_4,W_4,c_4$
by $\ell$, and its specialization degree is at most $M$. In particular
$\max(k+3,M+4)<p$.

For a lower bound $(a,b')$ on the first two degrees of $G$, let
$O(a,b')$ be the [pinned](pinned-incidence.md)
[codimension-two bound](codimension-two-jets.md) with caps
$$
                   v_4-\ell a,\qquad W_4-\ell b'.
$$
The calculation uses `codimension_two.cost` with `pinned=True`.
The [division argument](conditional-eighth.md#weight-left-for-words-outside-the-exceptional-product)
works in both degrees. Divide the primary equations by all factors in
$G$ to their actual minimum multiplicities. At a listed jet outside
$G=0$ the divisor is a unit. The quotient equations retain multiplicity
$\ell$ there, their independence over $K$ is preserved, and they have
no remaining common factor involving the last slot to multiplicity
$\ell$. Both degrees are additive. The reduced caps used in the
verifier always exceed or equal $\ell$ and $4\ell$ respectively.
There is no second interpolation step at these smaller caps.

When $G\ne1$, pay a separate cost for $G=G_{Y_4}=0$, including
intersections of different factors. Since $G$ is squarefree, all
factors involve $Y_4$ and $q_0<p$, these two equations are coprime.
Use the [singular charge](conditional-eighth.md#weight-left-for-words-outside-the-exceptional-product)
with the original caps throughout. With $E=d_0-1$, $F_0=w_0-4$ it is
$$
 S=\Phi_4(E,F_0;(d_0,w_0),(E,F_0))\sum_{i=0}^3(2B)^i .
$$
The nonnegative chamber conditions $1\le F_0\le E$ and
$36E\ge25F_0$ hold. All remaining trajectories on $G$ solve exactly
one factor and are regular on it.

## Deletion

Use the [cylinder estimate](separant-caps.md#4-charging-deletions-on-a-cylinder)
$J(a,b')=J_*(a,b';v,W)$ for the small auxiliary. It accounts for
all factors deleted in a phase with aggregate degree bounds $(a,b')$,
and includes the prescribed enlargement of the total degree.
The ordinary cost in words is $B^3J(a,b')$.

The initial signed source surplus is $\Sigma=mAZ-DP+U-nR$ with
the jet count, total and weight moments, and rank on the indicated
support. At the new $A$ some coefficient widths have negative signed
values. The true widths are positive parts, so $\Sigma$ is still a
lower bound. The telescoping loss always uses the positive parts of
both widths separately, as in [the quotient comparison](coupled-incidence.md#3-quotient-cancellation-with-the-improved-rank).
No estimate on an intermediate rank is subtracted.

While the remaining weight exceeds $t$, use
[tangent deletion](tangent-caps.md) with $h=3$ and allowance $\gamma$.
There is no additional total-degree transition. At each of the first
three steps the number of monomials with a full refund is at least
$$
 Z_j=Z\left(\min\left(v-jd_0,
 \left\lfloor\frac{mA-3(M+\theta)-M}{D}\right\rfloor\right),
 W-jw_0,c-jq_0\right).
$$
The penalty is $3\theta Z+M\sum_{j=1}^3(Z-Z_j)$.
Total degree is at least $\lceil w/4\rceil$. Thus a single boundary
test $(\lceil(t+1)/4\rceil,t+1,1)$ covers this phase. After subtracting
the penalty and the quotient loss the respective margins are
4645161469555629951451673652 and 176155022810163377053683927.
Each deletion costs a quarter of the ordinary estimate by the
multiplicity-four count.

Once the weight is at most $t$, use ordinary deletion with the same
small support. Here are the maximum surviving total degrees, with
each row indexed by consecutive weights starting at $4q$.

| Rate | $q$ | Surviving caps |
|---|---:|---|
| $1/8$ | 1 | 63, 61, 59, 57, 55, 53, 50, 47, 45, 41, 37, 33, 28, 21, 14, 6 |
| $1/8$ | 2 | 54, 51, 49, 46, 43, 40, 36, 32, 26, 20, 13 |
| $1/8$ | 3 | 41, 37, 33, 28, 22, 17, 9 |
| $1/8$ | 4 | 15, 8 |
| $1/16$ | 1 | 96, 94, 92, 90, 88, 85, 83, 80, 78, 75, 72, 69, 66, 62, 58, 54, 48, 43, 36, 28, 20, 11 |
| $1/16$ | 2 | 86, 84, 82, 79, 77, 74, 71, 68, 64, 61, 57, 52, 47, 41, 35, 27, 19, 10 |
| $1/16$ | 3 | 75, 72, 69, 66, 63, 59, 55, 50, 45, 39, 32, 25, 17, 8 |
| $1/16$ | 4 | 59, 55, 51, 46, 41, 35, 28, 20, 12 |
| $1/16$ | 5 | 32, 26, 19, 11 |

Test one degree above each cap, the first omitted weight in each
row, and the first omitted last degree at its minimum weight. At
fixed allowance the upper loss is nonincreasing in $d,w,q$, so these
boundary tests cover every larger triple. The small support makes
41 and 73 positive tests respectively, counting the following exception
with cap 23 before its correction.

At eighth rate the small support fails at $(23,16,3)$ with margin
$-68833241848445894828457216$. Use it for degree 24 and above.
At degree 23 use $(66000,78200,153599,10700)$, giving margin
5530387161064942338872151367392. Since weight strictly falls with
every deletion this support is used at most once. Reserve
$X_0=B^3J_*(23,16;153599,78200)$ in both nonempty initial branches.
At sixteenth rate put $X_0=0$.

## Surviving factors

Suppose the remaining product has degrees $(d,w,q)$. For each
irreducible constituent $H$ independently, partition its regular
trajectories by their contact on $A$ selected hits. At contact at most
$\Delta_*(H)+4$ apply the small auxiliary with allowance four.
The test at $(1,4,1)$ suffices by monotonicity and gives margins
23937251273491686145622468652 and 42901092471741841638027981278.
Charge these deletions together using $B^3J(d,w)$.

Above this contact the [four Taylor gradients](saturated-contact.md)
are independent, regardless of last degree. For one factor with
actual triple $(i,u,j)$ use the following multiplier.

* For $j=1$ use the hypersurface term of [the four-cut bound](saturated-contact.md#4-the-cost-of-isolated-solutions-at-order-four).
* For $j=2$ take the smaller of the [separant graph](separant-caps.md#1-the-regular-graph)
  and the six-coordinate graph below.
* For $j\ge3$ use the latter graph alone.

The six-coordinate graph is defined by $H=0$ and
$H_X+\sum_{i=0}^4(i+1)c_{i+1}H_{Y_i}=0$.
Its second equation has coefficient $5H_{Y_4}$ on $c_5$, so the
graph is isomorphic to the original chart where $H_{Y_4}\ne0$.
The actual grading triples for total degree, weight and $c_5$ degree
are $(i,u,0)$ and $(i,u+1,1)$. The highest occupied slot in a top
homogeneous part gives a noncancelling next-slot term under the
raising derivation, as in [equations (24) and (25)](coupled-incidence.md#5-the-charts-used-for-final-factors).

For clarity, their recurrence works also for last degree greater
than two. At offset $l\ge2$ isolate the term in $c_{4+l}$.
Each remaining positive excess $i'+a-4$ for slot $i'$ shifted by $a$
is less than $l$, and their sum is at most $l$. The denominator
exponent before dividing by $H_{Y_4}$ is the sum of positive excesses
minus their number, at most $l-2$. Clearing those factors costs at
most $l-2$ times the separant degree pair. The shifted terms before
clearing have weight at most $u+l$ and total degree at most $i$.
This proves the same bounds (24), including $c_5$ degree at most $l$
by the excess sum. Consequently the four tail numerators fit levels
at most $k+4$. The separant graph has the corresponding bound by its
own recurrence. Clearing denominators preserves gradient independence
at the zeros. These are proper local sections at each target, exactly
as for a linear factor.

Let $T(d,w,q)$ be the maximum sum of the prescribed multipliers over
factorizations, with $T(0,0,0)=0$. Compare the single factor with
every split into one constituent $(i,u,j)$ with $1\le j\le q/2$
and a recursively partitioned complement. Retain triples satisfying
$4j\le u\le4i$ in both parts. Some constituent of every nontrivial
product has last degree at most half its total. This proves coverage
without a superadditivity assumption. The high-contact cost is at most
$(k+4)^4 T(d,w,q)$.

## Three branches

For empty initial product use $O(0,0)$ alone. Otherwise put
$$
 C=S+X_0+B^3[J(d_0-d,t-w)+J(d,w)]+(k+4)^4T(d,w,q).
$$
The first deletion term overcounts any degree used in earlier phases.

* For nonempty initial product of weight at most $t$, add $O(d,w)$
  if the terminal product is nonempty and $O(1,4)$ otherwise.
* For initial weight greater than $t$, add
  $O(\lceil(t+1)/4\rceil,t+1)+B^3 J(d_0-d,w_0-w)/4$.
  The latter budget covers all early deletions even when also
  counting their degrees in the ordinary phase.

The [verifier](../../../scripts/probes/fourth_order_lists/isolated_low.py)
enumerates 1,197 and 3,330 terminal triples including the empty triple.
Every displayed ceiling is rounded up after summing the rational costs.

| Initial product | Maximizer at $1/8$ | Ceiling at $1/8$ | Maximizer at $1/16$ | Ceiling at $1/16$ |
|---|---|---:|---|---:|
| Empty | — | 64325345928814674300309920876958975871 | — | 153306500809233862473140830275643428870 |
| Weight at most $t$ | $(28,15,3)$ | 151271862534068168117294509516039489783 | $(0,0,0)$ | 147232065939451863022978603351708818937 |
| Weight greater than $t$ | $(28,15,3)$ | 148366552781206938294975841027355203707 | $(39,21,3)$ | 127945388591198031133677826869413813159 |

Every branch fits the minimum budget
$154095187621958656428822154526901524485$.
Run the following command with assertions enabled to recompute the ranks,
losses and all costs from the supports.

    python3 -B scripts/probes/fourth_order_lists/isolated_low.py

These calculations give one-sided bounds. An exact prize determination
also needs the neighboring failure with the same parameters.
