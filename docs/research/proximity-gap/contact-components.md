# Separating the populations on a split differential equation

Let $n=2^{30}$ and $d=nR-1$. For every injective length-$n$
Reed–Solomon grid, every received word and every positive finite
interleaving width, the following **closed list bounds** hold in
characteristic zero or prime characteristic greater than $2^{157}$.
The columns give the safe error counts at the list budgets of the
two named primes for tolerance $2^{-128}$. Gains compare with
[the branch calculation](contact-branches.md).

| Rate | At most $n$ words | Gain | At most $2n$ words | Gain |
|---|---:|---:|---:|---:|
| $1/2$ | 324,048,110 | 186 | 324,048,141 | 0 |
| $1/4$ | 555,064,642 | 163 | 555,064,643 | 0 |
| $1/8$ | 713,960,326 | 1,352 | 713,960,360 | 562 |
| $1/16$ | 822,441,853 | 1,077 | 822,441,858 | 706 |

Add one for each lower bound on the first failing count.
The exact first failures and the MCA problem remain open.
This is a written proof with an [integer verifier](../../../scripts/probes/probe_contact_components.py).
The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/ContactBranches.lean)
proves the two branch sums and the vertical monomial estimate of the
preceding calculation from the geometric inputs.

## Population and degree of each component

Use the scalarization, primary polynomial and assignment in
[the branch proof](contact-branches.md#using-the-second-budget-separately).
Keep its parameters $r_0,h_0,L,b_0$. Put $t=n-e$ and let $s$ be 1
or 2 according to the budget. Assume there are more than $sn$ words.
For the squarefree product $g$ of the large factors, let $v$ be its
degree in $V$, the derivative variable. Some large factor exists.
Write $D$ for the weight of $g$, with weights $1,d,d-1$ on $X,Y,V$.

For a single derivative-linear factor we use the
[symmetric contact argument](symmetric-all.md#two-ranks-of-the-same-data)
with the tighter rank limits below. Take
$$
 M=\left\lfloor\frac{(1+J)n+b_0}{2}\right\rfloor+10^6,\qquad
 U=sn-(h_0-2)L-b_0,\qquad G=U-M .
$$

| Rate | $J$ | $M$ | $U$ at $s=1$ | $G$ at $s=1$ | Linear intervals |
|---|---:|---:|---:|---:|---:|
| $1/2$ | .9587 | 1,052,569,073 | 1,063,004,371 | 10,435,298 | 43 |
| $1/4$ | .9250 | 1,034,476,519 | 1,045,108,684 | 10,632,165 | 38 |
| $1/8$ | .8927 | 1,017,135,593 | 1,045,108,675 | 27,973,082 | 38 |
| $1/16$ | .5359 | 825,580,052 | 1,041,529,533 | 215,949,481 | 35 |

The verifier checks the low-degree normalized bound, the linear
inequalities and the logarithmic-form argument with nullity at
least $10^6$ for exactly $M$ selected sections of any such factor.
Thus each linear factor carries fewer than $M$ sections.
Since $M\le n-(h_0-1)L-b_0$, this excludes $v=1$.
For $v=2$, one quadratic has at least $U$ sections, or there are
two linear factors, **each with at least $G$ sections**.
The second possibility requires $s=1$ since $U\ge2M$ for $s=2$.

Consider a quotient comparison with auxiliary polynomial $Q$ of
weight below $W$ and derivative degree at most $h$. In a split case
it suffices to cover the resultant against either linear component,
since at least one component is coprime to $Q$. Suppose its total
degree in $Y,V$ is at most $a$. Put $j=\lfloor(W-1+h)/d\rfloor$.
The coefficient of $V^{i'}$ in $Q$ has $Y$-degree at most $j-i'$.
Writing the component as $A_i+B_iV$ with ordinate degrees at most
$a,a-1$, each term of $B_i^h Q(X,Y,-A_i/B_i)$ therefore has degree
at most
$$
                j-i'+a i'+(a-1)(h-i')=j+h(a-1),
$$
where $i'$ is the exponent in $Q$. This nonzero polynomial vanishes
on the retained solutions of the component. This bound also allows
a drop of the actual derivative degree of $Q$.

## Four active comparisons

All comparisons other than the four indicated ones still use $L$
on each large factor. The active comparisons use $U$ for a single
quadratic. It remains to justify them when the quadratic splits.

**Half rate.** In $11d-2\le D\le12d-3$ the total jet degree is at
most 11. Either linear component thus has degree at most 10.
For $s=1$ the high-weight parameters $(h,a',b',c')$ are
$(810000,3140573,143204,0)$ in the
[high-weight formula](short-contact-profiles.md#tight-costs-at-high-weights).
The largest width occurs at the left endpoint.
There $j+9h=10,243,498$, below $G-b_0(b_0+1)$.

**Quarter rate.** The active case has $9d-2\le D\le10d-3$ and
$T$, the coefficient of $V^2$, has a single squarefree primitive
piece of ordinate degree seven. For $s=1$ and one component the
[order-five secant](short-contact-profiles.md#three-changes-to-the-quadratic-comparisons)
uses $(r,h)=(115977005,51849840)$.
In a split case write $\delta=\lfloor d/200\rfloor$.
On $D\ge9d-2+\delta$ the old comparison $(850000,380009)$ still
works with population $L$. The upper cost uses
$$
       6\sum_x o_x\le20n+42d+12(D-9d+2),
$$
since a unit of slack allocated to content costs nine and one
allocated to the primitive piece costs twelve.

At $D\le9d-2+\delta$ write $g_i=A_i+B_iV$ for the two components.
As $B_1 B_2=T$, the numbers $a_i=1+\deg_Y B_i$ sum to nine.
Their weights $D_i$ satisfy
$$
          a_i d-1\le D_i\le a_i d-1+\delta .
$$
The component orders add under multiplication. On each component
separately use order $r=150000$ and the linear quotient lower bound
$$
 \mathbb E o_i \ge
 \frac{[N(rt,h)-N(rt-D_i,h-1)]/n-C(r,h)+C(r,h-1)}
      {C(r,h-1)-C(r-1,h-1)} .
$$
Here $N,C$ are the source and local dimensions of the
[interpolation test](short-contact-profiles.md#what-carries-over-from-interpolation).
For $a_i$ from one through eight take respectively
$h=34000,38000,44000,56000,78000,86000,92000,95000$.
Each ordinary mixed degree is below $L$ and the source lower
parabola is concave on each interval. For every split the two
lower bounds sum to more than 5.091, whereas the upper bound
above gives less than 5.086. This excludes the split at low weight.

**Eighth and sixteenth rates.** The active cases have total jet
degree at most $b=10,11$, respectively. In each, the double
piece $P$ of $T$ divides the coefficient $B$ of $V$ and has
ordinate degree $3,4$, respectively. In a split
$T=B_1 B_2,\ B=A_1B_2+A_2B_1$, every irreducible factor of $P$
divides **both** $B_i$. Indeed it divides at least one, and
$\gcd(A_i,B_i)=1$ then forces divisibility of the other. Since
$P$ is squarefree, the two component degrees are each at least
$1+\deg_Y P$. They sum to at most $b$, so each is at most six.

Use the [branch prices](contact-branches.md#global-costs) and the
weighted quotient on three subintervals in each case. The table
gives the two internal cuts in thousandths of a band, with a cut
$c$ ending at $bd-3+\lfloor cd/1000\rfloor$.

| Rate | Budget | Cuts | Derivative cap $h$ |
|---|---:|---|---:|
| $1/8$ | $n$ | 457, 458 | 2,500,000 |
| $1/8$ | $2n$ | 457, 458 | 95,000,000 |
| $1/16$ | $n$ | 218, 220 | 15,200,000 |
| $1/16$ | $2n$ | 219, 220 | 80,000,000 |

The split test checks $W-1+h<d(G-4b_0^2-5h)$ before rounding at
each vertex of the weight simplex and both ends of each interval.
By affinity this holds throughout, so $j+5h$ is small enough
even after discarding the $4b_0^2$ exceptional sections. The
higher intervals at these two rates retain the previous parameters
and choose new joins by bisection, verifying both endpoints and
concavity again. This finishes the four cases.

## A limit of the quarter-rate secant

Even with unlimited resultant degree, the uniform order-five
secant in the preceding range cannot certify 555,064,644 errors.
This statement concerns that test alone. Set $D=9d-2$ and
$x=\lfloor(42d-10n)/6\rfloor=89,478,478$.
An upper bound using only the secant and its mean-order inequality
must pay at least for $n-x$ sites of order five and $x$ of order
six. This is a numerical relaxation. No polynomial realizing those
orders is assumed.

Take $h\ge2$ and $rt-D\ge h(d-1)$, as required by the test.
Then $r\ge6$. Let $P(W,h)$ be the parabolic source multiplied by
$8d$, obtained by summing $4z(z+d)$ for $z=W-i(d-1)$,
$0\le i\le h$. For $z\ge0$ each scaled exact count differs from
this by a number in $[0,d^2]$ by completing the square.
An upper bound on the scaled surplus is therefore
$$
\begin{aligned}
  &P(rt,h)-P(rt-D,h-2)+(h+1)d^2\\
  &\quad-8d\big(nC(r,h)-(n-x)C(r-5,h-2)-xC(r-6,h-2)\big).
\end{aligned}
$$

The [diagonal formula](symmetric-all.md#independent-checks) sums
$(m-2i)(m+2h+1-4i)/2$ through
$i=\min(h,\lfloor(m-1)/2\rfloor)$ for $C(m,h)$, with zero
at $m=0$. Each piece is a polynomial of degree at most three.
For $h<\lfloor r/2\rfloor$ all three sums can use the derivative
cap as upper limit, allowing a final zero term. In the complementary
range they can all use the clipped order limit after fixing the
parity of $r$.

The verifier recovers the quadratic coefficients on each piece
and checks the ten points of a translated integer triangle of side
three. This suffices by successive univariate interpolation along
the four parallel rows. On the first piece the quadratic part is
negative definite and the linear part plus the constant is negative
at $r=6,h=2$ and decreasing in both variables. On the other two
pieces put $r=6+2i+\epsilon,\ h=3+i+j$ with $i,j\ge0$ and parity
$\epsilon$. All six coefficients in $i,j$ are negative. These
checks bound even the exact source. Smaller $t$ can only decrease
the number of available monomials modulo multiples of $g$, by
inclusion of the filtered spaces.

## Reproduction

Run the [verifier](../../../scripts/probes/probe_contact_components.py)
from the root. The second mode requires the Python package
`z3-solver` and additionally checks the interval comparisons over
the reals.

~~~sh
python3 -B scripts/probes/probe_contact_components.py
python3 -B scripts/probes/probe_contact_components.py --smt
~~~

It also verifies sign changes at the next error for the fixed
comparisons. They occur at $D=5,905,580,019$ and $2,415,919,093$
for the two higher rates. For eighth rate they occur at
$1,403,514,769$ and $1,403,648,985$. For sixteenth rate they
occur at $752,827,223$ for the smaller budget or $752,894,331$
for the larger, and at $752,961,439$ for both. These are limits
of the displayed parameters. Only the quarter-rate secant limit
above ranges over all orders and caps of its test.
