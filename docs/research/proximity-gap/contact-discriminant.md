# The residual discriminant of a quadratic contact equation

For length $n=2^{30}$ the following **closed list bounds** hold on
every injective Reed–Solomon grid, for every received word and every
positive finite interleaving width. The characteristic can be zero
or a prime above $2^{157}$. At tolerance $2^{-128}$ the named primes
have list budgets $n$ and $2n$ respectively.

| Rate | Budget | Input safe count | New safe count | Gain | First failure at least |
|---|---:|---:|---:|---:|---:|
| $1/8$ | $n$ | 713,960,326 | 714,302,884 | 342,558 | 714,302,885 |
| $1/8$ | $2n$ | 713,960,360 | 714,302,915 | 342,555 | 714,302,916 |
| $1/16$ | $n$ | 822,441,853 | 823,352,009 | 910,156 | 823,352,010 |
| $1/16$ | $2n$ | 822,441,858 | 823,352,014 | 910,156 | 823,352,015 |

The [support refinement](contact-support.md) subsequently adds 31 and
4 safe errors at budget $n$. Lean also checks the
[discriminant sum inequalities](../../../ArkLib/Research/ProximityGap/Frontier/ContactDiscriminant.lean)
given their local inputs.

The input column comes from [the component comparison](contact-components.md).
We keep its allocation of sections to factors. The new ingredients are
intersection charges from the discriminant **in the derivative variable**,
a second division on each section, parity and tangent constraints, and
two secants for a squarefree piece of degree ten. We also give
all-parameter obstructions for the last tests used at the larger budget.
These obstructions concern the tests only. The exact list thresholds
and the MCA problem remain open.

This is a written proof with an [exact verifier](../../../scripts/probes/probe_contact_discriminant.py).
The [earlier Lean reduction](../../../ArkLib/Research/ProximityGap/Frontier/ContactBranches.lean)
covers the branch sums used as inputs. The new geometric steps and the
resulting list bounds are not formalized end to end.

## Inputs and notation

Write $e$ for the new safe count, $t=n-e$, and $d=nR-1$ at rate $R$.
Use [scalarization and the contact quotient](short-contact-profiles.md#what-carries-over-from-interpolation).
Give $X,Y,V$ weights $1,d,d-1$, with $V$ standing for the first
derivative. Each assigned section has the form $(Y,V)=(f,f')$.
Use $N(W,h)$ for the number of monomials of weight below $W$ and
derivative degree at most $h$, and $C(m,h)$ for the local contact
rank. Write $C(m,h)=0$ for $m\le0$. A squarefree product $g$ of the
large factors has weight $D$, derivative degree $v_g$, and no factor
independent of $V$. At $(x,y)$ put $u=X-x$, $S=Y-y$. Write $o$ for
the order of $g$ in $u$ after $S=uz,\ V=z+uw$ with independent $z,w$.

In derivative degree two write
$$
 g=A+B V+T V^2,\qquad bd-2\le D\le (b+1)d-3 .
$$
The total degree in $Y,V$ is at most $b$. The [radial calculation](contact-branches.md#where-the-extra-information-comes-from)
gives the ordinary order bounds
$$
 \operatorname{ord} T\ge o-2,\quad
 \operatorname{ord}(uB+2ST)\ge o,\quad
 \operatorname{ord}(u^2A+uSB+S^2T)\ge o+2 .
$$
Also $\operatorname{ord} A\ge o-1$ whenever
$\operatorname{ord} T\ge o-1$.
For a primitive squarefree piece $P$ of $T$ let $l$ be its ordinary
order and $l+v$ its order for weights $(2,1)$ on $(u,S)$. We use
the [existing discriminant charges in the ordinate](symmetric-all.md)
on such pieces. In particular the sum of $l(l-1)+v^2$ is at most
$(p-1)(pd+2w_P)$ for $p=\deg_Y P$ and weight $W_P=pd+w_P$.
For $P^2\mid T$ and $P\mid B$ the existing branch bound gives
$I(P,A)\ge lo-2v$ at the site, with $I$ denoting local intersection
multiplicity. Primitivity of $g$ in $V$ makes $P$ coprime to $A$.

## New charges

The three profiles below have
$T=C_0(X)Q(X,Y)P(X,Y)^2$ with primitive, squarefree, coprime pieces
$Q,P$. They are the cases in which **all** of $P$ divides $B$,
after the usual split by $\gcd(P,B)$. All factorizations may be
taken over the algebraic closure.

| Rate | Band $b$ | $\deg_Y Q$ | $p$ | Reducible splits of $p$ | Cases for $k$ below |
|---|---:|---:|---:|---|---|
| $1/8$ | 10 | 2 | 3 | $1+2$ | $0,1,\ge2$ |
| $1/16$ | 11 | 1 | 4 | $1+3,2+2$ | $0,1,2,3$ |
| $1/16$ | 12 | 2 | 4 | $1+3,2+2$ | $0,1,2,3$ |

If $P$ is reducible, separate it into two coprime pieces of the
indicated degrees. Use ordinary intersection and branch charges
for each. The reduced separant below can still use their product.
Suppose henceforth that $P$ is irreducible. Set
$$
 \Delta=B^2-4AT,\qquad B=P B_1,\qquad
 \Delta=P^{2+k}R_k,\qquad P\nmid R_k.
$$
Squarefreeness in $V$ and the characteristic imply $\Delta\ne0$,
so $k$ is finite. The bound $\deg_Y\Delta\le2(b-1)$ excludes
$k\ge4$ for both sixteenth-rate rows. For the grouped case at
eighth rate use divisibility by $P^4$ alone.

### A resultant with the remaining discriminant

The identity
$$
 u^2\Delta=(uB+2ST)^2-4T(u^2A+uSB+S^2T)
$$
gives $\operatorname{ord}\Delta\ge 2(o-1)$. In every **exact**
case of $k$ this yields the global charge
$$
 \sum_x l\,[2(o-1)-(2+k)l]_+
 \le p\big(2(D-d+1)-(2+k)W_P\big)
        +\big(2(b-1)-(2+k)p\big)w_P .                 \tag{1}
$$
Indeed the summand bounds $I(P,R_k)$ from below by the product
of ordinary orders. On the right are the weighted resultant
bounds from the weight and ordinate degree of $R_k$. Coprimality
is essential. In the grouped case the verifier omits (1).

### A second division on each retained section

On a retained solution $\Delta(X,f)=g_V(X,f,f')^2\ne0$.
In particular $P(X,f)\ne0$. For $j=1$, or for $j=2$ when
$k\ge2$, the polynomial $\Delta/P^{2j}$ has weight at most
$2(D-d+1-jW_P)$. On a hit its restriction has order at least
$2[o-1-jl]_+$, by the ordinary order before substitution.
Consequently every such section satisfies
$$
             \sum_{\rm hits}[o-1-jl]_+
                    \le D-d+1-jW_P .                 \tag{2}
$$
The case $j=1$ is the earlier reduced separant. The case $j=2$
uses higher divisibility of the discriminant, even if $P^2$
does not divide $B$. For a reducible $P$ take $j=1$ and use
the sum of the orders of its pieces. There is no extra exception
count here.

### Two local refinements

**Parity.** Suppose $k\ge1$, $C_0(x)\ne0$, the orders $(l,v)$
are $(1,0)$ for $P$ and $(1,1)$ for $Q$, and $o$ is even.
On the smooth branch of $P$ the parameter $u$ has order one.
The initial linear term of $Q$ is a nonzero multiple of $u$,
so $Q$ also has branch order one. The identity
$$
             B_1^2=4AC_0Q\pmod P
$$
implies that $A$ has odd branch order. All factors on the right
are nonzero there as functions on the branch. The lower bound
$I(P,A)\ge o$ therefore improves to $o+1$. This is used in the
eighth-rate comparison.

**Repeated tangent.** Suppose $k=1$, $o=4$ and $(l,v)=(2,0)$
for $P$. We have $\operatorname{ord}T\ge4$, hence
$\operatorname{ord}A\ge3$. In this case
$$
             B_1^2=4AC_0Q+P R_1.
$$
If $R_1$ vanishes at the site, charge at least two to $I(P,R_1)$
instead of zero in (1). Otherwise the nonzero quadratic initial
form of $P$ is a scalar times the square of a linear form.
Its $S^2$ coefficient is nonzero because $v=0$. Thus its tangent
line also occurs in the initial form of $P_Y$. The local
intersection of $P,P_Y$ is at least three by the product of
orders and the common direction on the blowup. In a projective
ordinate chart with unit leading coefficient this adds one
to the ordinary discriminant charge of two. As in the earlier
ordinate discriminant proof, such a chart exists by primitivity,
and preserves these orders and the tangent condition. The
verifier takes the worse of the two allowed possibilities.
This refinement removes the previous obstruction in band 11
at sixteenth rate.

## Completing the list comparison

With budget $sn$, assume more than $sn$ sections. Use primary
order $r_0$ and cap six. In all four rows $b_0=\lfloor(r_0t-1)/(d-1)\rfloor=37$.
Group the assigned sections as in the
[component argument](contact-components.md#population-and-degree-of-each-component),
using a group threshold $L$. The
[linear contact bounds](symmetric-all.md#two-ranks-of-the-same-data)
with excess $J$ rule out a single linear factor with
$M=\lfloor((1+J)n+b_0)/2\rfloor+10^6$ assigned sections.
The verifier repeats the normalized bound, all linear intervals
and the logarithmic-form checks at exactly $M$. In particular
$6dM^2<2^{157}$ and the nullity is at least $10^6$.

| Rate | $r_0$ | $L$ | $J$ | $M$ | Primary surplus at $n$ | At $2n$ |
|---|---:|---:|---:|---:|---:|---:|
| $1/8$ | 14 | 7,158,278 | .9085 | 1,025,618,154 | 5,857,100,417 | 5,856,994,087 |
| $1/16$ | 10 | 10,737,418 | .5923 | 855,859,571 | 1,019,559,479 | 1,019,547,229 |

Since $6L+b_0\le n$ and $M\le n-5L-b_0$, some large factor
exists and $v_g\ne1$. For $v_g=2$ one quadratic has at least
$U=sn-4L-b_0$ sections, or both linear components have at
least $G=U-M$ sections each. At $s=2$ the split is excluded
by $U\ge2M$. At $s=1$ the two values of $G$ are 19,490,521
and 174,932,544 respectively.

### Weighted rows

The verifier uses [the weighted quotient](symmetric-all.md#six-remaining-quadratic-cases)
with the existing costs and (1), (2) and the two refinements above.
For nonnegative prices $\beta,\gamma$, individual charges $u$
with budgets $T'$ and global charges $z$ with budgets $V'$, use
$$
 m=[a-\beta\cdot u]_+,\quad W=at-\beta\cdot T',\qquad
 \alpha=\max\big(C(m,h)-C(m-o,h-2)-\gamma\cdot z\big)
$$
over all allowed marks at a site. Cost (1) and all discriminants,
intersections and content charges are global. Cost (2) and
the usual root and separant charges are individual. The code
names (1) **delta**, and the cases of (2) **red** and **red2**.
Negative indices for $k$ select reducible splits, using $-k$
as the smaller degree.

The total cost is at most $n\alpha+\gamma\cdot V'$.
For the source use the parabolic lower bound for
$8d(N(W,h)-N(W-D,h-2))$ and subtract $8(W-W_0)^2$ as before.
All additional budgets are affine in the weights, including (1).
Thus checking every vertex of the weight simplex suffices.
At each vertex $W$ is affine nonincreasing in $D$, so the
adjusted surplus is concave on each interval. The verifier
generates the local maximum twice, compares the source at
both endpoints, and checks the full interval using the
independent affine parameterization of the resource vertices.
It also checks $W-D\ge h(d-1)$ and $L-4b_0^2>2W/d+hb$.
The $4b_0^2$ allowance for discarded sections still suffices.
Splitting a layer does not change the sum of the ordinate
degrees used in the root exceptions.

There are two more splits by $\gcd(P,B)$ in band 10. The
eighth-rate one has $\deg_Y Q=3,p=2$ and the sixteenth-rate one
has $Q=1,p=4$. These use the earlier branch bounds. All profiles
in the original bands $2\le b\le10$ at eighth rate and
$2\le b\le12$ at sixteenth rate are enumerated again, including
the unchanged cases. The higher comparisons cover every weight
from $v_g(d-1)$ through $r_0t-1$ for $v_g=3,4,5,6$.
For $v_g=2$ they start at $11d-2$ and $13d-2$ respectively.

### Two comparisons using the larger component populations

Only the next two tests need $U$ and $G$ in place of $L$.
They use derivative cap $h$ and width $W$. Against a single
quadratic check
$$
     U-b_0(b_0+1)>2\lfloor(W-1)/d\rfloor+hb.
$$
If there are two components each has total jet degree at most
$b-1$, so by the mixed degree calculation of the component proof
it suffices to check
$$
     G-b_0(b_0+1)>\lfloor(W-1+h)/d\rfloor+h(b-2).
$$
These tests include the possible common zeros. Neither comparison
uses ordinate derivative exceptions. Both check the width
condition $W-D\ge h(d-1)$.

**Eighth rate.** For $11d-2\le D\le12d-3$ use
$m_o=[a-\beta(o-1)_+]_+$ and $W=at-\beta(D-d+1)$. Bound the
cost by $n\max_{0\le o\le13}(C(m_o,h)-C(m_o-o,h-2))$.
The [high-weight proof](short-contact-profiles.md#tight-costs-at-high-weights)
applies with these rows. Concavity and both endpoint inequalities
are checked directly.

| Budget | $h$ | $a$ | $\beta$ |
|---|---:|---:|---:|
| $n$ | 1,435,000 | 3,570,016 | 302,684 |
| $2n$ | 90,000,000 | 223,903,279 | 18,983,685 |

**Sixteenth rate.** In band 12 let $T$ be content times one
squarefree primitive piece of degree ten. Write $c_x$ for the
content order, $l,v$ for the marks of the piece, and
$\delta_x=l(l-1)+v^2$. For $j=3,4$ the local enumeration gives
$$
               j(o-4)\le \delta_x+18c_x-6 .
$$
Indeed it suffices to check $0\le v\le l$, $l+v\le10$,
$0\le c_x,o\le14$ and
$o\le l+c_x+\min(2,v+c_x)$, truncating larger content at 14.
The discriminant and content budgets give
$$
          j\sum_x(o_x-4)\le E=90d+18(D-12d+2)-6n .
$$
Use $j=3$ through $D=827675980$ and $j=4$ from $827675981$
onward. These are the adjacent weights at which $E$ changes sign.
At uniform order $r$, take $W=rt$ and put
$$
 H_o=C(r,h)-C(r-o,h-2),\qquad s_j=H_{j+1}-H_j .
$$
At each allowed integer $o$ we have $H_o\le H_4+(o-4)s_j$.
The program checks these inequalities and $s_j>0$. The resulting
upper cost is $nH_4+Es_j/j$. The surplus is concave in $D$ on
each piece. Here are the parameters.

| Budget | $h$ | $r$ |
|---|---:|---:|
| $n$ | 10,950,000 | 17,262,457 |
| $2n$ | 85,000,000 | 134,000,769 |

All relevant comparison surpluses are strictly positive.
The quotient argument therefore excludes the assumed excess of
sections, proving the four bounds.

## Limits of these comparisons

The fixed parameters fail at the next error at $D=11d-2$ for
eighth rate and at both weights adjoining the change of secant
for sixteenth rate. The larger-budget successors allow stronger
conclusions. The upper bounds below even allow the exact
unrounded quotient source. Denote the scaled source parabola by
$$
 \mathcal P(W,h)=\sum_{i=0}^h4(W-i(d-1))(W-i(d-1)+d).
$$
For $h\ge2$ and $W-D\ge h(d-1)$ the quotient source multiplied
by $8d$ is at most
$$
       \mathcal U(W,h)=\mathcal P(W,h)-\mathcal P(W-D,h-2)+(h+1)d^2 .
$$
This is the [rounding allowance](contact-components.md#a-limit-of-the-quarter-rate-secant)
from completing the square.

### Eighth rate

At $D=11d-2$ permit both high-weight penalties with any
nonnegative integers $a,b',c'$ and $h\ge2$. Thus
$$
\begin{aligned}
 m_o&=[a-b'(o-1)_+-c'\max(\lceil o/2\rceil,o-2)]_+,\\
 W&=at-b'(D-d+1)-c'(D-2d+2).
\end{aligned}
$$
Charge the maximum over site orders as in the proof above.
At **714,302,916 errors** the comparison is impossible for
$2\le h\le\lfloor2n/11\rfloor$, which includes the mixed degree
test at both budgets against one quadratic. At **714,302,917
errors** it is impossible for every $h\ge2$.

To see this, write $u=m_4$, $v=m_5$,
$x=4t-(D-d+1)$ and $y=D-d+1-3t$. Both coefficients are positive.
Before clipping, $xu+yv=W+c'(t-d+1)$, so $W\le xu+yv$.
The function $\mathcal U$ increases in nonnegative width for
$h\ge2$. Put $\eta=355907089/10^9$. The following polynomials
bound twice the respective local costs from below.
$$
\begin{aligned}
 P_4(m,h)&=2m^2+4mh-4m-4h+6,\\
 P_5(m,h)&=2m^2+6mh-h^2-6m-9h+12\\
         &\qquad+(\eta h+1)(2h-m)/2-(\eta h)^2/4.
\end{aligned}
$$
Use the [formal diagonal sum and excess](contact-half-limit.md#lower-estimates-at-the-two-orders)
from the half-rate proof. For $m\ge o$ the two clipping corrections
cancel at order four. At order five put $z=2h-m$.
The correction to twice the formal difference is
$2(B((z+1)_+)-B(z_+))$. This is at least
$(z_+)^2/4+z_+/2$ by the two parity formulas for $B$.
Its quadratic lower bound on $z\ge0$ has tangent at
$z=\eta h$ equal to the last line of $P_5$, which is also
nonpositive for $z<0$. For $0\le m<o$ the actual cost is
$C(m,h)$, affine in $h\ge2$ for these small $m$. The verifier
checks the initial values and nonnegative increasing differences
of $2C(m,h)-P_o(m,h)$.

With $\alpha=282259853/10^9$, a necessary inequality is
$$
 \alpha P_4(u,h)+(1-\alpha)P_5(v,h)
                 -\mathcal U(xu+yv,h)/(4dn)<0 .
$$
The verifier checks positive definiteness of the quadratic part
in $u,v$ and minimizes over both real variables by the
[Schur complement](contact-half-limit.md#the-two-variable-quadratic).
For the first count the minimum is concave in $h$ and positive
at both indicated endpoints. For the second it is positive at
two, with positive first and second differences thereafter.

### Sixteenth rate

At **823,352,015 errors** and $D=827675981$ we have $E=12$.
The two mean constraints permit $n-3$ sites of order four and
three sites of order five. Thus the uniform secant comparison
using these constraints must pay at least
$(n-3)H_4+3H_5$. This is a relaxation, with no claim that these
marks come from an actual polynomial. We show that it precludes
a positive surplus for every $r,h$.

The width condition implies $r\ge4$. Consider
$$
      \mathcal U(rt,h)-8d\big((n-3)H_4+3H_5\big).
$$
Use the same [diagonal polynomial interpolation](contact-components.md#a-limit-of-the-quarter-rate-secant)
as for the quarter-rate limit. For $h<\lfloor r/2\rfloor$ the
three local ranks use the full derivative cap in their sums,
allowing a final zero term. On the complementary piece set
$r=4+\epsilon+2i,\ h=2+i+j$ with $\epsilon=0,1$ and $i,j\ge0$.
There each rank uses its clipped order limit, with empty sum for
nonpositive orders. Each formula is polynomial of degree at most
three on its piece. The verifier checks a quadratic interpolant
on the ten points of a translated triangle of side three, enough
by polynomial interpolation along its rows. In all three cases
the quadratic part is negative definite. On the first piece the
linear part plus constant is negative at $(4,2)$ and decreasing
in both coordinates. On the other two it has negative constant
and negative coefficients in $i,j$. Hence the displayed upper
surplus is negative.

## Replay

Run the verifier from the repository root. The second command
requires the Python package **z3-solver** and also checks the
interval inequalities over the reals.

~~~sh
python3 -B scripts/probes/probe_contact_discriminant.py
python3 -B scripts/probes/probe_contact_discriminant.py --smt
~~~

| Rate | Higher intervals | Lower quadratic cases | Of which weighted | Linear intervals |
|---|---:|---:|---:|---:|
| $1/8$ | 17 | 205 | 14 | 36 |
| $1/16$ | 10 | 468 | 40 | 33 |

The obstruction proofs allow different orders and caps within
the stated tests. A stronger bound on the site costs or a new
comparison could move these endpoints.
