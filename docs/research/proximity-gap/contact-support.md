# Controlling the hits on each component of a split equation

At $n=2^{30}$ the following bounds hold on every injective
Reed–Solomon grid, for every received word and every positive
finite interleaving width, in characteristic zero or prime
characteristic above $2^{157}$. We use the list budgets of the two
named primes at tolerance $2^{-128}$.

| Rate | Input at $n$ | New safe count at $n$ | Gain | First failure at $n$ at least | Unchanged safe count at $2n$ |
|---|---:|---:|---:|---:|---:|
| $1/8$ | 714,302,884 | 714,302,915 | 31 | 714,302,916 | 714,302,915 |
| $1/16$ | 823,352,009 | 823,352,013 | 4 | 823,352,014 | 823,352,014 |

The input counts and the $2n$ column are from
[the residual discriminant calculation](contact-discriminant.md).
Here we strengthen the two $n$ comparisons that were limited by
the number of solutions available on a component. We also show why
the last error at sixteenth rate cannot be recovered using the
same uniform secant and ordinary degree test against one quadratic.
These are lower bounds on the first failure. The exact failures
and the MCA problem remain open.

The [verifier](../../../scripts/probes/probe_contact_support.py)
replays the finite arithmetic. The
[Lean file](../../../ArkLib/Research/ProximityGap/Frontier/ContactDiscriminant.lean)
proves the radial and square identities, cancellation, branch parity
and order summations of the input note, and the last two arithmetic
steps for the sixteenth-rate split below. It takes the geometric
and degree estimates as hypotheses. The list proof is written.

## Setup

Use all the primary, factor assignment, linear rank and quadratic
arguments of the input note. Put $e$ equal to the new safe count,
$t=n-e$, $d=nR-1$, $\sigma=t/n$ and $s_0=10^6$.
The only changes are at derivative degree two. The verifier
rechecks the other comparisons at these error counts.
If the large factors have total derivative degree two in a
proposed violation of the list bound $n$, either a single
quadratic has at least $U$ assigned solutions, or each of two
linear components has at least $G$.

| Rate | Primary surplus | $U$ | $G$ | Unchanged high intervals | Lower quadratic cases including the secant when present | Linear intervals |
|---|---:|---:|---:|---:|---:|---:|
| $1/8$ | 5,856,994,087 | 1,045,108,675 | 19,490,521 | 16 | 205 | 36 |
| $1/16$ | 1,019,549,679 | 1,030,792,115 | 174,932,544 | 10 | 468 | 33 |

Write $D$ for the weight of the quadratic $g$ with weights
$1,d,d-1$ on $X,Y,V$. At $(x,y)$ let $o$ be its order in $u$
after $X=x+u,\ Y=y+uz,\ V=z+uw$ with $z,w$ independent.
If $g=g_1g_2$ with $g_i=A_i+B_iV$, the weights $D_i$ and
orders $o_i$ of the two components add. Each component is
primitive and irreducible. On each assigned section $f$ it
vanishes under $(Y,V)=(f,f')$. For a comparison using the
other component we can discard the sections satisfying both.
The mixed resultant bound of the [component proof](contact-components.md)
allows a loss of at most $B=37\cdot38=1406$ per group, including
the possible leading coefficient exceptions. Choose exactly $t$
hits on each surviving section. On one section of $g_1$,
$$
                    \sum_{\rm hits} o_2\le D_2.             \tag{1}
$$
Indeed $g_2(X,f,f')$ is nonzero of degree at most $D_2$, and
at each hit the free Taylor substitution gives order at least
$o_2$. Interchange the components for the other direction.

## Eighth rate

Put $D_0=11d-2$, $D_*=D_0+\lfloor d/10000\rfloor$.
Only $D_0\le D\le12d-3$ needs a new comparison.
In a split with $D\le D_*$, we will bound the cost paid at the
chosen hits using both the orders on the other component and
the support of each group.

### Frequencies and intersection budgets

Select any $s_0$ surviving sections per component and write
$p,q$ for the fractions selecting a given site from components
one and two respectively. Expectations use uniform sites.
Set $i=o_1,\ j=o_2$. We have
$$
 \mathbb E p=\mathbb E q=\sigma,\qquad
 \max(\mathbb E p^2,\mathbb E q^2)\le
      R_2=d/n+(\sigma-d/n)/s_0,\qquad
 n\mathbb E(pj+qi)\le D .
$$
For the second moments, any two distinct polynomials have at
most $d$ common marked hits. The last bound follows from (1).

If $i=0$, then $p\le1/s_0$. In fact a hit forces $B_1(x,y)\ne0$
because $A_1(x,y),B_1(x,y)$ cannot both vanish. At most one
polynomial solution passes through such a point. If two differ
to order $m\ge1$, their derivative difference has order $m-1$,
since $m\le d$ and the characteristic is large. In the difference
of the two equations the derivative difference has a unit
coefficient and every other term has order at least $m$.
The same reasoning gives $q\le1/s_0$ if $j=0$.

For $I(i)=[i(i-1)-1]_+$, the
[local intersection reserve](symmetric-all.md#saving-the-contact-order)
gives $I(i)\le I_{(x,y)}(A_1,B_1)$, including when no section
marks the site. If a component has weight $w$ in
$bd-1\le w\le(b+1)d-2$, the weighted resultant therefore gives
$$
            n\mathbb E I(i)\le K_b(w)=(2b-1)w-b^2d+b .   \tag{2}
$$
Here the ordinate degree bounds for $A_1,B_1$ are $b,b-1$.
Both actual degrees can be increased to their bounds in the
resultant estimate since $w\ge bd-1$. In particular (2) applies
to each of the components in the ranges below.

### Excluding a component of weight at least $6d-1$

Suppose one such component has weight $w$ and mean order $\mu$.
Its band index $b$ lies between 6 and 10, since the other component
has weight at least $d-1$ and $D\le D_*$. Use the
[linear quotient bound](contact-components.md#four-active-comparisons)
at $r=160000,h=100000$ to lower bound $\mu$. Explicitly, with
$N,C$ the monomial and local ranks of the input proof, use
$$
 \frac{(N(rt,h)-N(rt-w,h-1))/n-C(r,h)+C(r,h-1)}
      {C(r,h-1)-C(r-1,h-1)} .
$$
Use the parabolic source lower bound and let $Z(w)$ be the chord
of that expression from $bd-1$ to $(b+1)d-1$. The verifier
checks concavity, the local increment inequality, the width and
mixed degree bounds, and $Z>1,\ \sigma Z>w/n$.

With $V=R_2-\sigma^2>0$, Cauchy applied to the opposite frequency
and this component's order gives variance at least
$(\sigma\mu-w/n)^2/V$ by (1). Thus (2) implies
$$
        Z^2-Z-1+(\sigma Z-w/n)^2/V-K_b(w)/n\le0 .
$$
The left side is a convex quadratic, positive and increasing at
the left endpoint of every such band. This is a contradiction.

### A bound for every sample of sections

We are left with $5d-1\le D_i<6d-1$ for both components.
Now $0\le i,j\le6$ and (2) gives
$n\mathbb E(I(i)+I(j))\le9D-50d+10$.
If $\mathbb E(i+j)>4.717$, then
$$
           n\mathbb E\big(p(i+j-1)_+\big)<L_*,
       \qquad L_*=\lfloor1.245n\rfloor=1336808570 .       \tag{3}
$$
Either component may be named first. Here is a rational certificate
for (3). Every coefficient in the following display is exact.
$$
\begin{aligned}
 p(i+j-1)_+\ \le\ &25.264000-35.783916p-43.831179q\\
                  &+29.630622p^2+35.979496q^2\\
                  &+8.358027(pj+qi)+0.493829(I(i)+I(j))\\
                  &-4.258523(i+j).
\end{aligned}
$$
For each of the 49 pairs $i,j$, maximize the left side minus
the right side separately in $p$ and $q$. Each maximum is at
the quadratic vertex clipped to $[0,1]$, with upper endpoint
$1/s_0$ for a zero order on that component. All 49 tests pass.
Take expectations and use the moment and intersection bounds,
$D\le D_*$ and $\mathbb E(i+j)>4.717$ to get (3).

The left side of (3) is the **sample mean** of the total charges
$\sum_{\rm hits}(o-1)_+$ of its sections. If $s_0$ or more sections
of one component had charge at least $L_*$, choose just those
as its sample. This contradicts (3), regardless of the sample
on the opposite component. Thus after discarding fewer than
$s_0$ additional sections per component we have an individual
charge bound of $L_*$ on every remaining section.

### The four high-weight comparisons

Use the [high-weight comparison](short-contact-profiles.md#tight-costs-at-high-weights)
with $m_o=[a-\beta(o-1)_+]_+$ and $W=at-\beta L'$.
In every row except the last use $L'=D-d+1$, from the
separant. In the last row use $L'=L_*$ by (3).

| Case | Weight range | $h$ | $a$ | $\beta$ |
|---|---|---:|---:|---:|
| One quadratic | Entire band | 45,000,000 | 111,951,620 | 9,491,841 |
| Split | $[D_*,12d-3]$ | 1,435,000 | 3,570,016 | 302,684 |
| Split with $\mathbb E o\le4.717$ | $[D_0,D_*]$ | 1,100,000 | 2,694,940 | 220,698 |
| Split with $\mathbb E o>4.717$ | $[D_0,D_*]$ | 1,000,000 | 2,487,814 | 210,930 |

Let $F_o=C(m_o,h)-C(m_o-o,h-2)$. For the third row the verifier
checks $\lambda=F_5-F_4>0$ and
$F_o\le F_4+(o-4)\lambda$ for $0\le o\le13$.
Thus the mean cost is at most $F_4+0.717\lambda$.
The other rows pay the maximum of $F_o$. Each comparison checks
the width and the parabolic source surplus over its full weight
interval. For the first row use
$2\lfloor(W-1)/d\rfloor+11h<U-B$.
For the split rows use $\lfloor(W-1+h)/d\rfloor+9h<G-B$,
subtracting a further $s_0$ from the available population for
the last row. Thus at least one component coprime to the new
equation would have more retained sections than its mixed
resultant permits.

## Sixteenth rate

Only band 12 with squarefree primitive leading piece of degree
ten remains. Against a single quadratic use the two
[secants of the input proof](contact-discriminant.md#two-comparisons-using-the-larger-component-populations)
with uniform order $r=66212149$, derivative cap $h=42000000$
and width $W=rt$. The verifier checks both interval inequalities
and $2\lfloor(W-1)/d\rfloor+12h<U-B$.

For a split use $r=630598$, $h=400000$ and $W=rt$.
We have $\lfloor(W-1+h)/d\rfloor+10h<G-B$.
Write $D_c=827675980$. Outside the interval
$[D_c-\lfloor d/400\rfloor,D_c+\lfloor d/400\rfloor]$
the original two secants suffice with these parameters.
Inside the interval the following improvement applies.

As in the input note, $c_x$ is the content order and $l,v$
the ordinary order and extra vertical order of the primitive
piece. Put $\delta_x=l(l-1)+v^2$ and
$E=90d+18(D-12d+2)-6n$. Adding the two local order inequalities
gives the nonnegative integer defect
$$
        H_x=2(\delta_x+18c_x)+16-7o_x,\qquad
        \sum_x H_x\le2E-7\sum_x(o_x-4).
$$
The local enumeration checks that $H_x=0$ forces
$(o_x,c_x,l,v)=(4,0,2,2)$. Since $B_1B_2$ is the leading
coefficient, its two ordinary orders $l_1,l_2$ sum to two at
such a site. The radial order $o_i$ of a linear component is
at most $l_i+1$, by the coefficient of $w$ in the Taylor
substitution. Moreover $l_i=0$ forces $o_i=0$, since then
the constant term in $u$ depends nontrivially on $z$.
Consequently $o_1+o_2=4$ requires $o_1=o_2=2$.

Take the component of smaller weight, say $D_2\le D/2$, and one
retained section of the other. Every marked hit satisfies
$2\le o_2+2H_x$. Summing over its $t$ hits and applying (1)
gives $2t\le D/2+2\sum_x H_x$. In particular
$$
               28\sum_x(o_x-4)\le8E-4t+D .
$$
This supplies the improved mean for the central interval.
Use the secant through orders three and four throughout that
interval. The cap, width and cost inequalities hold on all
three intervals, finishing the proof.

## Why the remaining one-error difference persists in this test

The eighth-rate successor is already excluded by the
[high-weight obstruction](contact-discriminant.md#eighth-rate).
At sixteenth rate, fix **823,352,014 errors** and the weight
$D=827675981$. A uniform comparison charging only the two
mean-order bounds of the input note and requiring
$$
              2\lfloor(rt-1)/d\rfloor+12h\le n
$$
cannot work, for any $r,h$ with $h\ge2$ and $rt-D\ge h(d-1)$.
This includes the ordinary mixed degree test here even if all
$n$ sections were available. The larger budget supports that
error count. These facts limit a particular degree and local
cost comparison.

As in the [secant obstruction](contact-discriminant.md#sixteenth-rate),
the mean constraints permit $n-3$ orders four and three orders
five. Use the exact same polynomial upper bound on the scaled
surplus, allowing the full rounding gain in the positive term.
Recover its quadratic coefficients by the same ten-point test.
The width forces $r\ge4$. When $h<\lfloor r/2\rfloor$, put
$r=2h+w$. All three quadratic coefficients in $h,w$ are negative,
and the linear part plus constant in $r,h$ is decreasing and
negative at $(4,2)$.

In the other two pieces put
$r=4+\epsilon+2x,\ h=2+x+y$ with $\epsilon=0,1$ and $x,y\ge0$.
The degree bound forces
$$
                      x\le\frac{(n+2)d}{4t+12d} .
$$
Write the upper polynomial as
$ax^2+bxy+cy^2+ux+vy+f$. Here $c<0$ and $4ac<b^2$.
Maximizing over real $y$ leaves the convex quadratic
$ax^2+ux+f-(bx+v)^2/(4c)$, negative at both endpoints of the
allowed $x$ range. This proves the claimed obstruction.

## Replay

Run the following commands from the repository root. The second
uses **z3-solver** for additional continuous interval checks.

~~~sh
python3 -B scripts/probes/probe_contact_support.py
python3 -B scripts/probes/probe_contact_support.py --smt
~~~
