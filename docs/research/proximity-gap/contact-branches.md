# Counting horizontal and vertical branches at a received symbol

At length $n=2^{30}$ the following closed list bounds hold on **every
injective Reed–Solomon grid**, at every positive finite interleaving
width. The characteristic may be zero or prime $p>2^{157}$. The first
and second designated primes have respective list budgets $n$ and $2n$
at tolerance $2^{-128}$. The two bounds therefore improve all eight
named list floors in the [preceding comparison](short-contact-profiles.md).

| Rate | Safe through at $n$ | Gain | Safe through at $2n$ | Gain | Extra from larger budget |
|---|---:|---:|---:|---:|---:|
| $1/2$ | 324,047,924 | 533,981 | 324,048,141 | 534,198 | 217 |
| $1/4$ | 555,064,479 | 245 | 555,064,643 | 409 | 164 |
| $1/8$ | 713,958,974 | 159,263 | 713,959,798 | 160,087 | 824 |
| $1/16$ | 822,440,776 | 86,059 | 822,441,152 | 86,435 | 376 |

Add one to each safe count for the corresponding lower bound on
the first failure. The exact failures remain open. This is a written
proof with an [exact arithmetic verifier](../../../scripts/probes/probe_contact_branches.py).
It uses the geometric arguments of the preceding papers and notes.
There is no end-to-end Lean proof of these bounds.

## Where the extra information comes from

In first-order interpolation we impose local conditions with an unknown
derivative. A polynomial section hitting the received value must satisfy
a differential equation. When its degree in the derivative is two,
write the equation as
$$
                 g=A(X,Y)+B(X,Y)V+T(X,Y)V^2=0.
$$
At a site $(x,y)$ put $u=X-x$, $S=Y-y$. Let $o$ be the order in $u$
under $S=uz,\ V=z+uw$, with $z,w$ independent. Ordinary order gives
$u,S$ weight one, and vertical order gives them weights two and one.
The [radial calculation](split-contact-weights.md#a-cancellation-at-the-received-ordinate)
gives
$$
 \operatorname{ord}T\ge o-2,\qquad
 \operatorname{ord}A,\operatorname{ord}B\ge
 p_x=\max(0,o-2+\mathbf1_{\operatorname{ord}T\ge o-1}).
$$
Furthermore $uB+2ST$ and $u^2A+uSB+S^2T$ have ordinary orders at least
$o$ and $o+2$. The polynomial $H=B+S T_X$ has ordinary order at least
$p_x$ and vertical order at least $o$. The derivative $T_X$ keeps $Y$
fixed. These facts follow by expanding $g$ in powers of $w$ and
comparing the two lowest ordinary degrees. The verifier also checks
the coefficient relations through $o=14$, the largest order needed
in the quadratic bands below.

Let $P$ be a primitive squarefree piece of the leading coefficient
with $P^2\mid T$. Split it by $\gcd(P,B)$ so the new piece either
divides $B$ or is coprime to $B$. Write $l,l+v$ for its ordinary
and vertical orders at the site. The following stronger **local
intersection charges** hold.

| Piece | Intersection | Lower bound |
|---|---|---:|
| $P\mid B$ | $I(P,A)$ | $\max(l p_x,\,lo-2v)$ |
| $\gcd(P,B)=1$ | $I(P,B)$ | $l(o-1)_++v\mathbf1_{o>0}$ |

Here $g$ has no factor independent of $V$. Thus in the first row
$P$ is coprime to $A$. The second row improves the old
$l p_x+v(o-p_x)$ by $l-v$ when $p_x=o-2$ and $o\ge2$.

### Proof on the individual branches

On each branch of $P$ through the site let $\nu$ denote the order
on its normalization. Put
$$
        m=\min(\nu u,\nu S),\qquad z_*=\min(m,\nu u-m).
$$
These numbers contribute $m$ to $l$ and $z_*$ to $v$. Indeed,
intersect with a general line through the site, then with
$u=\gamma S^2$ for general $\gamma$. The respective branch orders
are $m$ and $\min(\nu u,2\nu S)=m+z_*$. The orders on substitution
in $P$ give the two local multiplicities. Intersection with any
coprime polynomial is likewise the sum of its branch orders. All
these assertions may be taken over the algebraic closure.

If $P\mid B$, both $B$ and $T$ vanish on the branch. Therefore
$2\nu u+\nu A\ge(o+2)m$. When $\nu u\le2m$ this gives
$\nu A\ge om-2z_*$. When $\nu u>2m$ the same bound follows from
$\nu A\ge p_xm\ge(o-2)m$. Summing proves the first row.

Now let $P$ be coprime to $B$ and assume $o\ge1$. For a branch
with $\nu u=m$, the order of $uB+2ST$ gives
$\nu B\ge(o-1)m$. For a branch with $\nu u>m$, we have $\nu S=m$,
$1\le z_*\le m$ and $H=B$ on the branch because $P^2\mid T$.
Every monomial of $H$ of ordinary degree at least $o-1$ has
branch order at least $(o-1)m+z_*$. In degree $o-1$ it contains
at least one $u$ by the vertical order bound. In higher degree
the ordinary order by itself suffices.

The only potentially lower degree is $o-2$ when $o\ge2$. If the
degree-$(o-2)$ part of $T$ is zero there is no such part of $H$.
Otherwise it is the initial form $T_{o-2}$. By the multiplicity
and tangent-cone formula the initial form of $P$ contains a factor
$u^m$ from this branch, since its tangent is $u=0$. In particular
$u^{2m}\mid T_{o-2}$. The degree-$(o-1)$ relation for $uB+2ST$
then identifies the degree-$(o-2)$ part of $H$ as
$$
             S\,\partial_u T_{o-2} - 2S T_{o-2}/u .
$$
This contains $u^{2m-1}$. The vertical order also forces $u^2$.
Consequently its order on the branch is at least
$$
 (o-2)m+\max(2,2m-1)z_* \ \ge\ (o-1)m+z_* .
$$
For $m=1$ we have $z_*=1$. For $m\ge2$ use
$(2m-2)z_*\ge m$. Summation proves the second row. The proof
includes singular branches with $m<\nu u<2m$.

### Global costs

Let $d=nR-1$ bound the degree of a message at rate $R$. Give
$X,Y,V$ weights $1,d,d-1$ and let $D$ be the actual weight of
$g$. In band $bd-2\le D\le(b+1)d-3$ its total jet degree is at most
$b$. Write $a=\deg_Y P$ and $ad+w_P$ for its weight.
The sums of the first and second charges have the respective bounds
$$
              aD+bw_P,\qquad a(D-d+1)+(b-1)w_P .
$$
These are the same weighted resultant bounds as in
[the earlier split calculation](split-contact-weights.md#two-charges-for-repeated-factors).
They use the global polynomials $A$ and $B$. Although $H$ depends on
the received ordinate, its restriction to $P$ is unchanged. Both
charges apply regardless of whether a given section hits the site.
They may be used as global costs in the ordinary or the weighted
quotient comparison.

## Using the second budget separately

Use the scalarization, primary equation, grouping by irreducible
factors and [quotient argument](short-contact-profiles.md#what-carries-over-from-interpolation)
of the preceding proof. For $t=n-e$ impose primary order $r_0$ and
derivative cap $h_0$. Put
$L=\lfloor n/\ell\rfloor$ and $b_0=\lfloor(r_0t-1)/(d-1)\rfloor$.
A positive-derivative factor is large if it is assigned at least $L$
sections. There must be a large factor in any proposed violation
because $h_0L+b_0\le n$. Take $g$ to be the squarefree product of
the large factors and put $v_g=\deg_V g$. The primary parameters,
degrees and surpluses are as follows.

| Rate | $(r_0,h_0,\ell)$ | $b_0$ | Primary surplus at $n$ | Primary surplus at $2n$ |
|---|---|---:|---:|---:|
| $1/2$ | $(27,6,400)$ | 37 | 6,054,119,981 | 6,052,684,526 |
| $1/4$ | $(15,6,150)$ | 28 | 1,065,866,599 | 1,065,418,879 |
| $1/8$ | $(14,6,150)$ | 37 | 7,036,711,717 | 7,033,885,397 |
| $1/16$ | $(10,5,100)$ | 37 | 1,218,897,241 | 1,218,096,361 |

Write $M=n-(h_0-1)L-b_0$. A single large linear factor when
$v_g=1$ has at least $M$ assigned sections in either budget.
The linear argument below rules out **any** such factor with that
many sections, regardless of what other factors exist.

Suppose now that $v_g=2$ and that the proposed list exceeds $2n$.
At most $(h_0-2)L+b_0$ sections lie outside the large groups. If
there are two large linear factors one of them therefore carries
at least $M$ sections, since
$$
                  U=2n-(h_0-2)L-b_0 \ \ge\ 2M.
$$
This case is impossible by the same linear argument. There remains
a single large quadratic, with at least $U$ sections. It is now
legitimate to use $U$ in place of $L$ in the mixed resultant bound
for this quadratic. At budget $n$ we keep $L$ throughout, allowing
either one or two large factors.

The following table shows why it matters. At each rate only one
comparison uses the larger population. Each entry headed “required”
is the integer floor of the relevant degree bound **including** any
discarded sections. The population must strictly exceed it.

| Rate | $L$ | Required at $n$ | $U$ | Required at $2n$ |
|---|---:|---:|---:|---:|
| $1/2$ | 2,684,354 | 2,562,430 | 2,136,746,195 | 2,048,794,826 |
| $1/4$ | 7,158,278 | 6,704,861 | 2,118,850,508 | 2,050,899,188 |
| $1/8$ | 7,158,278 | 4,299,503 | 2,118,850,499 | 1,265,958,709 |
| $1/16$ | 10,737,418 | 7,854,902 | 2,115,271,357 | 1,525,574,495 |

## Coverage of the comparisons

**Higher weights.** For $v_g\ge3$ we cover every weight from
$v_g(d-1)$ through $r_0t-1$. For $v_g=2$ the corresponding starting
weights are $11d-2,10d-2,11d-2,13d-2$ in rate order. We use the
[exact maximum site price](short-contact-profiles.md#tight-costs-at-high-weights).
At half rate the initial interval $11d-2\le D\le12d-3$ uses the
budget-dependent population above and total jet degree bound 11.
After allowing $b_0^2+b_0$ discarded sections the comparison is
against $2\lfloor(W-1)/d\rfloor+11h$. All other higher weight
intervals keep the original $L$ test. The verifier proves concavity
and both endpoint inequalities for each interval.

**Lower quadratic weights.** Use the original multiplicity profiles
of $T$, the earlier splits and the [order-five secant](short-contact-profiles.md#three-changes-to-the-quadratic-comparisons).
At quarter rate the secant on the degree-seven squarefree profile
uses $(r,h)=(850000,380009)$ at budget $n$ and
$(260000000,116238132)$ at budget $2n$. Here every assigned section
is used in the resultant. At half rate band 10 the degree-four
double piece now splits by its gcd with $B$. At sixteenth rate we
also cover all of band 12. There are 139 original profiles in that
band. Six splits give 162 cases, of which 155 use uniform order
150,000 and derivative cap 96,000 with prices in ten-millionths.
The seven others use site-dependent orders. The order cap for local
marks in this band is $b+2=14$.

For the new weighted rows we use the same individual and global
charges with the improvements proved above. The local maximum and
the tangent in $W$ are as in the [weighted comparisons](symmetric-all.md#six-remaining-quadratic-cases).
The mixed degree comparison is $2W/d+hb$ after discarding at most
$4b_0^2$ sections per group. Here $b$ suffices because every factor
of $g$ has total jet degree at most $b$ throughout its band.
The rows using the larger population at eighth and sixteenth rates
concern respectively band 10 with pieces of degrees two and three,
and band 11 with pieces of degrees one and four. In each case the
second piece has multiplicity two and divides $B$. The verifier
contains all the integer parameters. Unchanged comparisons reuse
the preceding verifiers.

**Linear factors.** Apply the [symmetric contact argument](symmetric-all.md#two-ranks-of-the-same-data)
to any one large linear factor with at least $M$ sections. Every
such factor has weight at most $r_0t-1$, derivative degree one and
total jet degree at most $b_0$. Select exactly $M$ sections. The
normalized curve comparison handles total degrees below 2, 3, 5, 7
respectively. For the other degrees the checker reconstructs the
linear comparison, using the following excesses $J$ and resulting
bounds. Neither a second large factor nor its contact orders enter
this calculation.

| Rate | $J$ | $M$ | Cofactor rank at most | Integral degree at most |
|---|---:|---:|---:|---:|
| $1/2$ | 0.970 | 1,060,320,017 | 1,057,635,715 | 395 |
| $1/4$ | 0.925 | 1,037,950,406 | 1,033,476,519 | 232 |
| $1/8$ | 0.920 | 1,037,950,397 | 1,030,792,169 | 145 |
| $1/16$ | 0.850 | 1,030,792,115 | 993,211,205 | 27 |

The positive nullity, moving-branch and stationary-branch inequalities
are rechecked with these parameters. The characteristic condition
$6dM^2<2^{157}$ uses only the selected $M$ sections, also at the larger
budget. The normalized count and the logarithmic-form proof then
rule out every such linear factor, completing the argument.

## Replay and limitations

Run the [probe](../../../scripts/probes/probe_contact_branches.py) from
the root with the following commands. The second needs the Python
package `z3-solver` and checks continuous interval positivity as well.

~~~sh
python3 -B scripts/probes/probe_contact_branches.py
python3 -B scripts/probes/probe_contact_branches.py --smt
~~~

| Rate | Higher intervals | Lower quadratic cases | Weighted cases | Linear intervals | Failed comparison one error later |
|---|---:|---:|---:|---:|---|
| $1/2$ | 29 | 191 | 8 | 42 | High at $D=5,905,580,019$ |
| $1/4$ | 15 | 120 | 2 | 38 | Secant at $D=2,415,919,093$ |
| $1/8$ | 14 | 200 | 9 | 33 | Tangent at $D=1,409,286,130$ |
| $1/16$ | 7 | 454 | 17 | 31 | Tangent at $D=754,974,705$ |

The two budget rows at a given rate fail their own fixed comparison
at the displayed weight. The program checks the sign change directly.
This limits the displayed certificates. It does not give a failure
witness for the underlying list problem. No MCA threshold is changed.
