# Charging contact and common factors to the same degrees

For $n=2^{30}$, $k=n/r$, prime $p\ge P_{\rm BLS}$ and any injective
grid over $\mathbb F_p$, every received word at every positive
interleaving width has at most $\lfloor p/2^{128}\rfloor$ messages at
$A$ or more joint agreements at these inputs.

| $r$ | $A$ | Safe errors | First failure at least | Gain over [plane caps](plane-cap.md) |
|---:|---:|---:|---:|---:|
| 2 | 724432191 | 349309633 | 349309634 | 61303 |
| 4 | 476042473 | 597699351 | 597699352 | 103534 |
| 8 | 313553297 | 760188527 | 760188528 | 114402 |
| 16 | 207581119 | 866160705 | 866160706 | 69674 |

The [all-band calculation with shared contacts](shared-contact.md)
gives stronger bounds at all four rates. This alternative calculation
retains the earlier rank inputs and shows how to use more degree bands,
extend the argument to weight ten and split the common-factor charge.

This is a written deduction using the existing order-four arguments
and published rank bounds. The [probe](../../../scripts/probes/probe_list_multiplicity_transfer.py)
checks the numerical deduction. No Lean verification or matching failure
construction is claimed. References here use the research notes through
`af025fa7` in the main research checkout.

## What overlap alone gives

Pack messages using an indeterminate as in [coupled incidence](coupled-incidence.md).
Write $D=k-1$. Choose $A$ hits per word. Among $L$ distinct words let
$p_a$ be the fraction choosing site $a$. Counting pairs gives
$\sum p_a^2\le D+(A-D)/L$, since every common hit costs a root of
the difference. Uniform frequencies already satisfy this relaxation
for arbitrarily large $L$ at all four inputs, where $A^2<nD$.

The preliminary calculation also fixed one word's $A$ hits and tested
$L$ other words. If they spend $S$ incidences inside those hits, their
internal pairs cost at least $(S^2/A-S)/2$ by convexity. Outside, the
union costs at least $LA-S-\binom L2D$ plus that pair saving.
The floating-point substitution $S=LD$ needs care since the continuous
bound turns upwards. In exact arithmetic the draft's bound is valid
but cannot certify safety here. Indeed the pair saving is at least
$\max(0,S-A)$ by integer occupancy. For $LD\le 2A$ this proves
the draft bound since $S\le LD$ and the rounded-up convex saving at
$LD$ is at most $\max(0,LD-A)$. Even the stronger resulting lower
bound $LA-\min(LD,A)-\binom L2D$ is at most $n-A$. After adding
$A$ it equals $jA-\binom j2D$ for $j=L+1$ or $L$, respectively.
For $j\ge2$ this is at most $nj/(2(j-1))\le n$ by $D\ge A^2/n$.
For $LD>2A$ the draft's unrounded expression factors as
$L(A-D)(2A-LD)/(2A)\le0$, so rounding up cannot help.
The proofs below use a common polynomial constraint on the list.

## Contact forces degree through weight ten

Use $d,w,q,\Delta=\Delta_*(G),g_a$ from sections 1 and 3 of
[coupled incidence](coupled-incidence.md). Take a remaining squarefree
product $G$ with $q=2$ and $8\le w\le10$. Its nonzero coefficient
$C=[Y_4^2]G$ has degree at most $d-2$ and derivative weight at most
$w-8$. It involves at most $X,Y_0,Y_1,Y_2$. Write $C_f=C(X,j_2f)$.
For any message $f$ hitting $a$,
$$
 \operatorname{ord}_a C_f\ \ge\ g_a-\min(2,\lfloor g_a/5\rfloor)
 \ \ge\ 4g_a/5.
$$
Indeed use the [backward chart](hit-miss-contact.md) with
$Y_0=y_a+TY_1-T^2Y_2+T^3Y_3-T^4Y_4+T^5U_4$.
The change from the forward chart is triangular and invertible over
the power series ring, retaining $U_4$. In a term of order $r\ge g_a$
the exponent $h$ of $U_4$ is at most $\lfloor r/5\rfloor$. On returning
to the forward chart, a contribution to $U_4^2$ requires $h\le2$ and
at least $2-h$ further powers of $T$ from $Y_4=U_3+TU_4$. This coefficient
is $T^2C$ in the forward variables. Use monotonicity in $r$, then
substitute the hit jet, which has integral power series coordinates
by Taylor expansion. No assertion about missed sites is required.

Unless $C_f=0$ identically, its degree is at most $\Delta-2(D-4)$
by removing the two last-slot powers. Summing on any $A$ hits $E$ gives
$$
 \sum_E g_a-\Delta\le \tfrac54(\Delta-2D+8)-\Delta
              =(\Delta-10D+40)/4.
$$
Put $u=A-D+4$. For increasing percentages $s_1,\ldots,s_j=100$
use $b_i=\lfloor s_i u/100\rfloor$ and thresholds
$Z_i=10D-40+4b_i$ for $i<j$. Split the actual degree $\Delta$ at
those thresholds, assigning equality to the interval on the right.
In band $i$ the allowance is $b_i$ and the degree lower bound is
$$
 z_1=Dd-w,\qquad z_i=\max(Dd-w,Z_{i-1})\quad(i>1).
$$
Indeed $\Delta<Z_i$ gives $\sum_E g_a-\Delta<b_i$ in each
nonfinal band. In the unbounded final band use the regular first
partial for $b_j=u$. As in [deletion](telescoping-quotient.md#removing-the-factors-one-at-a-time),
only words solving exactly one remaining factor regularly need the
auxiliary equation. A word solving several stays until its last
factor is removed or becomes part of the terminal count.

For a fixed product choose its band once. Use the same $b=b_i$ in
every cutoff $mA-t(\Delta+b)$ of the quotient chain, so the local
ranks telescope as in (16)–(17) of coupled incidence. In the loss
at step $t\ge1$ bound each width by $(L+b)_+-L_+$ with
$L=mA+W-tw-t(z_i+b)-D|\alpha|$. Indeed the remaining weight is at
most $W-tw$, $\Delta\ge z_i$, and the width is nondecreasing in $L$.
At fixed $w$ increasing $d$ only shrinks the support and increases
the lower bound weakly. Thus test each band at $d=\lceil w/4\rceil$.
The same source surplus must exceed each loss separately because
only one band applies to the actual product.

### Exceptional trajectories

At weights eight and nine write $C=C_0(X,Y_0)+C_1(X,Y_0)Y_1$.
If $C_1=0$, at most $d$ trajectories are roots over $F(X)$. Otherwise
exclude at most $d$ with $C_1(X,f)=0$. For the rest solve the first
order equation at a transcendental $\xi$, with parameter $z=f(\xi)$
distinct for every word. The [regular Taylor recurrence](graded-primary.md)
at order one expresses each evaluation with common denominator a
power of $C_1(\xi,z)$ and cleared degree at most $1+2kd$ in $z$.
This also follows by repeatedly applying
$\partial_X-(C_0/C_1)\partial_z$ to $z$, adding at most two denominator
powers and $2d$ numerator degree per derivative. Taylor factorials
are units. With at least two words, at most $D$ site conditions
can hold identically in $z$, since such hits are shared. Count
incidences at the other sites to bound the exceptional count by
$d+n(1+2kd)/(A-D)<n^2$ at the tested caps. The singleton case is
immediate. Here $d\le d_0=\lfloor v_4/\ell\rfloor$ and
$w_0=\lfloor W_4/\ell\rfloor$. Each deletion removes positive weight,
so at most $1+w_0$ products are tested, including a possible last
product. Reserve $(1+w_0)n^2$ once at rates using either test.

Weight ten occurs in the band tests only at sixteenth rate. Now $C$
can contain $Y_2$ or $Y_1^2$. Count the trajectories with $C_f=0$
in the first **three** Taylor coordinates at a transcendental centre.
The hypersurface has dimension at most two and filtered degree at most
$V_2(d_0,2)$, since $C$ gives one proper level-one cut with caps
$(d_0,2)$. A nonzero constant has no zeros. On each component use
the [graded recurrence and stratification](graded-primary.md#the-cost-of-solving-a-regular-equation).
Take the predecessor of the first generically nonzero last partial,
descending to a nonzero coefficient in fewer slots if necessary.
The predecessor vanishes on the component and gives a trajectory
identity at the transcendental centre. Its separant is nonzero on
the regular chart, where retaining the three inputs gives finite
fibres. The excluded separant zeros give a proper level-one cut,
so their total degree does not increase. Repeating through dimensions
two, one and zero costs at most $V_2(d_0,2)K_2$ per product, with
$B=kn/A$ and $K_j=\sum_{h=0}^j(2B)^h$.

Here $d_0=132$, $w_0=57$. The normalized volume is
$6\int_0^1\int_0^{2-2z}(132-y-z)\,dy\,dz=786$, integrating out
the weight-zero coordinate. Thus add $58\cdot786K_2$ on top of
$58n^2$. This covers even singular trajectories and allows overlap
between the two reserves. The probe rounds only after summing.

## Common-factor weight at half and quarter rates

Let $P$ be the product of **all distinct** irreducibles involving
$Y_4$ whose $\ell$th powers divide every primary equation over $F(X)$.
Treat regular solutions by the ordinary deletion and residual charts.
For terminal degrees $(d,w)$ the deleted factors have sums at most
$(d_0-d,w(P)-w)$. Split at weight $h$ as follows.

| $r$ | $(v_4,W_4,\ell)$ | $(d_0,w_0)$ | $h$ | $W_4-\ell h$ | Low $\Lambda$ | High $\Lambda$ |
|---:|---|---|---:|---:|---:|---:|
| 2 | (3110,1601,39) | (79,41) | 24 | 665 | 10582474945/9 | 362898745/9 |
| 4 | (4099,2202,43) | (95,51) | 35 | 697 | 3326223825 | 347340800/9 |

* If $w(P)<h$, use the full [graded primary](graded-primary.md)
  off-factor charge and deletion caps $(d_0-d,h-1-w)$.
* Otherwise divide every primary equation by $P^\ell$. Outside $P=0$
  the jet multiplicity remains at least $\ell$ by the local unit property.
  Apply the geometric part of graded primary to this family with caps
  $(v_4,W_4-\ell h)$ by additivity of weight. No new interpolation
  or rank hypothesis is needed. Any common last-slot factor of
  multiplicity at least $\ell$ already divides $P$, and hence
  contributes no outside words. Use deletion caps $(d_0-d,w_0-w)$
  on the original factors.

For each case compute the compressed caps and proper-intersection
envelope $\Lambda$ in graded primary (2) with its indicated weight
cap. Keep the original $V_4(v_4,W_4)K_2$ in both cases, which is
conservative by inclusion of the smaller exponent body.

In the second case cover singular solutions on each factor $H$ of $P$
by the proper intersection with its last partial, nonzero and coprime
to $H$ by irreducibility and the characteristic bound. For actual pair
$(a,b)$, graded primary (1) and homogeneity bound its degree by
$V_4(a,b)$, since the partial has caps $(a-1,b-4)$. The same recurrence
and stratification cost $K_3$ per degree. Bounding the exponent body
by $[0,a]$ times the weight-$b$ simplex on slots one through four
gives $V_4(a,b)\le5ab^4/24$. Summing with $\sum a\le d_0$ and
$b\le w_0$ adds at most $5d_0w_0^4K_3/24$ in the high case.
Double counting intersections is harmless. Include the $52n^2$
exceptional reserve in **both** quarter-rate cases. Maximize the
coupled charge separately and take the larger result.

| $r$ | Maximizer $(d,w)$ in both cases | Low ceiling | High ceiling |
|---:|---|---:|---:|
| 2 | (9,7) | 150983049640786474091394213598091885154 | 153328126796910311279492575088000397939 |
| 4 | (10,9) | 150641798300255618039759243157147051954 | 153970570128239245228610264424347906732 |

## Certificate and handoff

Keep the rank supports and published rank bounds of [plane caps](plane-cap.md).
Changing $\ell$ changes the primary contact test and compression while
leaving the interpolation space fixed. Truncate the auxiliary degree to
$\min(v,\lfloor mA/D\rfloor)$ for the source moments, quotient tests
and every deletion charge. The full support still bounds the rank.
Use the ordinary off-factor bound at eighth rate and graded primary
with $\Lambda=7653100725$ recomputed at $\ell=65$ at sixteenth rate.

| $r$ | $\ell$ | Auxiliary degree | Linear | Quadratic | Band percentages | Primary slack |
|---:|---:|---:|---|---|---|---:|
| 2 | 39 | 10187 | 21,18,15,9,2 | none | none | 28945887 |
| 4 | 43 | 14187 | 28,26,23,20,15,10 | 0,0 | 80,94,100 | 99459886 |
| 8 | 63 | 18689 | 35,33,30,27,24,20,14,6 | 0,0 | 85,90,100 | 1124 |
| 16 | 65 | 24745 | 43,41,38,35,31,27,21,13,6 | 24,0,0,6 | 78,92,99,100 | 2480 |

Linear and quadratic caps start at weights four and eight respectively.
For a positive cap test the next degree by the ordinary inequality.
Zero removes the entire weight using all indicated bands. After each
sequence test the next weight at minimum degree by the ordinary rule,
covering all higher weights by monotonicity, including $q\ge3$ at
weight at least twelve. In the coupled maximum include the empty
product and every residual degree through each cap, testing both
an irreducible quadratic and every feasible split into two linears.

The middle band matters at eighth rate. Using just $85,100$ at
weight eight gives a final margin of $-11567339566167993404175867$.
Inserting $90$ raises the last band's degree lower bound and makes
all three margins positive.

| $r$ | Critical ordinary cut $(d,w,q)$ | Ordinary margin | Least band margin | Ceiling of list bound |
|---:|---|---:|---:|---:|
| 2 | (10,7,1) | 25236821942965101186 | — | 153328126796910311279492575088000397939 |
| 4 | (16,8,1) | 193236541836059537058 | 2096940978357455931533626 | 153970570128239245228610264424347906732 |
| 8 | (3,10,2) | 25745822331163418017106283 | 1760754868336010285687028 | 119288591537542233735700711257741260142 |
| 16 | (44,4,1) | 66698178078977536322620446 | 1324957188842315628598948 | 127867628472290042262181525980062480021 |

Each ceiling is below 154095187621958656428822154526901524485.
Packing preserves joint hits and the budget increases with the prime.
Run from the repository root with assertions enabled.

```sh
python3 -B scripts/probes/probe_list_multiplicity_transfer.py
```

The probe takes both ranks as published inputs, reproduces the prior
critical margins, checks 135 small width sums by enumeration and
tests all new boundaries. At one fewer agreement the ordinary margins
at half and quarter rates become $-56288522781807145875$ and
$-270389891829123620178$. Primary slack at eighth and sixteenth
rates becomes $-1664$ and $-306$. These failures apply to the fixed
profiles. They establish neither optimality nor a received word
witnessing failure.
