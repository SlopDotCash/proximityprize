# Charging contact and common factors to the same degrees

For $n=2^{30}$, $k=n/r$, prime $p\ge P_{\rm BLS}$ and any injective
grid over $\mathbb F_p$, every received word at every positive
interleaving width has at most $\lfloor p/2^{128}\rfloor$ messages at
$A$ or more joint agreements at these inputs.

| $r$ | $A$ | Safe errors | First failure at least | Gain over [plane caps](plane-cap.md) |
|---:|---:|---:|---:|---:|
| 2 | 724432191 | 349309633 | 349309634 | 61303 |
| 4 | 476089761 | 597652063 | 597652064 | 56246 |
| 8 | 313617644 | 760124180 | 760124181 | 50055 |
| 16 | 207631557 | 866110267 | 866110268 | 19236 |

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

## Contact forces degree even at weight nine

Use $d,w,q,\Delta=\Delta_*(G),g_a$ from sections 1 and 3 of
[coupled incidence](coupled-incidence.md). Take a remaining squarefree
product $G$ with $q=2$ and $w=8$ or $9$. Then
$C=[Y_4^2]G=C_0(X,Y_0)+C_1(X,Y_0)Y_1$ is nonzero.
For any message $f$ hitting $a$,
$$
 \operatorname{ord}_a C(X,f,f')\ \ge\ g_a-\min(2,\lfloor g_a/5\rfloor)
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

Unless $C(X,f,f')=0$ identically, summing on any $A$ hits $E$ gives
$$
 \sum_E g_a-\Delta\le \tfrac54(\Delta-2D+8)-\Delta
              =(\Delta-10D+40)/4.
$$
This keeps the actual degree in the estimate. Put $u=A-D+4$,
$h=\lfloor17u/20\rfloor$, $Z=10D-40+4h$. Below $Z$ take allowance
$h$ and degree lower bound $Dd-w$. At or above $Z$ take allowance
$u$ from the regular first partial and lower bound $\max(Z,Dd-w)$.
As in the original deletion, use the latter derivative only on
words solving exactly one remaining factor, regularly.

For allowance $b$ and lower bound $z$, use (17) of coupled incidence
with inner summand $(L+b)_+-L_+$ where
$L=mA+W-iw-i(z+b)-D|\alpha|$. Indeed the remaining weight is at most
$W-iw$ and the width increases with $L$. At fixed $w$ both tests
are worst at $d=\lceil w/4\rceil$. This eliminates the entire indicated
weight when both margins are positive.

### Exceptional trajectories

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
immediate. Reserve $(1+w_0)n^2$ over all deletions using these tests.

## Half rate uses the weight already spent

Let $P$ be the product of **all distinct** irreducibles involving
$Y_4$ whose $l$th powers divide every primary equation over $F(X)$.
Here $(v_4,W_4,l)=(3110,1601,39)$, so $(d(P),w(P))\le(79,41)$.
Treat regular solutions by the ordinary deletion and residual charts.
For terminal degrees $(d,w)$ the deleted factors have sums at most
$(79-d,w(P)-w)$.

* If $w(P)\le23$, use the full [graded primary](graded-primary.md)
  off-factor charge and deletion caps $(79-d,23-w)$.
* Otherwise divide every primary equation by $P^l$. Outside $P=0$
  the jet multiplicity remains at least $l$ by the local unit property.
  Apply the geometric part of graded primary to this family with caps
  $(3110,665)$ since $1601-24\cdot39=665$. No new interpolation
  or rank hypothesis is needed. Its common factors of multiplicity
  at least $l$ involving the last slot already divide $P$, and hence
  contribute no outside words. Use deletion caps $(79-d,41-w)$ on
  the original factors.

In the second case cover singular solutions on each factor $H$ of $P$
by the proper intersection with its last partial. For actual pair
$(a,b)$, graded primary (1) and homogeneity bound its degree by
$V_4(a,b)$, since the partial has caps $(a-1,b-4)$. The same recurrence
and stratification cost $K_3$ per degree. Bounding the exponent body
by $[0,a]$ times the weight-$b$ simplex on slots one through four
gives $V_4(a,b)\le5ab^4/24$. Thus add at most
$5\cdot79\cdot41^4K_3/24$. Double counting intersections is harmless.
Both cases maximize at $(9,7)$, with respective total ceilings
150983049640786474091394213598091885154 and
153328126796910311279492575088000397939.

## Certificate and handoff

Use the primary and auxiliary supports and rank inputs of
[plane caps](plane-cap.md) with the [graded](graded-primary.md)
sixteenth-rate profile. Recompute the auxiliary source degree as
$\min(v,\lfloor mA/D\rfloor)$, retaining the larger support for rank.
The ordinary off-factor bound suffices at eighth rate. Use graded
primary also at quarter rate. Keep the coupled deletion and terminal
maximum in each case. Here are the new residual degree caps in order
from weight four and eight respectively. Zero uses both degree bands.
After each row use the next weight with minimum degree, covering
all higher weights by monotonicity, including $q\ge3$ at weight
at least twelve.

| $r$ | Auxiliary degree | Linear | Quadratic | Primary slack |
|---:|---:|---|---|---:|
| 2 | 10187 | 21,18,15,9,2 | none | 28945887 |
| 4 | 14188 | 27,25,22,19,15,9 | 0,0 | 524 |
| 8 | 18693 | 34,31,29,26,22,18,12,4 | 0,0 | 643 |
| 16 | 24751 | 42,40,37,33,30,25,19,11 | 22,0,9 | 54 |

| $r$ | Critical ordinary cut $(d,w,q)$ | Ceiling of list bound |
|---:|---|---:|
| 2 | (10,7,1) | 153328126796910311279492575088000397939 |
| 4 | (23,6,1) | 151609125988924162201269561304734663318 |
| 8 | (32,5,1) | 105359750492701139512896687903546896690 |
| 16 | (34,7,1) | 134842867648209521891129764860413256999 |

Each ceiling is below 154095187621958656428822154526901524485.
Packing preserves joint hits and the budget increases with the prime.
Run from the repository root with assertions enabled.

```sh
python3 -B scripts/probes/probe_list_multiplicity_transfer.py
```

The probe takes both ranks as published inputs, reproduces the prior
critical margins, checks 108 small width sums by enumeration and
tests all new boundaries. At one fewer agreement the half-rate
ordinary cut fails and the other three primary slacks turn negative.
For further improvements, target those primary slacks first. Failure
of a sufficient test gives no received word witnessing failure.
