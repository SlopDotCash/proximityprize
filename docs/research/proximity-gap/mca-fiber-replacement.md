# Trading a few missing hits for a whole set of common hits

The [defect bound](mca-fiber-defects.md) limits how many physical
sites can break a proposed quotient pattern. At an extremum, how
many labels must be affected at a *single* one of those sites?

A way to find out is to try buying new agreements elsewhere.
Prescribe a separate correction at each target site. Put all the
losses on a fresh set of coordinates. The corrections can be made
invisible at every existing extra hit by ordinary interpolation.
The risk is that some shortened masks could admit joint explanations
after the change. There is a way to read an old joint explanation
out of any new one, even if the corrections use entirely new
directions.

For example, suppose at an unrestricted maximum of total excess
every nominal mask comprises 133 power fibers and loses at most
16,912 sites, with at most 2,450 extra sites globally. **Some
single site is missing from more than 0.951 percent of all the
labels** that survive at this maximum, counting against their
nominal masks. In fact the conclusion holds within *every* choice
of a basis of the original quotient directions.

## 1. Available corrections

Use the [fiber coordinates](mca-fiber-defects.md#1-a-common-coordinate-space-for-all-the-fibers).
They identify physical words with $E$-valued quotient words,
$E=K[X]_{<d}$, by removing the factor $Q^{\ell-1}$.
Use $u_z$ for the divided difference at $z$. Keep $T_i,S_i,I_i,H,B,h,b$
as before. Write $D_y$ for the fiber at $y$, $L$ for the number
of distinct challenges and $N_y$ for the number having $y\in I_i$.

Suppose $|I_i|\ge\ell+1$. Assume both original rows and all their
messages use only the span of the $u_a$ for $a\in H$, after subtracting
global codewords. This follows from
[uniqueness](mca-fiber-defects.md#3-uniqueness-limits-the-total-number-of-holes)
under the hypotheses there. All original masks are full and genuine
and have size at least $A>k$.

A correction at quotient value $w$ consists of two scalar quotient
rows $p,q$ and a polynomial $g_i$ of degree below $\ell$ per label,
such that
$$
      \delta_i(v)=g_i(v)-p(v)-t_iq(v)=0\quad(v\in I_i,\ v\ne w).
$$
At $w$ its cost set consists of those labels with $w\in I_i$
and $\delta_i(w)\ne0$. Use any number of corrections for one
source $w$, taking $C_w$ to be the **union** of their cost sets.
The corrections may be newly chosen. In particular, their rows
need not be projections of the original pair.

Fix one target $y$, and select sources $w\ne y$. At each
$x\in D_y$ let $\Delta(x)$ be the vector of the old folded
discrepancies over all labels, divided by $Q(x)^{\ell-1}$.
Choose $u$ target sites $U\subset D_y\setminus(H\cup B)$.
Suppose that for each $x\in U$ the vector $\Delta(x)$
is in the span of the correction vectors $\delta(y)$.
It is enough for this to hold after restricting to any chosen
labels outside the nominal beneficiaries at $y$, provided
we count gains only on those labels. The nominal beneficiaries
are preserved automatically.

For each participating source put
$$
             z_w=u+|B\setminus D_w|.
$$
Suppose that
$$
 \begin{split}
       h+\sum_w z_w&\le d, \qquad |D_w\setminus(H\cup B)|\ge z_w,\\
       |S_i|-\sum_{w:i\in C_w}z_w&\ge A\qquad\text{for each }i.
 \end{split}                                                     \tag{1}
$$

**Theorem.** At a maximum of total excess we have
$$
                    u(L-N_y)\le\sum_w z_w|C_w|.                  \tag{2}
$$
With the restricted spanning condition replace the left hand
side by the number of requested gains over the $u$ target sites.
More generally the labels requested may differ at every site.

## 2. Placing the new hits

Take $z_w$ fresh sites $Z_w\subset D_w\setminus(H\cup B)$,
and let $Z$ be the union. For each correction $j$ at $w$
choose a multiplier $R_j\in E$ by prescribing the following
$d$ values.

* Use zero on $D_w\setminus Z_w$ and on $B\setminus D_w$.
* On $U$ prescribe the coefficients needed to cancel
  $\Delta(x)$ by the vectors $\delta_j(y)$.

All these points are distinct. Thus interpolation works, and
$R_j$ belongs to the span $E_w$ of the $u_z$ for $z\in Z_w$
by its support on $D_w$. It vanishes at every extra site.

Add $R_j$ times the quotient correction to the original
$E$-valued words, including the messages. These are legal
messages by the degree bound on each quotient polynomial.
Every requested gain is achieved. On an old nominal fiber
only the corrections from that fiber can cause losses,
only at the fresh sites and only for labels in $C_w$.
Every old extra hit survives. Condition (1) therefore keeps
every label above threshold.

## 3. Why a joint explanation cannot appear

Consider a single received row and one label. Suppose the
new row has a polynomial explanation even just on $S_i\setminus Z$.
Work in a basis of $E$ starting with the divided differences
for $H\cup Z$, which are independent by (1). Write the
explanation as an $E$-valued polynomial $P_i$ of degree below
$\ell$. Let $\pi_w$ be projection onto the fresh coordinates
$E_w$ in this basis and let $R_w$ be the span in $E_w$ of
the chosen multipliers at $w$.

For each $v\in I_i$ the difference between the explanation
and the changed row lies in the span of the old hole coordinates
and fresh coordinates at $v$. In particular for $v\ne w$,
$$
              \pi_w P_i(v)
                 =\sum_{j\text{ at }w} R_j\,p_j(v)\in R_w,
$$
where $p_j$ denotes the relevant row of the correction.
Here the old row contributes nothing to $E_w$ by the original
support hypothesis. There are at least $\ell$ such quotient
values. Interpolating modulo $R_w$ proves that $\pi_w P_i$
takes values in $R_w$ **everywhere**. Hence at any physical
extra site $x$ the value of $\pi_w P_i(\phi(x))$ under $e_x$
is zero.

Remove all fresh coordinates from $P_i$. On every nominal
fiber the remaining difference from the original row now lies
only in the original hole coordinates of this label. At every
extra hit removal changes the physical value by zero. The
result is an explanation of the old row on all of $S_i$.
The argument applies separately to each row, so a new joint
fit would contradict old genuineness.

This is why the choice of corrections in Section 1 is free.
The proof needs only membership of the projected polynomial
in the span of the multipliers. It never asks that the new
quotient rows themselves have polynomial explanations.
Summing gains and losses and using maximality proves (2).

## 4. The resulting concentration on the BLS grid

Use $d=2^{22}$, $\ell=128$, $s=256$ and either of the minimum
scores $132d+2451,132d+2452$. At the maximum of total excess
assume $h\le d$ and $b\le2450$. Every nominal mask then
contains at least 133 fibers, since even $132d+b$ is too small.
By the [defect count](mca-fiber-defects.md#the-extra-sites-see-a-small-quotient-space),
$h\le120051$ and the space $W$ of quotient directions has
dimension at most 49. Alternatively, if the nominal sizes are
at least 133 and the per-mask losses at most 16,912, the
global bound $h\le d$ is automatic.

Take **any** basis of $W$ from the original hole channels.
At a target $y$, the old discrepancy vector $\Delta(x)$ at
an ordinary site is a combination of the quotient discrepancy
vectors at $y$ of these basis elements. Indeed, for a hole
$a$ outside the target fiber its contribution at $x$ is
$$
                   \frac{Q(x)Q(a)}{x-a} E_y(W_a)
$$
in the notation of the defect count. Holes in the target
fiber contribute zero. Basis elements with source $y$ have
$E_y(W_a)=0$ and can be left out. For every other basis
element the original source channel is an available correction
with discrepancy at $y$ equal to $E_y(W_a)/(y-\phi(a))$.
Its cost set is exactly the labels missing at $a$ among the
nominal beneficiaries there.

Take $u=80000$. All size requirements of (1) hold since
$$
       120051+49(80000+2450)=4160101<4194304=d,
       \qquad 133d-4160101=132d+34203 .
$$
There are at least $d-120051-2450$ ordinary points per fiber.
For each $y$ it follows that
$$
                    80000(L-N_y)\le82450\sum_{w\ne y}|C_w|.       \tag{3}
$$
One can minimize over any available corrections spanning
the requested targets with at most 49 source fibers,
irrespective of the number of directions on those fibers.

If all masks have exactly 133 nominal fibers, some $y$ has
$256N_y\le133L$. Thus
$$
             \sum_{w\ne y}|C_w|
                   \ \ge\ \frac{80000\cdot123}{82450\cdot256}L
                   \ >\ 0.46619 L.
$$
For the original basis, one of its at most 49 members must
charge more than $0.00951L$ labels. With the
[production population estimate](mca-excess-rigidity.md#the-population-estimate)
this is more than $1.10\cdot10^{35}$ labels.

For unequal sizes at most $684n\,10^{18}$ scores reach
759,260,000 by that estimate. On the other labels
$|T_i|\le759260000+120051$. Hence some $y$ has
$$
     nN_y\le(759260000+120051)L+684n^2\,10^{18}.
$$
With $L\ge11626764440437983931573923101766351606$, (3)
still gives a cost exceeding $0.28407L$ and one basis
element charging more than $0.00579L$ labels.

The obstruction concerns how the discrepancies are distributed
**among labels**. A single site could still be missing from much
of the population. No hypothesis here forces the quotient to
exist, and a concentration of this kind alone does not rule out
a maximum.

## 5. Verification

The [direct test](../../../scripts/probes/probe_mca_fiber_replacement.py)
uses the BLS subgroup of order 64. Its first example uses
one source and a target in the eight-fiber partition.
Six labels gain eight hits and lose six in total. In the
second example three sources in the four-fiber partition
must leave the extra tests at one specified point unchanged.
Together they make two other sites common hits. In both
examples the test computes all folded values and verifies
the message degrees and a failure of joint interpolation
even upon deleting every fresh site from the changed masks.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaFiberReplacement.lean)
checks construction of the interpolating multiplier, the
removal of fresh coordinates given the fiber projection and
interpolation properties, the comparison of total gains and
losses and the numerical concentration bounds. The geometric
identification of those projections and the application to
the original quotient directions are written arguments.
