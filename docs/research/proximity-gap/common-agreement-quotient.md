# Common agreement divisors give a bounded quotient list

At the polynomial-budget BLS half-rate predecessor write

$$
n=1073741824,\quad D=536870911,\quad A=549453955,
\quad e=n-A=524287869,\quad g=A-D=12583044,
$$
$$
B=154095187621958656428822154526901524485.
$$

This note proves a descent for **every candidate and every choice of marked
agreements**, when the message and locator series have the same ratio field.
It uses the exact divisor of their common marked agreements. In conjunction
with [the unequal-field dichotomy](common-parameter-constraint.md), it gives
necessary conditions on any list of more than B messages.

* The sum d+c of the two intrinsic series degrees is at least **135**.
* If d+c≤186, the entire list descends to one received word on at most
  **202 parameter values**. The descended messages have degree at most d
  and at most c errors. No labels are discarded.
* If the combined affine dimension r+s is 133, then d+c≥**137**.
  In its branch d+c≤186, the quotient has at most **195** sites.
* At r+s=133 and d+c=137, exactly two profiles survive the bounds below.
  $(r,s,d,c)=(66,67,67,70),(67,66,68,69)$. Both descend to 139 sites
  with agreement surplus two above the message degree.

These are unconditional necessary conditions, with a written proof of the
geometric application. They do **not** raise the unrestricted floor r+s≥133
to 134, exclude the two surviving profiles, or prove the prize predecessor.
The bounded quotient is an ordinary finite Reed–Solomon received word over
an extension field. Its grid is not asserted to be a smooth subgroup, and
its center is not asserted to have a bounded-degree polynomial interpolant.

For a finite positive interleaving width, first pack the coordinates with
independent transcendental weights, as in the earlier notes. The degrees
and ratio fields here are those of the resulting scalar spaces. Distinct
messages and all original marked agreements survive this packing.

The Lean module [CommonAgreementDescent](../../../ArkLib/Research/ProximityGap/Frontier/CommonAgreementDescent.lean)
constructs the quotient grid and single center, retaining every label,
from explicit normalized fibre data and the degree identity. It also proves
common-hit divisibility and the inactive-fibre root charge.
[CommonAgreementBudget](../../../ArkLib/Research/ProximityGap/Frontier/CommonAgreementBudget.lean)
kernel-checks the finite numerical surfaces used below. Normalization by
the ratio field and its application to the original list remain written
mathematics, as do the packing and shared-label bounds.

## 1. Normalize the two series together

Let Z be the squarefree vanisher of an arbitrary injective n-site grid.
Translate by one candidate so that the first message is zero. Mark exactly
A agreements for each candidate, and let L_i be its monic complementary
locator, of degree e. Let U be the span of the translated messages and V
the span of the L_i, with dimensions r and s+1. All statements concern this
particular marking. Over an algebraic closure k assume the ratio fields
of U and V are the same nonconstant field k(t).

Write t=a/b in lowest terms, of height h. Use the primitive binary-series
normalization explained in [secant-rank.md](secant-rank.md). There are
polynomials F,G and base-point-free families of binary forms, of respective
degrees d,c, such that in an affine parameter chart

$$
 f_i(X)=F(X)b(X)^d p_i(t(X)),\qquad
 L_i(X)=G(X)b(X)^c Q_i(t(X)).                         \tag{1}
$$

Here the p_i have degree at most d and have no common zero on the parameter
line, and the Q_i have no common zero. Put D'=max_i deg f_i≤D. Then

$$
 \deg F=D'-dh,\qquad \deg G=e-ch,\qquad d\ge r-1,\quad c\ge s.
                                                               \tag{2}
$$

Choose parameter infinity away from the finitely many grid images and
zeros of all the Q_i. This is possible over k, and makes b nonzero on the
grid and deg Q_i=c. Also none of the original locator forms vanishes at
X-infinity, since each L_i is monic of the same degree e. Consequently
no root of a Q_i is the image of X-infinity. Every fibre polynomial
$a-\tau b$ for such a root has degree exactly h.

Because L_i divides squarefree Z, every root of Q_i is simple, its whole
h-point fibre lies in the grid, the fibre is unramified, and it is disjoint
from the roots of G. Distinct fibres are disjoint. These assertions follow
directly by substituting into (1): a repeated root, ramification, or an
intersection with G would create a repeated root in L_i. No genericity of
the marks or original grid is used.

Let T be the union of the roots of the Q_i, and put q=|T|. Its elements
are the normalized locator-root palette. The squarefree common marked-hit
divisor is

$$
 C=Z/\mathop{\rm lcm}_i L_i.
$$

The exact factorization, up to nonzero constants, is

$$
 Z=C G\prod_{\tau\in T}(a-\tau b),\qquad
 \deg C=A-(q-c)h.                                  \tag{3}
$$

Indeed G is the common divisor of the L_i: the normalized Q_i have no
common zero. Their least common multiple is the product over T.

## 2. The exact common divisor pays for inactive fibres

Every common marked hit is a zero of every f_i, since the first message
is zero there. The normalized message family is base-point-free and b is
nonzero there. Thus F vanishes at each of these sites. The sites are simple,
so **C divides F**. Write F=C R, with R nonzero, and g'=A-D'≥g. Subtracting
degrees in (2) and (3) gives the exact identity

$$
 \deg R=(q-d-c)h-g'.                                \tag{4}
$$

A palette fibre is called inactive if F vanishes at every one of its h
sites. The divisor C has no roots in any palette fibre by (3), so this is
equivalent to R vanishing at all those sites. If z fibres are inactive,
their disjointness gives

$$
 zh\le\deg R=(q-d-c)h-g'.                           \tag{5}
$$

Put L=ceil(g/h). Since (L−1)h<g≤g', (5) implies

$$
             q-z\ge d+c+L.                         \tag{6}
$$

This is the crucial integer surplus. Charging merely the number of
inactive parameter values to deg R would lose the factor h and would not
prove the result.

For each active fibre choose one site x with F(x) nonzero, and define

$$
       \bar y(\tau)=y(x)/(F(x)b(x)^d).
$$

Whenever Q_i(τ) is nonzero, the whole fibre is marked for label i, since
G and that fibre are disjoint. Therefore p_i(τ)=\bar y(τ). One
representative serves **all** such labels. At least one Q_i is nonzero
at each τ, by base-point-freeness, though the construction does not need
this extra fact.

Choose any q₀=d+c+L active parameter values. On these distinct sites each
nonzero locator Q_i loses at most c agreements. Hence all the p_i agree
with this single center on at least d+L sites. Distinct original messages
give distinct p_i: multiplication by F and substitution by nonconstant t
are injective. Their dimension is r. The normalized locator space has
dimension s+1; evaluation remains injective because q₀>c. This proves the
claimed full-list descent.

In `CommonAgreementDescent.descend`, the normalized fibre data, root
implication, and identity (4) are explicit inputs. The theorem constructs
the active subset, uses its cardinality to select q₀ sites, constructs
the common center, and proves the d+L agreement bound for every label.
It does not assume a quotient center as an input.

## 3. Exact population bounds on the quotient

At q₀=d+c+L sites mark exactly d+L hits for each descended message, padding
its actual error set to size c if necessary. Two distinct degree-d
messages share at most d hits. Thus the marked c-subsets have Johnson
distance at least L. In particular L>c permits at most one label.
Otherwise three elementary bounds give

$$
 M\le P(d,c,L):=\min\left\{
 \left\lfloor\frac{\binom{d+c+L}{d+1}}{\binom{d+L}{d+1}}\right\rfloor,
 \left\lfloor\frac{\binom{d+c+L}{c-L+1}}{\binom c{L-1}}\right\rfloor,
 \left\lfloor\frac{\binom{d+c+L}{c}}
 {\sum_{j=0}^{\lfloor(L-1)/2\rfloor}\binom cj\binom{d+L}j}\right\rfloor
 \right\}.                                                     \tag{7}
$$

The first packs (d+1)-subsets of hits. The second packs (c−L+1)-subsets
of errors. The third packs disjoint constant-weight balls of radius
floor((L−1)/2). All are valid for arbitrary fields and centers; no finite
alphabet bound is used.

At r+s=133 the shared-label subspace inequality from
[shared-locator-rank.md](shared-locator-rank.md) supplies

$$
 M\le K(r,d,c,L):=\min\left\{
 \binom{133}r,
 \left\lfloor\frac{\binom{r+c+L-1}r}{\binom{r+L-1}r}\right\rfloor,
 \left\lfloor\frac{\binom{s+d+2L-1}s}{\binom{s+L-1}s}\right\rfloor
 \right\},\qquad s=133-r.                                      \tag{8}
$$

For the second term multiply each locator by all parameter polynomials of
degree at most L−1. This makes an L-dimensional space on each label,
in an ambient space of dimension at most c+L. Each nonzero multiplier
erases at most L−1 of the at least L crossed sites, so every crossing
survives. The error rows have dimension at most r+1.

For the third term multiply the error rows instead. Their ambient span
has dimension at most **d+2L**: the message products contribute d+L
dimensions and the multiples of the received word another L. Retaining
both contributions explains the 2L−1 in (8). Omitting one contribution
would give an unjustified stronger bound. Each label space has dimension
L, since each error row has at least L nonzero sites (cross it with any
other candidate's locator). The original locator lines have dimension
at most s+1. Apply the same subspace inequality with the sides exchanged.

### Why boundary tables cover smaller degree sums and larger gaps

To check d+c≤S and L≥L₀, puncture to d+c+L₀ sites. Then append S−d−c
fresh parameter values with center values avoiding every candidate.
This is possible over an infinite extension. Declare these sites errors
for every label; multiply each marked locator by their common vanisher.
Now the total degree allowance is S and the gap is L₀. The message
dimension and locator span dimension are unchanged. Apply (7) or (8) to
this padded list. No unproved numerical monotonicity of the minima is
being used. The padding argument uses the same list, with no loss in M.

## 4. Production comparisons and the tight profiles

The exact maxima for (7) on the indicated boundary are:

| d+c | L | Maximum of P over positive d,c |
|---:|---:|---:|
| 186 | 17 | 16068612283150663260179209009122267408 |
| 140 | 3 | 144749950953333286719520525668158497445 |
| 142 | 4 | 83645778279028818780219197507736072510 |
| 134 | 2 | 86218923998960285726185640663701108500 |

Every entry is below B. In a common-field over-budget list the existing
secant theorem gives r+s≥133, hence d+c≥132. If h≥g, (2) would give
d≤42 and c≤41, a contradiction. Thus L≥2. The last table row excludes
d+c≤134. Unequal fields already require d+c≥187 by the previous note,
so **d+c≥135 holds without assuming equal ratio fields**. The first row
forces L≤16 when d+c≤186, proving q₀≤202. It also forces
h≥ceil(g/16)=786441.

For comparison, P(67,68,2)=168742751255107987778391896727529312350>B.
This is an upper-bound survivor, not an actual overflowing list.

At r+s=133, maximize (8) over 1≤r≤132, d≥1, r≤d+1, s≤c:

| d+c | L | Maximum of K |
|---:|---:|---:|
| 186 | 10 | 62001106927676536445469462627786083020 |
| 145 | 3 | 141796436291674124915587402575207279900 |
| 136 | 2 | 86218923998960285726185640663701108500 |

These are also below B. Consequently d+c≥137; d+c≤186 forces L≤9,
q₀≤195, and h≥ceil(g/9)=1398116. If d+c≤145, then L=2.

At d+c=137 and L=2, the only profiles for which K>B are

| r | s | d | c | q₀ | Required hits | Possible h |
|---:|---:|---:|---:|---:|---:|---:|
| 66 | 67 | 67 | 70 | 139 | 69 | 6291522…7489826 |
| 67 | 66 | 68 | 69 | 139 | 70 | 6291522…7598374 |

In both cases K=161612775849962579844093647570028073800>B. The intervals
use g≤2h, dh≤D and ch≤e, all necessary inequalities. Neither interval
contains a power of two. Thus neither profile is possible for a parameter
whose height divides n=2³⁰, including a monomial subgroup quotient.
**There is no proof here that the height of a general rational parameter
divides n.** Excluding these rational parameters remains an actual step.
Likewise K(68,91,95,9)>B, so the gap-nine boundary is not removed by (8).

The optional full arithmetic search tests all feasible triples d,c,L with
d+c≤186 and height interval

$$
 \left\lceil\frac gL\right\rceil\le h\le
 \min\left(\left\lfloor\frac Dd\right\rfloor,
           \left\lfloor\frac ec\right\rfloor,
           \left\lfloor\frac{g-1}{L-1}\right\rfloor\right),
$$

omitting the last bound for L=1. It leaves 18,258 triples above the packing
envelope B, with maximal q₀=202 and L=16. These are necessary-condition
survivors only. The proof of the cutoff uses the boundary tables and the
padding argument, not this enumeration.

## 5. Why all palette fibres cannot simply be retained

Here is an exact characteristic-zero boundary case for the descent.
Take grid {±1,±2,±3,±4,±5}, parameter t=X², F=X²−1, and normalized messages

$$
 p_0=0,\qquad p_1=t-4,\qquad p_2=\tfrac{12}{7}(t-9).
$$

Use f_i=F p_i(X²). The received word is 180 at ±4 and zero elsewhere.
Mark the three parameter-hit sets

$$
 \{4,9,25\},\quad\{1,4,16\},\quad\{1,9,16\}.
$$

Every label has A=6 marked hits with D'=4, h=2, d=1, c=2. The two
ratio fields are exactly Q(X²): p₁/p₂ is fractional linear in t, and
Q₁/Q₂=(t−9)/(t−4). There are no common marked hits, so C=1 and R=F.
The palette has q=5 and its sole inactive fibre is t=1. Identity (4)
is sharp: deg R=(5−1−2)·2−(6−4)=2.

Both p₁ and p₂ are marked at that inactive fibre, but p₁(1)=−3 and
p₂(1)=−96/7. No quotient center there preserves both markings. Removing
the fibre leaves four active values, exactly d+c+ceil(g/h), and each
message has the promised two agreements. This example disproves the
unqualified all-fibre descent, while attaining the inactive-charge bound.
It is a rational arithmetic control, not evidence about production list
sizes or finite-field transfer.

## 6. Verification and limits

### Comparison with the December 17 main updates

[combined-722349.md](combined-722349.md) proves the written safe-list bound
at 722349000 agreements, giving first-failure floor 351392825 errors.
That marking is above the present 549453955 target, so its safe radius
does not settle this target. No improved unrestricted radius is claimed
by this note.

Commit `0676f5bb03`, in [pp26-sandwich.md](pp26-sandwich.md), excludes
(r,s)=(60,73),(73,60), leaving 61≤r≤72 at sum 133. Both profiles in
Section 4 remain. Its [square and power constraints](pp26-squares.md)
also remain compatible: their direct generic-root argument forces square
dimensions at least r+d and (s+1)+c for these profiles. For (66,67,67,70)
these lower bounds are 133 and 138, versus ambient upper bounds 135 and
141. For (67,66,68,69) they are 135 and 136, versus 137 and 139.
Thus the new square constraints supply no contradiction here. The
boundary tables above checked the larger original range of splits, so
restricting to 61≤r≤72 preserves every stated comparison.

The new contribution is the exact common-divisor identity, retention of
the whole list on an active quotient, and its resulting intrinsic-degree
and quotient-length constraints. The generic secant ranks themselves are
not strengthened. The rational saturated examples in `pp26-squares.md`
rule out improving those local ranks from rationality alone.

### Commands and formal scope

Reproducible commands:

```
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/CommonAgreementDescent.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/CommonAgreementBudget.lean
python3 -B scripts/probes/probe_common_agreement_descent.py --full
```

Both Lean modules use only propext, Classical.choice and Quot.sound.
The integer tables use kernel reduction, not native evaluation. The probe
independently checks all 598 packing boundary entries using factorial
rationals and a recurrence for the ball volume, checks the rank boundaries
and surviving profiles exactly, and verifies the example over Q.

This is the BLS polynomial-budget half-rate calculation. Its necessary
conditions also hold for overflow above a larger budget, including the
BLS-to-256-bit range with the same length and dimension. No cutoff for
the named linear-budget primes, the other three rates, or mutual correlated
agreement is proved here.

The unresolved cases remain high intrinsic total degree, and the surviving
bounded quotient lists. The common-field hypothesis alone places no upper
bound on d+c. Neither the factorization of Xⁿ−1 into the palette fibres nor
the two tight profiles has been converted into a contradiction. Further
progress must exploit restrictions beyond the counting envelopes verified
here, or prove a stronger generic secant contraction for the original
spaces.
