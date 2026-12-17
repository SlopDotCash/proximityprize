# Signed quotient cuts at half rate

For $n=2^{30}$ and $k=2^{29}$, take any injective grid over a prime
field $p\ge P_{\rm BLS}$, any positive interleaving width and any
received word. At most $\lfloor p/2^{128}\rfloor$ messages have
at least **723,145,000 agreements**. This gives **350,596,824 safe
errors** and a **first-failure floor of 350,596,825**, gaining
25,000 errors over [the Hermite schedule](hermite-half.md).
This is a written proof with [exact arithmetic checks](../../../scripts/probes/fourth_order_lists/signed_half.py).
The exact first failure and a full Lean proof remain open.

## Primary and notation

Put $A=723145000$, $D=k-1$, $\gamma=A-D+4=186274093$.
Keep the [packed scalar reduction and Hermite primary](hermite-half.md#increasing-primary-multiplicity).
The local order, weight, total degree, fourth degree and grade caps
are $(2480,1843,3317,401,11681)$, where the grade is $3t+2x$
for total degree $t$ and positive-slot degree $x$.
With multiplicity 40 the Hermite cutoff is $L=3574691383955/2$.
The monomial count $Z$, sums of total degrees and weights $P,U$
and local rank $R$ are unchanged. Thus
$$
 (Z-1)L-(DP-U+nR)=3131084184581872303959>0.
$$
The same smaller cutoff $1787284083594$ gives two independent
equations, so the initial squarefree product of common last-slot
factors with minimum exponent at least 40 still has caps $(82,46)$.
Reserve the singular locus and use the same outside count.

Follow the [deletion procedure](half-cuts.md#which-factors-are-removed).
Write $(d,w,q,\mu)$ for the actual total degree, derivative weight,
fourth degree and grade of the current primitive product $H$.
Write $\Delta=dD-w+e$ for its discounted degree, $e\ge0$.
The [separant estimate](dual-sixteenth.md#the-dual-comparison)
gives $\sum_{a\in I_f}g_a\le\Delta+\gamma$ on any $A$ marked
hits of each regular solution, with $g_a$ the forward order of $H$.
By [primitivity](top-jet-contact.md#two-applications-and-the-formal-boundary),
$0\le g_a\le d+w$.

## One comparison for an entire excess interval

Fix caps $(W,v,c,C)$ on weight, total degree, fourth degree and
grade. Use $(W-w,v-d,c-q,C-\mu)$ for multipliers. As above write
$Z,P,U$ for the moments and use primes for the multiplier moments.
Let $R(j),R'(j)$ be the exact enlarged local ranks at order $j$
from [triangular contact](triangular-contact.md#formula). At fixed
total degree the grade cap is an upper bound on $x$, so the equality
proof applies to both supports.

Choose integers $b,\alpha>0$ with $b>(\alpha+1)(d+w)$ and set
$$
 B(e)=dD-w+e+\gamma,\qquad
 T_\alpha(g)=n\big[R(b-\alpha g)-R'(b-(\alpha+1)g)\big].
$$
Orders $b-\alpha g_a$ sum to at least $bA-\alpha B(e)$ on each
marked hit set. By the [signed quotient](tilted-sixteenth.md#signed-quotient)
it suffices that
$$
 F(e)=(bA-\alpha B(e))(Z-Z')-D(P-P')+U-U'
       +(dD-w+e)Z'-\max_{0\le g\le d+w}T_\alpha(g)>0.
$$
For a reducible squarefree product the same determinant proof
applies under the hypothesis that every vanishing equation is a
multiple of the product. Indeed the multiplication map, equality
of the kernel with its image and the local injections use only
primitivity, additive gradings and vanishing of the product.
The conclusion then gives an equation missing at least one factor.
Cut on that factor's regular locus, delete it and restart. The
[differential cuts](differential-cuts.md#the-count) take place over
the rational function field and require only jet caps on this
auxiliary. No coefficient height estimate is needed.

Write $e_0=10^9$ at $(d,w,q)=(16,8,1)$ and zero elsewhere.
For fixed physical supports the slope of $F$ is
$Z'-\alpha(Z-Z')$. The verifier chooses
$\lambda=\lfloor Z'/(Z-Z')\rfloor$ and tests only prices
$\alpha\le\lambda$, so $F(e_0)>0$ covers all $e\ge e_0$.
For reproducibility, given an anchor $m$ and centre $j$, always
take $b=m+j\alpha$, including at the trial price $\lambda$.
Set $g_0=\lfloor B(e_0)/A\rfloor$ and
$$
 \alpha=\lambda-\max\left(0,\left\lfloor
 \frac{T_\lambda(g_0)-T_\lambda(g_0+1)}{A(Z-Z')}
 \right\rfloor\right).
$$
This rule merely selects a price. The check evaluates every
integer contact, including both endpoints.

## Supports and coverage

Use the old [ordinary comparisons](stronger-linear-half.md#parameters-and-common-comparison)
with the physical supports of [Hermite half](hermite-half.md#increasing-primary-multiplicity).
At weight at least twelve apply Light at $(3,12,2,15)$ for $q\ge2$
or $(4,12,1,12)$ for $q=1$. The first grade bound follows from
three positive slots, and the second degree bound from $w\le3d+1$.
Keep the Low contact test at $(1,4,1,3)$ with allowance four on
solved factors. At weight below twelve, $q\le2$.

For $q=2$ proceed as follows.

* At $w=9$ apply Middle at $(13,9,2,39)$ for $d\ge13$.
  At $w=10,11$ apply Middle at $(7,10,2,21)$ for $d\ge7$.
  For the remaining degrees $d\ge3$ use the signed tests below.
  These comparisons cover the full regular population without a
  second-derivative split.
* At $w=8$ keep [the leading-coefficient split](split-covariance-half.md#setup-and-first-comparisons).
  For ordinate degree $M\le9$ use the Middle frequency test at
  $(2,8,2,6)$ with allowance $132695953$. Otherwise use ordinary
  Adaptive at $(18,8,2,54)$ for $d\ge18$ and signed Adaptive
  for $d=17$. For $d\le16$, $10\le M\le d-2\le14$.
  Use the split-factor estimate or the two irreducible comparisons
  of [weighted curvature](weighted-curvature.md).

For $q=1$ use Middle at $(40,4,1,120)$ for $d\ge40$.
The ordinary Linear thresholds $(d,w)$, each with grade $3d$, are
$(24,7),(19,8),(15,9),(8,10),(6,11)$. Below those thresholds
use signed Linear for the rows in the table. For $(16,8,1)$ below
$10^9$ excess use the retained case of
[weighted curvature](weighted-curvature.md), with the same full
high-contact allowance. The surviving isolated degree bounds by
increasing weight four through eleven remain $39,39,39,23,16,9,6,5$.

The table gives unscaled $(m,W,c,C)$. Insert $v=6800000$ and divide
all five entries by $s$, rounding down. Keep $j$ unscaled. In the
first row take $d=3,\ldots,12$ at weight nine and $d=3,\ldots,6$
otherwise, and use the entry of $(3,4,4,5,6,7,7,8,9,10)$ indexed by
$d-3$ from zero for $j$.

| $q$ | $w$ | $d$ | Grade restriction | $(m,W,c,C)$ | $s$ | $j$ |
|---:|---:|---:|---|---|---:|---:|
| 2 | 9–11 | as above | all | (5008000,3371000,405000,23975000) | 20 | as above |
| 2 | 8 | 17 | all | (5050000,3770000,408000,24000000) | 14 | 13 |
| 1 | 8 | 17 | $\mu\le59$ | (5025455,3901615,773855,23970215) | 2 | 13 |
| 1 | 8 | 16–18 | remaining | (5035500,3894300,771300,23820100) | 2 | 13 for 16–17, 14 for 18 |
| 1 | 9 | 10–12 | all | (5008000,3371000,638000,23975000) | 2 | $d-2$ |
| 1 | 9 | 14 | $\mu\le45$ | (5015995,3396701,641770,23874250) | 2 | 11 |
| 1 | 9 | 13–14 | remaining | (5025835,3428333,646410,23750250) | 2 | $d-3$ |
| 1 | 10 | 7 | all | (5008000,3100000,570000,23975000) | 2 | 6 |

Every signed row has $w\ge9$ or $d\ge16$. Therefore
$\max(3d,15)\le\mu\le\min(5d,3d+2w)$ by $x\le t,w$ and the
need for three positive slots at weight nine or more. This gives
161 linear and 218 quadratic comparisons. After division by
$(b-\alpha)(Z-Z')$ and rounding down, the smallest signed margins
are 3066 for $(d,w,q,\mu,g)=(17,8,1,59,12)$ and 12041 for
$(9,9,2,45,8)$ respectively.

## Population

Keep the [Hermite population ledger](hermite-half.md#population).
The signed comparisons for $q=2,w\ge9$ fit the Middle weight and
degree caps, the one for $q=2,w=8$ fits Adaptive and all last-linear
signed comparisons fit Linear. Only the actual grade, degree and
excess branch of the current product determines the choice of support.
Thus each signed comparison charges one deletion. If a quadratic
product splits and a factor is deleted at weight eight, the
remaining factor has weight four. The weighted comparisons on two
subpopulations fit the two Adaptive charges or the retained allowance
as applicable. The original singular, exceptional and outside costs
remain sufficient.

For a short numerical bound, the ledger depends on the agreement
count only through $K_2=1+2kn/A+4(kn/A)^2$, once the retained
allowance and all degree caps are fixed. The summands have nonnegative
coefficients, so multiplying the old maximum ceiling by
$(723170000/A)^2$ and rounding up bounds the new total. This gives
$151527805471055136155887311917194168778$, leaving
$2567382150903520272934842609707355707$ below the minimum budget.
The verifier also checks $6A\ge n$, $10(A-k)\ge n$, the frequency
conditions and the same characteristic bounds as before. Replay
from the repository root with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/signed_half.py
