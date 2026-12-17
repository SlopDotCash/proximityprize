# Two extra challenges from concurrent lines

The [shifted product construction](mca-shifted-products.md) counts
one challenge for each distinct projection value on each group.
That count overlooks two points of the projective line. One point
can see the entire ordinary region at once. Another can see **all
the groups at once**, even though it loses an entire ordinary fiber.
This second possibility is easy to rule out by accident if one
requires every mask to avoid the padding coordinate.

The issue is how to use that second point without spending any
of the projected values we already counted. The reason it works
is local. We can prescribe signs along three paths so that a
collision at either derivative would force a nonzero binary carry
at a leaf. The same signs leave every locator phase available.

## The count

Use the BLS scalar prime, $m=2^{22}$, $Y=X^m$, $n=256m$,
$k=128m$, $g=2453$, $\rho=\zeta^{32}$ for a primitive $256$th
root $\zeta$, and $D=Y(Y^2-1)$. Fix any one of the
[512 phases](mca-phase-collisions.md#three-levels-of-identification).
Take all balanced 131-point masks $T$ in that phase omitting
$1,-1,\rho$. Write $K_+,K_-,K_\rho$ for the sizes of the images
of $L_T'(1),L_T'(-1),L_T(\rho)$, respectively, over this field.
There is a single received pair having at least
$$
                         1709(K_++K_-)+K_\rho+2                  \tag{1}
$$
distinct genuinely bad finite challenges at $132m+2452$ agreements.
For this pair **equality holds among all quotient messages**
$H(X)q(X^m)$ with $\deg q\le127$, even allowing new supports
and all choices of the outer polynomial. Here $H$ is the common
factor specified below. Equality uses the converse for joint
locator profiles. The lower bound by itself only needs the
derivative and phase calculations.

## 1. A mask outside all three images

Start with every inverse pair occupied once and perform the two
[switches](mca-rigid-projections.md#a-set-of-switches-that-determines-the-rows)
at $b=5,7$. Each switch empties pairs $2b,128-2b$ and doubles
$b,128-b,64-b,64+b$. This gives a balanced mask of size 131.
At the following indices prescribe the positive sign.
$$
 \begin{array}{c|rrrrrrr}
   &64&32&96\\
   &16&8&4&2&1\\
   &112&120&124&126&127\\
   &80&104&116&122&125
 \end{array}
$$
All these pairs are singletons. In particular $\rho$ belongs
to this mask $T_*$. The [finite check](../../../scripts/probes/probe_mca_concurrent_lines.py)
retains one choice of the remaining signs per value of
$(\sum j s_j\bmod512,\sum s_j\bmod4)$ by adding either sign at
a time. It reaches all 512 phases and verifies the three actual
locator values at $0,1,-1$ against ordinary masks in every phase.

Certainly $L_{T_*}(\rho)=0$ differs from all the old shifted values.
Suppose either pole derivative coincides with that of an ordinary
mask in the phase. For the negative derivative first exchange
siblings in both orientations. Use the [carry identities](mca-phase-collisions.md#carries)
and the [BLS separation certificate](mca-derivative-pole.md#why-reduction-to-bls-preserves-distinctness).
They apply with either root sign. The root half-difference is
integral and the half-differences at siblings have matching
fractional parts. With $\Delta$ denoting the new signs minus the
old, the integral carries satisfy
$$
 2q_{64}=\Delta_{64},\quad
 2q_{j/2}=\Delta_{j/2}+q_j,\quad
 2q_{128-j/2}=\Delta_{128-j/2}-q_j,\quad q_{\rm odd}=0.
$$

The root carry is zero or one. Before sibling exchange the old
top signs at $32,96$ are $(0,0)$ or $(-1,\pm1)$. For the positive
derivative, integrality forces $q_{32}=1$. After sibling exchange
either $q_{32}=1$ or $q_{96}=1$. A positive carry on a vertex whose
left child has prescribed positive sign forces a positive carry
on that child, by integrality. The first path of five prescribed
signs continues 32 down to an odd leaf before the exchange.
The last two paths continue 32 and 96 after the exchange.
This contradicts the terminal condition in either case.

## 2. One scale per group

Use $T_*$ itself as the reference locator. Put $m-g$ simple zeros
of the monic $H$ over $\rho$, 2127 over $1$ and 325 over $-1$.
This gives $\deg H=m-1$. Off those three fibers set
$$
           u=H L_{T_*}(Y)/D(Y),\qquad v=0.
$$
Set both rows to zero at every zero of $H$. These sites and the
253 ordinary fibers form the ordinary region $O$.
For an ordinary mask let
$$
                 f_T=H(X)\frac{L_{T_*}(Y)-L_T(Y)}{D(Y)}.
$$
These are polynomials of degree below $k$ by the phase equalities.
Their old hits on $O$ have size $132m-1$. On each of the three
remaining regions, their values divided by $H$ are constant.
They are nonzero by Section 1 and range over sets of sizes
$K_+,K_-,K_\rho$. At a pole use the derivative difference divided
by $D'$.

Use 1709 disjoint groups of size $g$ at each derivative and one
of size $g$ at $\rho$. Call their union $R$. The 1802 unused sites
can carry the zero pair. On group $j$ receive
$$
                      (u,v)=(0,H/\beta_j).
$$
For a normalized amplitude $a$ the selecting challenge is
$\beta_j a$. Choose nonzero scales $\beta_j$ making these values
distinct across all groups. If $V$ denotes the union of the three
normalized palettes, each earlier group forbids at most $|V|^2$
scales. The [omission count](mca-permuted-axes.md#5-one-marginal-identifies-the-missing-root)
with its phase error gives fewer than $4.77\cdot10^{34}$ masks per
phase. Consequently $3419|V|^2+1<p$. One may also require
the scales to be pairwise distinct, by using the whole set
$V$ for every group in the exclusion step.

Every selecting challenge gives $132m-1+g$ hits. Joint interpolation
would force the second polynomial to vanish from its old hits,
contradicting its nonzero value on the group. The same argument
applies at challenge zero, with zero message and
$$
              130m+(m-1)+3419g\ge132m-1+g
$$
hits. The missing ordinary fiber is more than paid for by agreement
on the whole active region. Its old hits still exceed $k$.

At infinity the folded word is $v$, zero on $O$. No single
polynomial of degree below $k$ can fit $u$ throughout $O$.
Its values on the ordinary zeros of $u$ would force it to be
zero, and $u$ is nonzero on the remaining ordinary fibers.
Thus infinity is genuinely bad. Pick $c$ outside the finite
challenges counted so far and replace the pair by $(v,u+cv)$.
The old challenge $t$ goes to $1/(t-c)$ and infinity goes to
zero. The change of basis is invertible, preserving the joint
test. This proves (1), and coordinate repetition gives the same
lower bound in every positive width.

## 3. A converse for the constructed pair

Return to the coordinates before the last row operation. Suppose
$t$ is finite and nonzero, and $Hq(Y)$ has the required number
of hits. On any of the three active fibers $q(y)$ is fixed. Thus
at most one group per fiber can hit, since the scales are distinct
and $t\ne0$. Even allowing all the unused sites there are at most
$3g+1802<m$ hits outside $O$. So at least 131 of the 253 ordinary
fibers must hit. On those fibers the monic polynomial
$$
                       L_{T_*}-Dq
$$
vanishes. Its degree is exactly 131. It is therefore the locator
of a set of 131 distinct ordinary points with the prescribed
evaluations at both poles and at zero.

For clarity, the [joint-profile argument](mca-profile-concentration.md#3-joint-profiles-when-the-poles-are-on-the-grid)
applies here **without a population requirement**. Compare this
locator directly to $L_{T_*}$, whose centered occupancy has zero
joint profile. If the new profile differed from zero, its shortest
real representative would have squared norm above 135 by the
two component exclusions. The centered occupancy itself has
squared norm at most 127. Thus its siblings are equal and its
path sums are seven. The size forces root occupancy one. The
two pole phases determine the signed sum modulo 512 and sign
sum modulo four by the explicit values in the phase identities.
Hence the new locator is one of the original ordinary masks.

It follows that its message is one of the $f_T$. The old hits
alone, even with the 1802 unused sites, fall short. The challenge
has to occur in a group image, proving the converse. Since the
outer polynomial space is closed under scalar multiplication,
the same count holds in the new chart. A scalar witness lost in
the change of chart could only occur at $c$, already excluded.

## 4. What is left to count

Let $B=\lfloor p/2^{128}\rfloor$. To exceed the budget using
(1) in some phase it is necessary and sufficient to have
$$
                    K_\rho\ge B-1-1709(K_++K_-)
$$
in that phase. With the existing [derivative bounds](mca-phase-collisions.md#the-third-moment-settles-both-overlap-models)
the numerical tests become

| Test for this count | Minimum shifted image |
|---|---:|
| Necessary | 715913261993568398407945730745742 |
| Sufficient | 11218633827868833010990626849380950 |

The two additional points matter for the exact integer question.
They do not close the gap between these tests. The argument
does not exclude other pairs or messages that vary within fibers.
In particular the previous upper bound on first failure at
520,091,245 errors remains unchanged.

## Verification

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaConcurrentLines.lean)
formalizes the dilations, passage from projective to affine
challenges, and the transfer to the MCA probability given the
ordinary fits and projected amplitudes. The evaluation and
classification arguments are written. The finite checks include
the [phase and path replay](../../../scripts/probes/probe_mca_concurrent_lines.py)
and the two separate BLS inputs from the
[derivative separation](mca-derivative-pole.md#why-reduction-to-bls-preserves-distinctness)
and [profile separation](mca-profile-concentration.md#verification-and-scope)
calculations.
