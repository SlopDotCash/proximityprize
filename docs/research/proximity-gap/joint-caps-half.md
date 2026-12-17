# Joint caps and switching moments at half rate

For every prime at least the BLS12-381 scalar prime, every injective grid
of length $n=2^{30}$, every received word and every positive finite
interleaving width, the dimension-$2^{29}$ list at **722,292,558 joint
agreements** has at most $\lfloor p/2^{128}\rfloor$ members.
Thus **351,449,266 errors are safe**, and the first failing LIST error
count is at least **351,449,267**. This adds **442** safe errors to the
[weighted grade comparison](combined-722293.md) and **3,955** to the
[marked-contact calculation](marked-contact-half.md). These are two
baselines for the same gain.

This is a written geometric proof with exact integer/rational verification.
The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/JointCapsHalf.lean)
proves the joint-grade range, the alternative-certificate inequality,
height columns and endpoint arithmetic. It does not identify chart ranks,
extract residual factors or formalize the complete list theorem. The
operational half-LIST floor in `PinnedBlsHalf` remains a separate formal
result. This improvement concerns the stated half-rate list setting.

## Two simultaneous caps

Retain the primitive regular factor and signed-quotient argument of
[affine-degree-schedule](affine-degree-schedule.md) and the marked cost
comparison of [marked-contact-half](marked-contact-half.md). Write $t$
for total monomial degree, $x$ for positive-slot degree, and $u$ for
weight. For a factor of actual total degree $d$, weight $w$ and grades
$\nu=\deg_{t+x}G$, $\eta=\deg_{2t+x}G$, one has

$$\max(2d,2\nu-w)\le\eta\le d+\nu. \tag{1}$$

Indeed a total-degree maximizer gives $\eta\ge2d$; a $t+x$ maximizer
has $2t+x=2\nu-x\ge2\nu-w$. Every monomial has
$2t+x=t+(t+x)\le d+\nu$. The maximizers need not coincide.
Lean proves the stronger finite-support inequality with $\max x$ in
place of $w$, including empty supports.

Intersect the old source with $2t+x\le h_2$. Its multiplier has both
caps $t+x\le h-\nu$ and $2t+x\le h_2-\eta$, in addition to the
usual shifts of total, weight and last degree. Additivity of these
nonnegative gradings under multiplication gives exactly this multiplier
support. At a fixed total degree the two caps impose the minimum of two
upper bounds on $x$, so the same triangular chart-rank proof applies.
The rank formula retains **both** inequalities in each of its counting
polytopes. We do not add two separate savings that could overlap.

For all modified degree-25 rows use $(W,V,c)=(577460,980545,118635)$.
The following finite schedule covers every finer grade from (1).

| Last degree | $\nu$ | $\eta$ | $h$ | $h_2$ | order $b$ | $\rho$ |
|---:|---:|---|---:|---:|---:|---|
| 1 | 30 | all | 1267500 | absent | 908500 | 9507 |
| 2 | 30 | 50–55 | 1267500 | 2233045 | 908000 | 9516 |
| 1 | 31 | 51–56 | 1267500 | 2213045 | 907500 | 9524 |
| 2 | 31 | 51–56 | 1267500 | 2213045 | 907500 | 9508 |
| 1 | 32 | 53,54,55 | 1250000 | 2215545 | 907500 | 9524,9516,9508 |
| 1 | 32 | 56,57 | 1250000 | 2195545 | 907500 | 9508 |
| 2 | 32 | 53,54,55 | 1254000 | 2219545 | 907750 | 9515,9507,9499 |
| 2 | 32 | 56,57 | 1254000 | 2199545 | 907750 | 9494 |

Other grades keep the old supports and marked comparisons. There are
47 degree-25 comparisons after refining the grade inventory, each checked
with both cone specializations and every contact $0\le g\le36$.
The limiting row is $(q,\nu,\eta)=(1,32,56)$, whose fixed support first
certifies 722,292,558 agreements. The unrefined $(1,30)$ row first
certifies 722,292,513. Only one finer grade is needed for each factor.
we charge the maximum enclosing proper-section bound, not their sum.

For the limiting row the selected price is $92212146033069063597712$,
again supported at contacts 18 and 19. Its margin, including excess, is

$$12220335032744660866570720837
 +(A-722292558)13003910743541863008498219200
 +e\,571155645617511945255489.$$

Lean checks that this expression is positive for every nonnegative
integer $e$ exactly when $A\ge722292558$.

## Five sections instead of thirty-two

The old longest moment descent belongs to the retained pattern
$r=6$, $\pi=1^{11}2^3$, of degree 23. Use its full 7,849 marked-fibre
Newton states and the same source

$$(m,W,v,c,C)=(320000,237343,429370,44154,1502283).$$

With $M=10^9$, write a certificate as
$(c_0,s,Q,z_{00},z_{01},z_{11},u_0,u_1)$. The two new certificates are

```
23649785123 -64159291206 60924792956 42648611 14197283 294885997 77542909 124643083
 4851702451  -8879907179 19867834757 38161398 52065777 244260271 72296565  85110252
```

For every retained state, both satisfy the local quadratic inequality
and both height columns of [fibre-moments](fibre-moments.md):

$$20z_{00}+3z_{01}+u_0\le M,\qquad
  11z_{01}+4z_{11}+u_1\le2M.$$

Thus each gives a valid deficit bound $B_i-n(Q_i/M)V$ at variance $V$.
Their **maximum** is also a valid lower bound for this same population.
At each descent step choose whichever certificate supplies the larger
permitted variance cutoff and hence the smaller next deficit bound.
This differs from taking the minimum over different unknown patterns;
all patterns still require separate checks.

More explicitly, with the inherited exact curvature quantities
$(Z,S,J,K,\ell)$, for a current deficit bound $U$ choose an index $i$
and a rational $v_0$ for which

$$B_i-n(Q_i/M)v_0>U.$$

The unchanged range argument then uses

$$T=S+(\lfloor n\ell v_0\rfloor-A)Z
       -n(J\ell^2v_0/2+K\ell/12).$$

Require $T>(\gamma-U')L$ and $0\le U'<U$, with the same quotient mass
$L$ and $\gamma=A-D+4$. Each selected certificate is valid on the entire
range to which it is applied. No common price is required across steps.
The exact replay closes the pattern with five sections, choosing the first
certificate at the first nontrivial step and the second at the next three.
Its successive deficit caps are 36480541,27985871,19729910,4376441,0.
At this marking the second certificate alone also finishes, in seven
sections. At 722,283,000 agreements both individual supplied recurrences
fail, whereas switching still finishes in five; this lower-marking check
does not establish a complete LIST endpoint there.
The verification uses fixed integer prices; no numerical optimization is
part of the certificate.

At the new marking all 1,208 moment patterns and 567,386 inherited states
are rechecked. The maximum schedule is **10**: another pattern grows
from nine to ten sections. Weight ten therefore fits the inherited
19-section allowance again; weight nine keeps 59. All marked-fibre
exceptions remain in the existing $2d$ allowance. The separate weight-eight
degree-22 schedule uses 19 sections, which are also charged.

## A marked excess cutoff

The old degree-22 affine comparison requires excess at least 518,307,737
at this marking. Price its local costs by the marked contact budget,
using the same argument as at degree 25, now with weight eight. The
selected price is $25260869615286860$. After subtraction the margin is

$$-9572747694876951229620234427
   +18492940220357499220\,e.$$

It is strictly positive exactly for integral $e\ge517643360$.
Lean checks this boundary and the predecessor. Below that cutoff,
use the reserved source

$$(m,W,v,c,H)=(266125,232935,361407,46981,799000).$$

The sharp joint local inequality $16g\le162+38h+c$ and its prices remain
as in the predecessor. All 1,992 states are rechecked and independently
reconstructed from 1,656 Newton multisets. The normalized strict margins
at actual grades 50,51,52 are respectively **523735,420764,318012**.
The new support remains inside the charged weight-eight parent caps.
Other reserved comparisons retain the old, larger cutoff; their coverage
is stronger than needed. There is no uncovered interval between the new
affine comparison and this reserved comparison.

## Audit, population and limits

The independent audit of the frozen predecessor found no revision needed
in the checked arithmetic: 268 distinct recorded population bounds,
recomputed 32-section charges, all 24 marked comparisons, and a fresh
production count for the limiting support agree. It also directly minimizes
the old quadratic on every full state, independently of the original
endpoint/discriminant branch test. Its least local slack is $2255/3657$.

For the two new quadratics, the least slacks are
$42346431103/60924792956$ and $15009967411/19867834757$.
Both are less than one: reducing either constant coefficient by one
produces an explicit failing state. Direct monomial enumeration and 144
actual Taylor matrices check 48 small two-cap supports, over primes
2,3,101, with two independent cone specializations. These are controls;
the characteristic-uniform geometric proof is the inherited triangular
rank theorem, not extrapolation from the small fields.

The complete 268-triple partition is unchanged. All marking-dependent
comparisons are rerun. Initial cuts still use 722,283,000 agreements. The
weight-twelve input still uses 722,000,000. The largest overall population
bound remains

$$135716351763242027709850028243660800000
 <146759943553630590310599705471681762236=R.$$

Among the final 68 profiles the maximum drops from
11789344296071673595442784897354092139 to
**7794655686616785648850542644710067248**. Every profile therefore
contradicts the population required of the extracted regular factor.

The local moment inequality, alternative-certificate rule and joint-grade
range are rate independent. **These fixed prices do not transfer numerically**
to the other three written endpoints: at agreement counts 474079600,
310672119,204297453, both moment intercepts $B_i$ are negative. Since
$Q_i>0$, neither can start a nonnegative-deficit descent at any nonnegative
variance there. The audit checks these signs exactly. This is a limitation
of these prices, not an obstruction to choosing new ones. Quarter rate's
current tight cases instead use weight-12/13 stopped quotients; a transfer
must reprice those actual residual inventories and their population charges.
No other-rate improvement follows merely from a rate-independent lemma.

The exact unrestricted LIST threshold, its full geometric formalization,
and the production prize remain open. The new fixed schedule fails at the
predecessor because of one degree-25 comparison; that failure is not a
received-word counterexample or an upper bound on safe decoding.

## Reproduction

From the checkout root, with assertions enabled:

```sh
python3 -B -m scripts.probes.fourth_order_lists.joint_caps_half --jobs 4 --report /tmp/joint-caps-half.json
python3 -B -m scripts.probes.fourth_order_lists.joint_caps_audit --report /tmp/joint-caps-audit.json
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/JointCapsHalf.lean
```

To replay the additional predecessor audit, first generate its unchanged
report with `marked_contact_half --jobs 4 --report /tmp/marked-contact-half.json`,
then pass `--frozen-report /tmp/marked-contact-half.json` to `joint_caps_audit`.
The production runner caps each of at most four workers at 4 GiB. Lean's
seven reported theorem dependencies use only `propext`, `Classical.choice`
and `Quot.sound` (some use fewer).
