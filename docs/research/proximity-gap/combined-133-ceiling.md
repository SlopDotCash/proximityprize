# A uniform list ceiling through combined dimension 133

At the BLS half-rate predecessor let
$$
 n=2^{30},\qquad D=536870911,\qquad A=549453955,\qquad
 e=n-A,\quad g=A-D .
$$
Use an injective grid over a field of characteristic zero or greater than
$n$. Each of $M$ distinct polynomial messages of degree at most $D$
matches a single received word at $A$ or more sites. Mark any $A$ hits
per label, and write $r,s$ for the affine dimensions of the messages
and their monic complementary locators. The claim holds for every
marking and every positive finite width.

**Theorem (written proof).** If $r+s\le133$, then
$$
          M\le C=150469827954098399851709981857327777419.
$$
The reserve below $\lfloor p_{\rm BLS}/2^{128}\rfloor$ is
$3625359667860256577112172669573747066$. This reserve allows counting
a large sublist and a separate exceptional set. It does not bound an
unrestricted list with combined dimension above 133.

The two changes are a simultaneous loss estimate for all initial
segments of a partition and more precise use of the height of a
degree-six pencil. The proof recomputes every needed comparison at
$C$. Merely knowing that each comparison passed the larger prize budget
would be insufficient.

## 1. Reduction of the range

Suppose $M>C$. Pack the rows at positive width with powers of a
transcendental. Hits and distinctness are preserved and the locator
dimension is unchanged. The scalar message dimension can only decrease.
At combined dimension at most 132 the [degreewise count](pp26-sandwich.md)
already gives $C_0=140457559935390841199589537827082032850<C$. Hence
$r+s=133$ and both original dimensions survive.

The [binomial bound](shared-locator-rank.md) puts $57\le r\le76$.
For $r$ outside $[60,72]$ in that range, the maximum of the two
small-degree plane bounds $\binom{137}r/(r+1)$,
$\binom{137}s/(s+1)$ and the high-degree bound of
[graded contraction](pp26-sandwich.md) is at most
$147791243809522453666053950464681636800$ after rounding down.
These plane arguments use $\max(D/(r-1),e/s)<g$, valid throughout.

For $60\le r\le72$, put $m=s+1$. The
[arbitrary-pencil inequality](pp26-fiberrank.md) with
$\lfloor A/g\rfloor=43$ excludes growth at most two since
$\binom{135}r/(r+1-43)<C$. The argument of
[cubic omissions](cubic-locator-quotient.md) gives
$$
       \dim(VP_3)\ge s+13,\qquad c=\deg V=s+w,\qquad w\ge9
$$
on the normalized locator line. To include $r=60$ as well, note that the
[locator quotient](pp26-maximal-support.md) requires only $h\le e/s<g$,
where $h$ is the locator parameter height. In the cubic estimate use
$0\le a\le\lfloor r/3\rfloor$, the same cutoff
$\lfloor(r+a)/2\rfloor+2<r$ and numerator $\binom{144}r$.
The maximum fixed plus remaining population over this enlarged range is
$143242989881147941275604432941714252694$.

At $r=60$ the error-plane bound $\binom{137}{73}/74<C$ forces
message degree $d\ge r+2$. The [generic roots](secant-rank.md)
therefore give the two pencil increments $P=4,Q=10$, using four and
ten independent lifts respectively. The sets of cuts on the other
side are independent of these lifts. No common ratio field is needed.
The [rank-one descent](pp26-curvature.md) and growth-two exclusion
give rank nine at $(3,3)$. Now (6)–(7) of the
[secant calculation](pp26-secantgain.md) with unbounded chains give
$123846191285655569162278307922867597081<C$.

We are left with $61\le r\le72$. The [two-field proof](pp26-distinctfields.md)
applies with the same $C_0$. The three exceptional bounds
$$
 \binom{130}r+73\binom{73}2,\qquad
 C_0+2\cdot73\cdot2121^{73}/1024^{72},\qquad C_0+73\cdot2^{107}
$$
are all below $C$. Its largest remaining product count is
$149321369887915407299655464012044066185<C$. The locator degree
and the growth obstruction used in that proof were verified above.
Thus the two ratio fields coincide.

## 2. More constraints from the same error set

Use the notation of [dual supports](pp26-dual-support.md) and set
$k=d-r+1$. For $k\le5$, if $2h<g$ the quadratic error bound is at
most $\binom{142}s/\binom{s+2}2<C$. Hence $h\ge6291522$ and
$c\le83$, so $9\le w\le r-50$. The plane comparison used there to
rule out $a\le1$ is $\binom{136}s/(s+1)<C$. Only $k\le4$ needs
the dual argument.

For a label with $c-j$ actual errors let $b$ be the rank of $V$ on
these errors. Use a parity-check matrix for this evaluation space.
Delete **any** set of columns of rank $q$ and nullity $u$. The
remaining sites form a set of size $t=c-j-q-u$ and their evaluation
rank is $\beta=b-u$. Indeed the dropped dimension is exactly the
dimension of the evaluation code supported on the removed coordinates.
Restrict the cubic products to the remaining sites. The kernel has
dimension at most $c+4-t$ and the image dimension is at most $4\beta$.
Therefore
$$
 s+13+t\le c+4+4\beta,\qquad
 9+4(s-b)\le 3(s-u)+j+q.                                     \tag{1}
$$

Order the parallel classes by decreasing parameter $x_i$, the class
size minus one. Take the first $p$ classes. Their rank is at most $p$
and their nullity is at least $\sum_{i\le p}x_i$, even if their
representatives are dependent. Thus for **every** prefix
$$
       \sum_{i\le p}x_i\le s-\max(0,\lceil(9-j-p)/3\rceil).   \tag{2}
$$
The original count used only $p=1,2$ and the total parameter bound.

Replace the function $L(s,v,j)$ there by the maximum of
$\sum_i\binom{x_i+1}2$ over nonincreasing positive parts with
$x_1\le v$ satisfying (2), allowing the empty partition. The new
function is nondecreasing in both $v$ and $j$, as required in the
weighted counts. To compute it with remaining capacity $R$, try
every next part from 1 through the smaller of the previous part and
$R-\max(0,\lceil(9-j-p)/3\rceil)$. Stopping is always an option.
Once $p+j\ge9$, convexity fills the remaining capacity with as many
largest permitted parts as possible and one remainder. A second
recursion without this shortcut agrees at all 4,050 inputs tested.

All other prices in the dual proof remain unchanged. Use its original
bounds for $k\le3$. At $k=4$ use (2) in both cutoffs of the weighted
count. The required maxima are as follows.

| Conditions | Upper bound |
|---|---:|
| $k\le3$ | 108982728866675380672102408485111675691 |
| $k=4$, $r=65$, $w\le10$ | 147154495064508464787041398747076146622 |
| $k=4$, $r=66$ | 149970208651885949196149250415610736945 |
| $k=4$, $r=67$ | 150424431750621875203490126428122628956 |

## 3. The remaining pencil cases

Use the [secant gain](pp26-secantgain.md). The common-annihilator
proof of (3) there also works at $k=6$. Indeed its cut has dimension
eight and degree $l=13$. We have $l\le r-1$, $2l\le m$,
$c\ge2l-1$ and $w\ge k+1$. These are precisely the generic-root,
double-anchor, coprimality and opposite-pencil conditions. Thus
$P=8$ at $k=6$, and eight generic roots give that floor directly
for $k\ge7$. Formula (6) uses integral growth, which applies unchanged
at $P=8,Q=10$. For $k=5$ use $P=7$ and retain the chain ceiling
$\lfloor e/(6\cdot6291522)\rfloor+1=14$ since the pencil height
is exactly $6h$. At $k=4$ the corresponding ceiling is 17.

| Conditions | $P,Q$, chain ceiling | Largest population |
|---|---|---:|
| $k=4$, $r\notin\{65,66,67\}$ | 6, 10, 17 | 150360512080914888178708067782843634067 |
| $k=4$, $r=65$, $w\ge11$ | 6, 12, 17 | 149834237964975460118084808361232694074 |
| $k=5$ | 7, 10, 14 | 150469827954098399851709981857327777419 |
| $k\ge6$ | 8, 10, unbounded | 149419111506811486334358879571507720698 |

The maximum is $C$, at $r=66,k=5$. This completes the contradiction.
The table describes ceilings from the proof. No list attaining one of
these numbers is asserted.

## Reproduction and proof boundary

[Combined133Ceiling.lean](../../../ArkLib/Research/ProximityGap/Frontier/Combined133Ceiling.lean)
checks the implications (1) and (2), the numerical pencil bounds,
and the final comparison given the dual population inputs.
[The exact replay](../../../scripts/probes/probe_combined_133_ceiling.py)
computes those inputs and compares the path expressions with degreewise
recursion. The applications of the geometric lemmas remain written.
Run these checks from the repository root.

~~~sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.PrizeSecantGain
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/Combined133Ceiling.lean
python3 -B scripts/probes/probe_combined_133_ceiling.py
~~~
