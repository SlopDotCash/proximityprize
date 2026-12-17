# Repeating the polar count after deleting regular assignments

Use $n=2^{30}$, $k=2^{29}$, $D=k-1$, $A=727650000$,
$\gamma=A-D=190779089$ and
$B=\lfloor P_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$.
The grid is any injection into $\mathbf F_p$ for a prime
$p\ge P_{\rm BLS}$. The tolerance is $2^{-128}$ and the interleaving
width can be any positive integer. The conclusion is safety through
**346,091,824 errors**, a gain of 40,000 over
[the first compression argument](mca-polar-compression.md).
This is a written proof with exact arithmetic checks. The
[Lean certificates](mca-cubic-parents.md) give separate bounds.

## Why repeat the same interpolation?

When a factor accounts for too many regular assignments, interpolation
forces its powers into *every* level of the auxiliary space. The
[first compression](mca-polar-compression.md#3-forcing-powers-of-one-product)
uses this to bound the degree of the product of those factors. We
can ask what happens to the order count on the rest of the assignments.
The powers are still there. On the remaining labels the factors can
contribute only through the nonregular intersection. Consequently each
forced copy saves the entire regular allowance in the fixed part of
the order estimate. The moving part sees the smaller real sample.

The distinction between deleting labels and deleting factors matters.
Replacing the original equation by the product of the other factors
could turn a multiple intersection into a regular one. We keep the
original equation, separant, assignment and interpolation spaces.

## 1. Interpolation and the reference direction

Suppose more than B scalars are bad. Use the simultaneous projection,
one witness per scalar and strict assignment of
[the previous argument](mca-polar-compression.md#1-interpolation).
Keep the whole nonjoint support with A distinguished hits. With
$i,j,\ell$ the positive jet exponents, $x=i+j+\ell$, total jet
degree t and index $I=i+2j+3\ell$, the spaces have these bounds.

| Space | m | t | I | ℓ | j+2ℓ | j+ℓ | 2j+3ℓ | t+2⌈x/2⌉ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Primary |177|239|104|29|59|47|96|301|
| Short |1000|1356|574|157|315|259|528|1704|
| Large |7600|10268|4545|1315|2637|2067|4233|12988|

For height h, the scalar exponent plus t is at most h. Use the
same centered mixed lifts, five moments, signed source lengths
and local rank upper bound as before. In particular the short
shape's signed length $mA-1356D=-346955316$ only weakens the lower
bound. At primary height $H=10116$ there are 63,709,955,581 columns
and net dimension at least 364,366,568,145,470. Let F be the
squarefree product of assigned third-order factors, $s=I(F)$,
$S=\partial_3F$. For either auxiliary, at level L use the span over
$\overline{\mathbf F}_p(X)$ of interpolants of weight below
$mA-(L-1)\gamma$. Its rank $r_L$ satisfies

    net ≤ γ Σ_{L≥1} r_L,             ord_P V_L ≥ L

at every witness P with scalar fixed. These are the band count and
variation inequalities of the linked argument.

Use the following rows for the large space, indexed by s.

| s | w | h | 1000α | 1000λ | 1000u | 1000v |
|---|---:|---:|---:|---:|---:|---:|
| 3–46 |46|728000|517|3500|294|768|
| 47–57 |57|636000|760|3900|294|765|
| 58–75 |75|538000|840|4800|252|750|
| 76–88 |88|490000|930|5200|228|735|
| 89–96 |96|466000|966|5400|214|725|
| 97–101 |101|453000|983|5450|207|719|
| 102–104 |104|446000|997|5240|203|714|

Use the [lower-order charge](mca-polar-compression.md#2-the-clipped-count)
$L_0(s)$ there with 231 replaced by 239, 462 by 478 and $r=106-s$.
In particular $L_0(0)<B$. Use the same four discard allowances
$E(h)$ with $Z_0=(H,239,108)$ and $Y=(H+h,10507,4651)$.
Here 108 is divisible by six, $H(H+h)<p$, $7H<k$ and $n-A+1\le k$.
The order and separant tests are on the original factors. The
allowance applies once to the sample at each positive level.

Write $P(a,d,e)=e^3(360d(2a-d)-330ae+85e^2)/216$. Change the
reference direction to $b=(H,239,w-2)$ and set $V=P(b)$ and
$\rho=(a_1,a_2,a_3)=\nabla P(b)/(5V)$. On a factor g, $\rho(g)$
means the dot product with its three actual maxima. Use this linear
identity only with four reference slots, as in the
[generated class argument](mca-clipped-rank.md). Repeated slots use
the generated Newton classes.

Form the [derivative graph](mca-derivative-products.md) with input
$(H,239,w)$. With its usual directions E, O, I′, G and J′ the
projected cubic is

    E³ + OE² + OI′E/2 + OI′G/4 + OI′J′/6.

Here $E=(H-1,238,w-2)$, $O=(H-1,238,w-3)$,
$I'=(H-2,237,w-6)$, $G=(H,239,w+1)$ and $J'=(H-3,236,w-9)$.
All lie in the ordinary chamber. All but G fit b and G fits
$(1+3/(w-2))b$. Replacing the slots successively on each
threefold against nef classes therefore costs at most
$\kappa(k+4)^3b^3$, where $\kappa=35/12+3/(4(w-2))$.
The separate nonregular estimate below still allows $w/(w-2)$
for the F slot.

## 2. The first sample

Measure mass in units of B. Put

    v₀=αλ,        v₂=κ(k+4)³V/B,      T=4k³V/B,       p₀=a₃+(a₁+a₂)/3,
    e(y)=y+2(a₁+a₂)y/(3p₀)+3(a₁+a₂+a₃),
    Nₛ(y)=T w/(w−2) e(y)⁴,       m(y)=v₀y−Nₛ(y).

For each assigned factor with $y=\rho(f)<u$, retain up to $m(y)$
of its regular mass. Retain the other assignments to F. Define C
as the product of the factors at which regular mass was removed.
All masses may be fractional.

Here are the adjustments to the
[fixed and moving order estimates](mca-polar-orders.md).
The ordinary graph direction of a jet-dependent factor g has
$\rho$ at most $e(y)$ since height is at least degree and degree
at least one third of index. For a small fixed factor outside F
intersect it with F. For one in F intersect it with S on the
nonregular locus. The order-fixing and separant cuts ensure that
these are genuine component incidences on the retained sample.
The local length pays the full order, including order one.
The ordinary graph bound gives $N_s(y)$ for the order sum divided
by B. At a regular assignment only its assigned factor in F can
vanish and it has order one. Thus every small fixed factor pays
at most $v_0 y$ in total.

For $y\ge u$ intersect with a nonzero first jet partial. The
factorial order sum divided by B is bounded by both $T e(y)^5$
and $v_2 y^2$. On mass $\alpha$ the variance inequality gives
the same bound $v_0 y$ for the first moment. Indeed the replay
checks $\alpha(\lambda^2 y-\lambda)\ge T e(y)^5/y$ at $u,v$
and $(\alpha\lambda^2-v_2)v\ge\alpha$. Convexity gives the
intermediate values, and the second estimate gives the whole
tail. If the real mass is less than $\alpha$ append zero orders
only for this variance estimate. For the small factors concavity
on $[a_1+a_2,u]$ gives

    m(y) > max(y/(45p₀), R T e(y)⁴),    R=max(92000/H,1356/239,574/(w−2)).

At each positive level let x be the moving class plus the unit
cube paired against $b^4/V$, and put $z=\rho(h+5,10272,4551)$.
For fixed multiplicities $m_g$ one has $x+\sum m_g\rho(g)\le z$.
The moving intersection bounds the square order sum divided by
B by $v_2\Delta$ with

    Δ = x² − (120 r_L x³/V)^{1/4}.

This uses the same disjoint leading boxes and mixed intersection
inequality as the first compression. Cauchy on real mass $\alpha$
and the level order give

    L S₀ ≤ v₀(z−x) + √(v₂ τ₀ Δ),         0 < x ≤ X,                 (1)

with $S_0=\tau_0=\alpha$, $X=z$, provided retained mass exceeds
$\alpha+E(h)/B$ before the level discards.

For later use take $S_0,\tau_0,X$ positive and set
$\lambda'=v_0/S_0,\ \beta'=v_2\tau_0/S_0^2$ with
$\lambda'^2>\beta'$. Positive rank implies $C_0=\lambda'z-L>0$.
For $q=\max(0,\lambda'-C_0/x)$ we have $q^2\le\beta'$ and

    120 r_L ≤ V x⁵(1−q²/β′)⁴.

A rational bound suffices. Choose $p\ge0$ with $p^2<\beta'$ and
$P_0(p)=3p^2-8\lambda'p+5\beta'\ge0$. Then

    x(β′−p²)+4x(β′−q²) ≤ X P₀(p)+8p C₀.

Subtracting the left side gives
$(X-x)P_0(p)+4x(q-p)^2+8p(C_0+xq-\lambda'x)\ge0$.
Apply arithmetic–geometric mean to the five terms on the left.
This gives the bound in `rank` after division by
$120\beta'^4(\beta'-p^2)$ and multiplication by V. The replay
uses a 60-step bisection to pick p and checks the signs exactly.

For all seven rows the resulting upper sum times $\gamma$ is
less than net, with least surplus 123022081270635984737342041.
Thus retained mass is at most $\alpha+E(h)/B$. Adding $L_0(s)/B$
gives at most 998735 millionths in every row. Hence C is nonempty.

## 3. Forcing the product

At a regular assignment to f its order is one. If a level member
misses $f^L$, remove its full power of f. The remaining section is
coprime to f and vanishes on all its original regular assignments.
In the short space through height 92,000 the ordinary graph bound
costs at most $R T e(y)^4<m(y)$. This contradicts the choice of f
in C. Thus $C^L$ divides the entire level. Use the
[leading boxes and quotient count](mca-polar-compression.md#3-forcing-powers-of-one-product).
At height 24,000 exclude product height 2027 or more. At 92,000
exclude index at least 16 and exclude degrees above

    59, 56, 53, 51, 48, 45, 42, 38, 35, 30, 25, 18, 11

at indices 3 through 15. These are 15 tests. The decreasing limits
and additivity allow the same bounds on a factor at its own index.

In the large space through height 3,100,000 the analogous missed
power test uses the [terminal graph](mca-two-mark-bounds.md).
Use section direction $(3100000,10268,4545)$. For a factor of
degree d and index e the factor direction is
$(2026,\max(d,c+2),c)$ where $c=\max(e,5)$ through index eight
and $\max(e,10)$ thereafter. The height 2026 bounds the factor
alone. Form the five graph directions of §1 at this factor direction.
Use $E^3$ through index five, $E^3+OE^2$ through eight and the
whole cubic thereafter. These ranges correspond to last exponent
at most one, two and unrestricted. In the first range $c\ge5$
ensures $G\le5E$ even for actual index three or four. The
fourth derivative is linear in the cleared recurrence since the
second last-jet partial vanishes. Clear once at the end, giving
$G+iE\le(k+4)E$ for $i\le k-1$. The original strict factor
provides persistence, with $(k+4)2025>n-A$.

Polarize with the two directions and multiply by $(k+4)^3/B$,
rounding the numerator up before division. Compare to the smaller
endpoint clip for $d\le h_f\le2026$, $y\le u$. The 3,367 feasible
comparisons have ratio at most 938650 millionths. Thus every large
level in use also contains only multiples of $C^L$.

For product lower bounds $(a_0,d_0,r)$ on height, degree and index,
the quotient caps on height and the seven rows of the shape are

    h−La₀,
    min(h−La₀,10268−Ld₀,⌊(7600A−(L−1)γ−1)/D⌋−Ld₀),
    4545−Lr, 1315−L, 2637−2L, 2067−L, 4233−3L,
    12988−L max(d₀,2⌈r/3⌉).

In the last cap we bound $t+x$ linearly. A term of index r has
$x\ge\lceil r/3\rceil$ and $t\ge x$. A highest degree term gives
the other bound. The four previous deductions use a positive last
exponent. All linear maxima add under multiplication. Summing the
remaining monomials gives a rank upper bound by injectivity of
multiplication. The replay uses two interval sums for this count
and checks equality at every level.

At height 3,100,000 exclude $(5,5,13)$ and degrees one above
the following limits. At 163,000 exclude heights one above the
table with degree $\lceil r/3\rceil$. The least surplus in the
21 tests is 260513392650098865212911905.

| r | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $d_r$ |37|36|34|32|30|27|24|19|13|5|
| $h_r$ |1393|1357|1327|1295|1254|1218|1180|1131|1088|1042|

## 4. A second sample

Let $r=I(C)$ and assume each f in C has original regular mass
at most $p_f=p(e_f,d_f)$, where

    p(e,d) = (435e+17d)/10000.

Put $P_C=\sum p_f$ and $m_C=\sum_{f\mid C}m(y_f)$ over the
distinct irreducible factors. Additivity gives
$P_C=p(r,d(C))\le p(r,d_r)$.

If $s=r$ then $F=C$. At any positive large level every f is a fixed
factor. Such a level exists by the band count and positive net.
The same nonregular estimate after its discards bounds the whole
mass by

    (L₀(r)+E(h))/B + p(r,d_r) + r max_{3≤e≤r} Nₛ(a₁ h_r+a₂ d_r+a₃ e)/e.

This uses each factor's index as weight. The maximum over the ten
cases is 948287 millionths.

Otherwise $s\ge r+3$. Let M be the minimum of
$1-(L_0(s)+E(h))/B$ over these s in the current row. Return to
the original assignments. Delete only the regular assignments to
C and pay the discards at the current level. Take real mass
$\tau=\min(\alpha,M-P_C)>0$ from what remains, independently
at each positive level. Every factor outside C satisfies the
same regular limit when applicable. A witness assigned elsewhere
that also lies on a factor in C has $S=0$. The nonregular bound
therefore pays its entire order. Each f in C now costs at most
$N_s(y_f)=v_0y_f-m(y_f)$ and occurs at least L times. Cauchy on
the moving orders uses only the real sample. We obtain

    L(τ+m_C) ≤ v₀(z−x) + √(v₂ τ Δ).

Let $b_{ed}$ be the smaller endpoint clip on $d\le h_f\le h_e$,
$y_f\le u$. Use nonempty intervals with $3\le e\le r$ and
$\lceil e/3\rceil\le d\le d_r$. With $d_0=\lceil r/3\rceil$ put

    S₀ = min(α + r min b_ed/e, M + r min (b_ed−p(e,d))/e),
    τ₀ = min(α, M−p(r,d₀)),        X = z−L((a₁+a₂)d₀+a₃r).

Then $\tau+m_C\ge S_0$ by the two separate index-weighted minima,
$\tau\le\tau_0$ and $x\le X$ by the fixed product. This proves
(1) again. The replay checks the signs, taking zero rank when
$X\le0$ or $C_0\le0$. For $w=46$ also take the minimum with
the quotient count at $(d_0,d_0,r)$ **at each level**. Both
estimates apply to the same space. The least surplus across
70 tests is 2703476681480873552098437077 at $w=46,r=11$.

Thus some f in C exceeds its price. Its own $(e,d,\ell)$ is one
of 414 triples in the [terminal proof](mca-deletion-terminal.md).
Indeed $1\le\ell\le\lfloor e/3\rfloor$ and $e\le2d+\ell$, and
the product ceilings also bound individual factors. The terminal
proof contradicts this last excess.

The [polar replay](../../../scripts/probes/probe_mca_polar_deletion.py)
recounts the moments, sums both polar bounds and verifies all the
product exclusions. It uses Python integers and fractions. The
geometric estimates are written.
