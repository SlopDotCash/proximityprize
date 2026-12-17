# Inactive sites force a nonzero differential determinant

**Written theorem, with exact verification.** For an injective coset of the order-$2^{30}$ subgroup, normalize to
the subgroup $H$ by rescaling the coordinate. At the half-rate predecessor put

\[
n=2^{30},\quad e=2^{28}-1=3l,\quad l=89478485,
\quad M=e+3=268435458.
\]
Assume characteristic

\[
p>2nl(3l-1)=51580834393763427249029120,
\]
which includes the designated primes and the smaller boundary prime.
If an MCA pair has these `M` bad parameters, every geometric irreducible
component of its minimal apolar locator has bidegree `(a,3a)` with

\[
\boxed{a\ge7456542},\qquad
\boxed{12g\ge268435444a+12},
\]
where `g` is its normalization genus. Thus there are **at most 11
components**, and their normalization genera sum to at least
**2,001,599,741,180,134**. Each component has at most two deck
transformations of the form `x -> c x` or `x -> c/x`, `c in mu_n`.
For odd `a` that group is trivial.

The earlier [component argument](cubic-apolar-sharpness.md#minimum-degree-of-every-component-on-a-production-subgroup)
gives `a >= 466034`, at most 191 components and a total genus lower
bound of 125,099,765,486,935. The present theorem is stronger in the
**saturated `M=e+3` case**. It does not cover the spare-root case
`M=e+2`, exclude an irreducible locator, or change an operational
threshold. No assumption about three collinear lifts is used.

The new input is that the *same inactive sites occur on every
component*. It prevents a low-dimensional relation between two
subgroup powers, so a second-order differential determinant is
nonzero. The exact apolar divisor identity is essential to this
step; a mere count of subgroup pairs would not give it.

[Exact verifier](../../../scripts/probes/probe_apolar_saturated_wronskian.py) ·
[Lean certificates](../../../ArkLib/Research/ProximityGap/Frontier/ApolarSaturatedWronskian.lean).
The curve arguments are written proofs. The verifier checks the identities,
inertia accounting and arithmetic without enumerating the production grid.

## 1. What saturation says on each component

Use the [minimal apolar locator and unit section](rate-half-apolar-predecessor.md)
and the [equality case](cubic-apolar-sharpness.md#universal-upper-bound-and-equality).
On the full divisor `D`, of bidegree `(l,3l)`, there is a unit
section `W` of `O_D(l+1,-3(l+1))` and an identity

\[
                 W^3 Z(X)=S(T).                                      \tag{1}
\]
Here `S` vanishes simply at the `M` marked parameters and `Z` is the
squarefree vanisher of the active set `A`, of size `3M`. The complementary
set `B=H\A` has size `e-5=268435450>0`. The grid vanisher is
`X^n-1=Z(X)B_0(X)`, where `B_0` is the monic vanisher of `B`.
Equation (1) is an equality of sections; no polynomial representative
of the negative coordinate-degree line bundle is being assumed.

All components dominate both projective lines. Restricting the unit
line bundle to the normalization of a component of bidegree `(a,r)`
gives `(l+1)(r-3a)=0`, hence `r=3a`. The marked fibers are reduced,
so the full divisor is reduced and nonsingular at every marked point.
At such a point, (1) identifies the ideals of `T-t_i` and `X-x`.
Both projections are therefore etale there.

Consequently, for **every** component `C` and every `x in A`, all
`a` points of `C` over `x` have marked parameters. Conversely, no
point over `B` has a marked parameter. In particular a point of

\[
 C\mathbin{\times}_{\mathbb P^1_T} C
\]
can never have coordinate pair in `A x B` or `B x A`, even after
normalization. This prohibition includes all geometric points,
not just those defined over the ground field.

## 2. The small deck group

Fix a component `C`, with `r=3a`, and work over the algebraic closure.
Every component of its off-diagonal parameter fiber product has equal
coordinate degrees: its two maps to `C` have a common degree `m`,
and both coordinate functions have degree `am`. This follows equally
from the transitive monodromy action on the `r` sheets: an orbital
has `m` entries in each row and column.

If the two coordinates are multiplicatively dependent, their torus
image has a primitive binomial equation. Equality of their positive
bidegrees forces `y=cx` or `y=c/x`. The equation of `C`, irreducible
in `T` over `K(x)`, and its transformed equation have a common root,
so they are proportional. The graph is a deck transformation of
`C -> P^1_T`. Every fiber-product component meets a marked fiber;
thus `c in H`. These transformations, with the identity, form a
subgroup `Gamma` of the dyadic dihedral group.

Let `d=|Gamma|`. The group acts freely on an etale marked fiber,
so `d` divides `r`. It also acts freely on **A itself**. Indeed,
a fixed coordinate in `A` would fix a marked point of `C`. A deck
transformation fixing an etale point is the identity: in the completed
local ring the parameter is a uniformizer and the transformation
fixes every power series in it. Thus `d` divides `|A|=805306374`.
As `d` is a power of two and this cardinality has dyadic valuation
one,

\[
                         d\in\{1,2\}.                               \tag{2}
\]
This use of freeness matters: a nonfree four-element dihedral group
can preserve a set of cardinality two modulo four. The verifier
includes that counterexample.

## 3. Why the power determinant cannot vanish

Let `Y` be the normalization of a non-toric off-diagonal component,
and put `u=x^n`, `v=y^n`. Then

\[
                           1,u,v,uv                                  \tag{3}
\]
are linearly independent over the constant field.

Otherwise, since both functions are nonconstant, either the image
is toric or `v=R(u)` for a nonmonomial nonsingular Mobius map `R`.
A marked point gives `R(1)=1`. Such an `R` has a simple zero or pole
at a finite nonzero value. Its pullback under `x -> x^n` still has
simple zeros or poles, because `p` does not divide `n`. Hence the
Kummer equation

\[
                         y^n=R(x^n)                                  \tag{4}
\]
is irreducible over `K(x)`: a simple valuation rules out every
proper power (or use Eisenstein, inverting `y` for a pole).
The coordinate image of `Y` must be the entire irreducible curve (4).
But every pair in `H x H` lies on (4), since `R(1)=1`, and these
points are smooth in the `y` direction. The projective map from
`Y` onto its image is surjective. Choose `x in A`, `y in B`.
A preimage would have one shared parameter, which Section 1 says
is both marked and unmarked. This contradiction proves (3).

This argument does not require the coordinates to generate `K(Y)`;
it makes no Kummer quotient-degree assumption. It also does not
assert that the original apolar locator is a cubic pullback.

## 4. The differential estimate, directly on the fiber product

Here is the needed local-to-global lemma. On a smooth projective
curve `Y`, suppose nonconstant `u,v` have equal degree `H_0`, (3)
is independent, and `2H_0<p`. Let `Sigma` be their combined zero
and pole support and let `N` count any distinct points with `u=v=1`.
Then

\[
             N\le\frac23 H_0+2g(Y)-2+|\Sigma|.                        \tag{5}
\]

Take the ordinary Wronskian of the three functions
`f=u-1`, `g=v-1`, `uv-1`. Replacing the last by `fg` leaves its
determinant unchanged. For any local differentiation it is exactly

\[
 \mathcal W=fg(g'f''-f'g'')+2f'g'(fg'-gf').                            \tag{6}
\]
Multiply by the cube of the differential to get a meromorphic
section of `(Omega^1_Y)^3`. It is nonzero. To see this without a
characteristic-zero transfer, all three functions lie in the pole
divisor `(u)_infty+(v)_infty`, of degree `2H_0<p`. A valuation-adapted
basis at an ordinary point has distinct orders below `p`; their
Vandermonde determinant is nonzero in the actual characteristic.

At a common-one point the three adapted orders are at least `1,2,3`,
so the section has order at least three. At a boundary point with
orders `alpha=ord(u)`, `beta=ord(v)`, the adapted valuations dominate
the smallest three of `0,alpha,beta,alpha+beta`. Their sum is

\[
 2\alpha+2\beta-\max(0,\alpha)-\max(0,\beta).
\]
Subtract three for the derivatives. Summing this boundary estimate,
the product formula cancels the first two terms and leaves
`-2H_0-3|Sigma|`. Outside the boundary and marked points the Wronskian
section is regular. Its total degree is `6g(Y)-6`, proving (5).

In our application `H_0=nam` and `m<=r-1`, so the uniform
characteristic bound in the statement suffices. Each of the `M`
marked fibers supplies exactly `rm` distinct points on `Y`: the
parameter cover and its fiber product are etale there. Thus (5) gives

\[
       \chi(Y):=2g(Y)-2+|\Sigma|
       \ \ge\ \left(3M-\frac23 n\right)am.                          \tag{7}
\]

[Cochrane--Yip--Yoo, v3, Sections 2.2 and 3.1](https://arxiv.org/html/2608.02568v3)
use local Taylor constraints and degree bounds to force differential
identities for additive decompositions. Equation (6) implements the
local-to-global step here, but their additive factorization and their
sumset classification are not hypotheses or conclusions of this
argument. The general Wronskian estimate is already present in the
[split-pencil note](quarter-split-wronskian-suborbits.md); the new
saturation argument supplies its previously unavailable nonvanishing
input on a general apolar collision component.

## 5. Exact ramification accounting

Let `g=g(C)`. The parameter cover has total ramification
`R_C=2g+2r-2`. It and its Galois closure are tame: `p>r` and the
monodromy group embeds in `S_r`. On the ordered unequal pairs of
sheets a transposition has index exactly `2r-3`. Factoring any
inertia permutation into its index-many transpositions and using
subadditivity of index gives the bound `(2r-3)R_C` on total
ramification of the off-diagonal fiber product.

Remove the `d-1` nonidentity toric deck graphs. On each, the inertia
action is the original sheet action, so its ramification is exactly
`R_C`. The remaining covers have combined degree `r(r-d)` over the
parameter and combined coordinate degree `a(r-d)`. Their zero/pole
support has total size at most `4a(r-d)`. Summing Riemann--Hurwitz
and then adding this boundary gives

\[
\begin{aligned}
 \sum_{Y\text{ non-toric}}\chi(Y)
 &\le -2r(r-d)+(2r-d-2)(2g+2r-2)+4a(r-d)\\
 &= (12a-2d-4)g+30a^2-(24+4d)a+2d+4.                 \tag{8}
\end{aligned}
\]
On the other hand, summing (7) gives

\[
 \left(3M-\frac23n\right)a(3a-d)
 \le (12a-2d-4)g+30a^2-(24+4d)a+2d+4.                \tag{9}
\]
There is a non-toric component: `r=3a>d` by (2).

## 6. The integer consequences

Put `C_0=n/4-12=268435444`, `q=12g-C_0a`, and let `G` be three
times the right side of (9) minus three times its left side. Direct
expansion, checked independently by the verifier, gives

\[
\begin{array}{ll}
 d=2:&4G=(12a-8)(q-12),\\
 d=1:&4G=(12a-6)q-(n/2+192)a+72.
\end{array}                                                        \tag{10}
\]
Therefore `q>=12` in both cases; in the second case even

\[
                   q>n/24+16,\qquad q\ge44739259.                   \tag{11}
\]
For example, substituting `q=n/24+16` in the second expression
leaves `-n/4-24<0`. The general bidegree genus bound is
`g <= (a-1)(3a-1)`. Combining it with `q>=12` gives

\[
 0\le 12(a-1)(3a-1)-C_0a-12
   =a(36a-C_0-48),
\]
so `a>=ceil(n/144+1)=7456542`. Since the component degrees add
to `l=89478485`, twelve components cannot fit.

The sum of the degrees is odd, so at least one component has odd
`a` and hence `d=1`. Summing (10)--(11), for `c` components, gives

\[
 12\sum g\ge C_0l+44739259+12(c-1).
\]
Even discarding the last term gives the total genus in the opening.
The same argument works for dyadic lengths `n=2^(2s)>=64`, with
`e=n/4-1`, under the displayed characteristic bound: it gives
`12g >= (n/4-12)a+12` and `a>=ceil(n/144+1)`.

## 7. The coordinate collision curves are large too

Let `E` be the normalization of the image of a non-toric collision
component `Y` in the `(x,y)` product, and let `j=deg(Y -> E)`.
Its two coordinate degrees are equal, say `b`, and `jb=am`.
The marked points of `Y` have at least `3M am/j=3M b` distinct images
on `E`; a degree-`j` finite map has at most `j` preimages of a point.
All are common-one points of `x^n,y^n`. In particular each active
coordinate has a complete étale fiber of `b` points of `E` over active
coordinates. Several branches may have the same second coordinate.
The mixed active/inactive prohibition and Section 3 apply on `E`
itself. Its boundary has at most `4b` points, so (5) gives

\[
 6g(E)\ge(9M-2n-12)b+6=268435462b+6.
\]
Since `g(E)<=(b-1)^2`, this forces the separate bound

\[
                    \boxed{b\ge44739246}.                            \tag{12}
\]
The number is independent of the possible degree `j`; assuming that
`x,y` generate the whole collision function field is unnecessary.

A non-toric deck automorphism of `C -> P^1_T` has `m=1`, hence `b<=a`.
It therefore requires `a>=44739246`. As twice this number exceeds
`l` by seven, **at most one locator component can have any non-toric
deck automorphism over the parameter**. Every other component has
full parameter deck group of size at most two. In particular at most
one component can be Galois of degree `3a` over the parameter line.
This excludes symmetry families, not arbitrary monodromy.

There is also an explicit nondegeneracy bound for future higher
Wronskians. Put `E'` for the curve with field `K(x^n,y^n)` and
`c=[K(E):K(E')]`. This is a Galois Kummer extension, with group
`Gamma'` contained in `mu_n x mu_n`. The kernel of either coordinate
projection of `Gamma'` preserves `A`: start with a point above an
active coordinate, apply a scaling of the other coordinate, and use
the mixed-site prohibition. A scaling acts freely on `H`, so each
kernel has order dividing `|A|` and is at most two. Therefore

\[
 c\le2n.                                                            \tag{13}
\]
This is a statement about symmetries of the **coordinate image**,
not an unjustified assertion that they lift to parameter deck maps.

Independently `c<=b^2`. An irreducible non-toric equation supported
in `[0,b]^2` has three noncollinear exponent points. Their difference
lattice has index at most `b^2` (twice the area of a triangle in the
square), and every stabilizer element annihilates that lattice.
Writing `H_0=deg_{E'}(x^n)=nb/c` gives

\[
 b\le2H_0,\qquad n\le bH_0,\qquad
             \boxed{H_0\ge23171}.                                  \tag{14}
\]
Thus every rectangle with either exponent side at most 23170 is
linearly independent in `x^n,y^n`, before imposing local vanishing
conditions, subject to its separate characteristic degree budget.
This makes larger auxiliary spaces available. No stronger production
exclusion from those spaces is claimed here.

A [weighted count of cyclic rotations](apolar-orbit-weights.md)
strengthens (13) to $c\le65536$ and (14) to $H_0\ge733007806464$.
The count retains all branches of the normalized coordinate image.

## Reproduction and limits

```
python3 -BO scripts/probes/probe_apolar_saturated_wronskian.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ApolarSaturatedWronskian.lean
```

The standard-library verifier passes **68,774 explicit checks**.
It verifies (6), the exact boundary identity, all inertia permutations
through eight sheets, removal of a commuting deck graph, all 270
nonmonomial Mobius maps fixing one over `F_17`, the arithmetic identities
and the entire excluded degree interval by its factored certificate.
It also checks the sharp local order-three example
`f=t`, `g=t+t^2`, for which `W=2t^3`: a free extra zero cannot be
added to this determinant count. These small controls are not evidence
for existence or nonexistence of a production locator.

The Lean file checks sixteen declarations: the determinant expansion,
ramification and genus factorizations, deck-order arithmetic, degree and
component cutoffs, coordinate-image and power-image degrees, the
unique possible component with non-toric deck symmetry, total genus
and literal production constants. Their
printed axioms are confined to `propext`, `Classical.choice`, and
`Quot.sound`. The curve, normalization, etaleness, Kummer irreducibility
and Riemann--Hurwitz arguments are written, not end-to-end Lean proofs.
The count concerns the true supports of literal MCA-bad parameters;
nonjointness is used by the existing apolar reduction and is not
replaced by mere decodability. No rows or witnesses are constructed.
The profile `a=l`, `g=(l-1)(3l-1)=24019197475771736` still satisfies
(9). Thus this determinant alone **does not exclude `M=e+3`**.
The `M=e+2` case and the operational threshold remain open.
