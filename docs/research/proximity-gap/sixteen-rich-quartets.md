# Four noncollinear seven-site cubic cores have exact maximum 22

On a smooth sixteen-site coset, consider received pairs admitting four
distinct pairs of degree-below-four polynomials, each jointly agreeing
at at least seven sites. Assume the four polynomial pairs are not all
collinear over the rational function field. In characteristic zero, or
in prime characteristic `p>2^120`, the maximum number of **all** bad
projective MCA challenges at eight errors is exactly **22** in this
sector. Over finite fields this is also the maximum finite-challenge
count when arbitrary invertible constant changes of the two received
rows are allowed.

The count includes decoders outside the four selected heads. It holds
on every smooth coset and over every extension of the permitted
characteristics. More generally the characteristic guard is
`p^b>2^240`, where `b=|⟨p,−1⟩|` in the units modulo 16. In particular
it covers every positive-budget prime field at tolerance `2^−128`.
It does not cover all positive-budget extension fields of small
characteristic.

The [29-label construction](sixteen-cubic-double-extra.md)
shows that an extremizer cannot lie in this sector. An instance without
four such noncollinear rich heads remains outside the theorem, including
instances with many smaller cores.

The proof is written with exhaustive integer-arithmetic certificates.
[Lean proves inversion of the graph interpolation kernel and the edge-profile arithmetic](../../../ArkLib/Research/ProximityGap/Frontier/CubicGraphInversion.lean).
The classification and MCA count are not end-to-end Lean theorems.

## Saturation forces a small partition

Call the four heads `H₀,…,H₃` and their full joint cores `C₀,…,C₃`.
The existing characteristic-free
[`four_noncollinear_meeting_excess_le`](../../../ArkLib/Research/ProximityGap/Frontier/PlanarSharpnessAndBarriers.lean)
bounds the sum over sites of `4−number of distinct head values` by
`4·3=12`. The joint-core excess is at least `28−16=12` and is bounded
by that meeting excess. Equality therefore holds throughout:

- every core has exactly seven sites;
- their union is the whole domain;
- every meeting is used by the received value, with no unused excess.

First suppose every triple of polynomial heads is noncollinear. The
four triangle determinants have degree at most six. At a site with
one coincident pair their total root multiplicity is at least two.
A coincident triple costs at least five while its meeting excess is
two; four coincident heads cost at least eight for excess three.
Since total determinant degree is at most 24, saturation excludes both
cases. Two disjoint coincident pairs at a site are also excluded:
a received value can use only one of them and would lose one excess.
Thus there are twelve different double sites and four private sites.

Let `a_ij` count the sites where precisely heads `i,j` agree. Each
triangle has exactly six roots from its three edges. The four equations
force opposite edges to have equal sizes, and each vertex has incident
sum six. Each private site therefore belongs to a different head.
After relabeling, the three opposite-edge sizes are exactly

```
(3,3,0), (3,2,1), or (2,2,2).
```

The two numerical implications are checked in Lean.

## All-triples-noncollinear census

For edge sets prescribed on the sixteen roots, subtract head zero.
A scalar coordinate of the remaining three cubic heads has twelve
coefficients. Each edge site imposes one homogeneous evaluation
equality. There are twelve constraints; a noncollinear pair of
coordinates needs at least two independent solutions.

**Profile (3,3,0).** The four disjoint cubic edge locators must lie in
one two-dimensional pencil. Two independent coordinate equations give
this necessity. The complete disjoint-triple scan finds no pencil with
four fibers. Its three-fiber pencils have precisely two orbits, also
used in the next section.

**Profile (3,2,1).** Normalize the first two heads to `(0,0)` and
`(A,0)`, where `A` is the monic cubic on a three-site edge. If `B`
is the locator of the adjacent two-site edge and `r` their singleton
coincidence, a constant invertible coordinate change puts the third
head at

```
(A(r) B(X)/B(r), (X−r) B(X)).
```

The fourth agrees with the third on its prescribed three-site edge
and with the second at a prescribed fourth site. Interpolation fixes
it. Test the remaining singleton and two-site edges. Enumerating all
nine affine/Galois orbits of the first triple gives 6,486,480 trials,
24 surviving marked records and five full orbits.

**Profile (2,2,2).** Normalize the first edge to `{0,b}` in exponent
notation, for `b∈{1,2,4,8}`. Choose the other two edges of the first
triangle disjointly. Their six equations give its two coordinate
solutions by the quadratic-locator formula used in the earlier
[triangle](sixteen-cubic-triangle.md). Choose the fourth head's two
roots against head zero and two agreement sites against head one.
Dividing by its quadratic locator leaves an affine polynomial in
each coordinate, hence determines the head. Test its two remaining
roots against head two. There are 29,874,600 trials, 60 surviving
marked records and one full orbit.

The exclusion screen uses the exact prime 65537. Any characteristic-zero
solution reduces to this screen through the displayed formulas; their
denominators are root differences. In 314 first-triangle choices the
screen's determinant coefficient vanishes. The Python replay checks
that every one is identically zero in `Z[z]/(z^8+1)`, so no noncollinear
triangle is discarded because of a small-prime accident. Positive
identities and decoder counts are checked again at the much larger
reference prime. The small screen alone proves none of those identities.

The six representatives below use decimal bit masks of root exponents,
in edge order `01,02,03,12,13,23`. Every scalar head-constraint matrix
has rank exactly ten at the reference prime.

| Edge masks | Maximum bad directions across 24 private assignments |
|---|---:|
| 5, 2056, 20480, 8224, 1280, 32896 | 22 |
| 21, 8224, 16384, 64, 32896, 5376 | 16 |
| 69, 8224, 4096, 16, 32896, 17664 | 16 |
| 259, 1028, 512, 8, 160, 6160 | 16 |
| 259, 1028, 512, 32, 136, 12304 | 18 |
| 259, 16448, 512, 2048, 8320, 4120 | 16 |

For each assignment, the program enumerates every four-site interpolant
of both received rows. Among the other sites it groups nonzero
residual pairs by projective direction. If one group plus the zero
residual core has at least eight sites, its direction is bad: four
anchors force any joint explanation to be those two interpolants,
and a nonzero residual contradicts it. Conversely every bad witness
contains four such anchors. This counts every decoder, not only head
sections.

## A collinear triple and a transverse fourth head

Suppose three heads are collinear over the function field and the
fourth is transverse. Write their differences as `A(S,T), B(S,T)`
with `S,T` coprime and `m=max(deg S,deg T)`. The proof of the existing
meeting-excess theorem gives the sharper bound `12−2m`. Saturation
forces `m=0`. After a constant coordinate change the first three heads
are `(0,0),(A,0),(B,0)`.

The roots of `A`, `B`, and `A−B` are three disjoint triples on the
domain. Each polynomial uses all three degree units. A common root
would spend three root units on only two units of meeting excess and
is impossible at equality. Each old head uses its six double sites
and one private site. Their union `U` has size twelve.

The fourth head `(C,D)` has `D` a cubic with three simple roots in `U`.
Every root must be used by a coincidence with an old head, again by
saturation. It agrees with the received word at those three roots and
at the four sites outside `U`. Up to rescaling and replacing `C` by
`C+λD`, which just changes the challenge coordinate, `D` is its monic
locator and `C` is the degree-at-most-two interpolant of the three
prescribed values. Thus there are no omitted continuous parameters.

There are exactly two split-pencil orbits, with root masks

```
(21,24608,32960), (69,12320,32912).
```

For each choose three different private sites from the other seven,
assign them to the three old heads, and choose the three roots of `D`
from `U`. This gives `2·7·6·5·binom(12,3)=92,400` cases.

The optimized decoder census is exhaustive. Infinity is bad because
the second received row vanishes at twelve sites, while the first is
not cubic there. All sections of `(C,D)` contribute the labels predicted
by the nine old sites off the roots of `D`. A finite decoder outside
this head has at most three hits among the four exterior sites, so it
needs at least five in `U`. Enumerate all such cubics by four-site
interpolation. The three old cubics have seven hits; every other cubic
has at most six, since it has at most three on each old core and only
three private sites can contribute single rather than double marks.
For each candidate, count the exterior sites predicting each label.
The maximum is **22**. Every 4,096th case, starting with the first,
is independently compared with the unrestricted four-anchor algorithm.

## Rank transfer with inversion

Here is the uniform transfer used for the positive classifications and
counts. Consider any graph whose vertices carry cubic polynomials and
whose edges impose equality at a specified sixteenth root. Fix one
vertex to zero. A row of its coefficient matrix has at most eight
nonzero entries, each a signed root of unity. For a nonzero square minor
`D` of order `r≤20`, Hadamard's inequality at each of the eight complex
embeddings gives

```
0 < |Norm(D)| ≤ (sqrt(8))^(8r) = 2^(12r) ≤ 2^240.
```

Reversing all four coefficients at every vertex carries solutions on
`x` to solutions on `x^−1`: explicitly
`x³ rev(f)(x^−1)=f(x)`. This is an invertible linear map, with no
assumption that a polynomial has exact degree three.
[`solutionEquiv` and `finrank_solutions_inverse`](../../../ArkLib/Research/ProximityGap/Frontier/CubicGraphInversion.lean)
prove this for arbitrary graphs and arbitrary nonzero evaluation points.

If rank dropped after reduction in characteristic `p`, it would also
drop at the inverse primitive root and at every Frobenius conjugate.
Thus a nonzero maximal minor vanishes at at least
`b=|⟨p,−1⟩ mod 16|` different primitive roots modulo `p`. Multiplication
by this minor on the integral power basis has nullity at least `b`
modulo `p`. Smith normal form gives `p^b | Norm(D)`. The strict bound
`p^b>2^240` excludes this. Rank cannot increase on reduction because
identically zero minors remain zero. As `b≥2`, `p>2^120` suffices.

Why twenty columns suffice: the three head differences use twelve
coefficients. Adjoining one decoded cubic on an eight-set uses four
more. Its solution space projects injectively to the two-dimensional
head space because four sites determine the decoder. A one-dimensional
projection is one bad projective label; dimension two is joint, and
dimension zero gives none. To compare the labels of two eight-sets,
adjoin both decoded cubics, for twenty coefficients altogether. Their
joint solution space determines whether the two one-dimensional
projections agree. All rows are still graph interpolation equations.
Thus rank preservation transfers both existence and equality of every
bad direction. The same reasoning applies to the collinear-triple
cases. It is stronger than transferring a single finite-field count by
sampling.

The reference prime `P=2^128−159` satisfies the strict guard. Its
primality certificate is replayed from the existing cubic-census code.
The first table pattern with the private sites assigned in increasing
order to heads `0,1,2,3` has exactly 22 directions. A separate Python
bigint implementation verifies all 12,870 eight-subsets for this
witness. Rank transfer proves attainment as well as the upper bound in
every field satisfying the guard. An unused point of the projective
challenge line can be chosen as infinity, making all 22 challenges
finite.

## Reproduction and limits

```sh
python3 scripts/probes/probe_sixteen_rich_quartets.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/CubicGraphInversion.lean
```

The Python driver compiles both new C++ programs with assertions,
`-Wall -Wextra -Werror`, and undefined-behavior sanitization. It verifies
the screen's orbit coverage and integral degeneracies, the reference
prime, the arithmetic transfer inequality, all 92,544 complete
assignments, and the independent attaining witness. A full replay took
46 seconds with peak memory below 280 MiB. Each of the six Lean axiom
audits reports only `propext`, `Classical.choice`, and `Quot.sound`.

The [varying collinear direction](sixteen-collinear-quadratics.md)
has a separate classification. A constant direction and the extraction of
rich heads from an arbitrary large family both require further work.
