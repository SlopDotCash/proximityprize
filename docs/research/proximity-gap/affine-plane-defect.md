# Intersecting three-site lines and the four-agreement MCA bound on 32 sites

For every injective 32-site evaluation domain over a finite field of **odd characteristic** and size
`q > 12,298,320`, dimension two and every positive interleaving width,
write `B = floor(q / 2^128)`. If

    1413 <= B <= 4959,

then the **last good integer error count is 28 and the first bad count
is 29**. The good real radii in `[0,1]` are exactly `0 <= delta < 29/32`.
This includes every smooth 32-site coset over every field in this budget
interval. The budget itself makes the displayed field-size condition automatic.

On the same codes and budgets, the **list-decoding last good count is 30
and first bad count is 31**, so its good real radii are exactly
`0 <= delta < 31/32`. Thus both operational thresholds are explicit.

The new portion is **1413 through 1633**, 221 budgets. The
[shared-circuit table](shared-circuit-price.md) started this interval at
1634. The refined upper bound needs odd characteristic, which is automatic
for a smooth 32-site domain. A separate bound of **1419** holds in every
characteristic, giving budgets 1419 through 4959 on arbitrary injective
domains, even in characteristic two. The lower construction only requires
the displayed field size. No prime-field restriction is imposed.

The key result is a new elementary bound of **1413 noncollinear planes
with at least four hits among 32 points**. It treats all sizes of joint
cores and all mixtures of supports. The incidence summation is checked in Lean. The geometric
estimates, construction and operational application are written proofs
with exact finite controls. The seven-agreement case and both billion-site
benchmarks remain open. The four-agreement numerator may be below 1413.

## Planes, full lines, and the exceptional four-hit planes

For scalar received rows represent site `x` by `P_x = (x,u(x),v(x))`.
An affine decoder at finite label `z` gives the plane

    u + z v = a + b x.

For each bad label choose one decoder and use its **full** hit set.
The set is noncollinear: a line through two sites, whose x coordinates
differ, interpolates both rows by affine polynomials; if all hits lay
on that line they would have a joint explanation. Two distinct chosen
planes cannot share a noncollinear triple. Counting all noncollinear
four-rich geometric planes only enlarges the desired count.

A *full line* contains every received site on its geometric line.
Let `L` be the number of full lines containing exactly three sites.
Distinct such lines meet in at most one site, and their pairs of sites
are disjoint, so `0 <= L <= floor(496/3) = 165`.

Let `T` be the number of noncollinear triples. Every collinear triple
has a unique full line. Consequently

    T = 4960 - sum_K binomial(|K|,3) <= 4960 - L.          (1)

Call a plane exceptional when it has **exactly four full hits**, three
of which lie on one line. The line then has exactly three sites in the
whole configuration and is unique. Write `R` for the number of these
planes among the selected planes.

An exceptional plane contains three noncollinear triples. Every other
selected plane contains at least four. For four hits this follows by
excluding a collinear triple. For five or more hits, take a noncollinear
four-subset. If it has only three noncollinear triples, it consists of
three collinear points and an off-line point. A fifth point makes at
least one further noncollinear triple: it cannot be collinear with the
off-line point and each of two different points of the line. Thus, with
`M` selected planes,

    4 M <= T + R.                                        (2)

This argument retains full supports. Truncating a plane with five or
more hits to four would invalidate the exceptional-plane accounting.

## Intersections collapse directions modulo a core

Fix a full three-site line `K`. The other 29 points partition by the
geometric planes they span with `K`. This is precisely the classification
of directions after quotienting by the core line. Write `s_P` for the
number of outside points in such a plane. Then

    sum_P s_P = 29.

A four-hit plane through `K` has `s_P = 1`. Let `r_K` count selected
such planes. Let `d_K` count the other full three-site lines meeting
`K` at a received site.

Each neighboring line belongs to one of these planes and uses two
outside points. Within a fixed plane, at any of the three points of
`K`, these outside pairs form a matching: two different lines through
that point cannot share another point. If `h_P` counts neighbors in
that plane, therefore

    2 h_P <= 3 s_P.

Moreover `h_P = 0` whenever `s_P = 1`. Summing only planes with at
least two outside points gives

    2 d_K <= 3 sum_(s_P >= 2) s_P <= 3(29-r_K).

This includes planes that were not selected as MCA witnesses. Ignoring
them would lose the forced collapse of available scalar directions.
Thus

    3 r_K + 2 d_K <= 87.                                 (3)

Form the intersection graph on the `L` full three-site lines, where
intersection means a shared received site. If it has `E` edges,
uniqueness of the exceptional line and the degree sum give

    3 R + 4 E <= 87 L.                                   (4)

Projective intersections away from the received sites create additional
collapses, which this proof safely ignores. Large full lines are also
allowed throughout: they decrease `T` in (1), and are never falsely
counted as exceptional three-site lines.

## A first integer bound

Let `a_x` count full three-site lines through site `x`. Then

    sum_x a_x = 3L,       E = sum_x binomial(a_x,2).

The second identity holds because two different lines have at most one
common site. The minimum of this convex sum, even allowing every
nonnegative integer degree sequence, is achieved by balanced degrees.
For `3L = 32a + b`, `0 <= b < 32`, put

    E_min(L) = (32-b) binomial(a,2) + b binomial(a+1,2).

Moving one unit from a degree at least two above another decreases the
sum strictly, proving this minimum without a realizability assumption.
Equations (1), (2), and (4) now give

    M <= floor((4960 - L + floor((87L-4E_min(L))/3))/4).    (5)

The verifier exhausts all **166** integers `0 <= L <= 165`. The maximum
of (5) is **1538**, attained in this permissive optimization at exactly
`74 <= L <= 86`. No arrangement of those degrees or line populations
is assumed realizable. This is an upper certificate, not an extremal
classification.

A useful check before integer rounding is Cauchy--Schwarz:
`E >= (9L^2/32-3L)/2`. It gives

    4M <= 4960 + 30L - 3L^2/16 <= 6160,

or `M <= 1540`. Keeping the actual integer site degrees saves two more.

## Charging the forced planes as well

The same core intersections that consume directions also force planes
with surplus noncollinear triples. For a geometric plane `P`, let `T_P`
be the number of noncollinear triples in its full hit set, and let `E_P`
count intersecting pairs of full three-site lines in that plane. Every
edge of the global line graph belongs to exactly one such plane, so
`sum_P E_P = E`.

For **odd characteristic**, every full plane with at least five sites obeys

    27 (T_P - 4) >= 34 E_P.                              (6)

Here is a complete elementary verification of the local statement. It
uses no realizability assumption in its finite arithmetic checks.

First, `4 E_P <= 3 T_P`: two intersecting three-site lines give four
noncollinear triples containing their intersection. A noncollinear
triple can be counted in this way at each of its three vertices, at
most once per vertex. Thus (6) holds immediately when `E_P >= 54`.

A noncollinear set of `x` sites always has at least `binomial(x-1,2)`
noncollinear triples. One elementary induction proves this. If deleting
one point leaves a line, all triples using the deleted point and a pair
on the line qualify. Otherwise every one-point deletion is noncollinear;
summing its inductive lower bound counts each triple `x-3` times and
is at least as strong. Hence (6) also holds when `x >= 14` and `E_P <= 53`.

Only `5 <= x <= 13` remains. If all full lines have at most three
sites, write `l` for the number of three-site lines and
`m=floor((x-1)/2)`. Then

    T_P = binomial(x,3)-l,
    l <= floor(x*m/3),
    E_P <= min(binomial(l,2), floor(3*l*(m-1)/2)).

The first bound on `l` uses the at-most-`m` three-site lines through
each point. The edge bound follows either by counting line pairs or
by summing `binomial(d,2) <= d(m-1)/2` over point degrees. At `x=5`,
three three-site lines would have union at least six, so `l<=2`.
At `x=7`, odd characteristic gives `l<=6`, as proved just below.
The worst permitted entries are exactly the following; the last two
columns satisfy `27(T_P-4) >= 34E_P` in every row.

| x | upper l | lower T_P | upper E_P |
|---:|---:|---:|---:|
| 5 | 2 | 8 | 1 |
| 6 | 4 | 16 | 6 |
| 7 | 6 | 29 | 15 |
| 8 | 8 | 48 | 24 |
| 9 | 12 | 72 | 54 |
| 10 | 13 | 107 | 58 |
| 11 | 18 | 147 | 108 |
| 12 | 20 | 200 | 120 |
| 13 | 26 | 260 | 195 |

For completeness, seven three-site lines on seven points use every
pair once. Label their incidence as `ABD, ACE, BCF, DEF, AFG, BEG, CDG`,
starting with a noncollinear triple `A,B,C`. In projective coordinates
put `A=(1,0,0), B=(0,1,0), C=(0,0,1)` and, by rescaling coordinates,
`D=(1,1,0), E=(1,0,1)`. Write `F=(0,1,c)`. The lines through `G`
force `c=1`; the determinant of `D,E,F` is then `-2`. Thus this Fano
configuration requires characteristic two.

Now suppose a largest full line has `D>=4` sites, and put `r=x-D` and
`D'=min(D,r+1)`. Every other full line has at most one point on this
line, hence size at most `D'`. Its collinear triples cost at most `D'/3`
times the number of pairs it uses outside the large line. Those outside
pairs cannot be reused. Consequently

    T_P >= binomial(x,3) - binomial(D,3)
           - floor(D' * binomial(r,2) / 3).

At a point on the large line, each full three-site line uses two
outside points, so its degree is at most `floor(r/2)`. At an outside
point, every full three-site line uses another outside point, so its
degree is at most `min(floor((x-1)/2),r-1)`. Therefore

    E_P <= D binomial(floor(r/2),2)
           + r binomial(min(floor((x-1)/2),r-1),2).

The certificate checks (6) on **all 45 pairs**
`5<=x<=13, 4<=D<x` using exactly these two displayed bounds. This
exhausts the large-core cases in the local lemma, including mixed
supports and lines meeting the chosen core at different anchors.

The coefficient `34/27` is sharp for this local inequality: the nine
points of the affine plane over `F_3` have twelve full three-site lines,
`T_P=72`, `E_P=54`, and equality in (6). In characteristic two the
seven-point Fano plane has `T_P=28`, `E_P=21` and violates (6). Replacing
`34/27` by **8/7** gives a valid statement in every characteristic: in
the finite table only the seven-point entry changes, to `l=7,T_P=28,E_P=21`,
which gives equality for `8/7`. All other cases already obey the stronger
constant. Both configurations are explicit exact controls in the checker.

## The improved integer bound

Every intersecting pair of full three-site lines lies in a plane with
at least five sites. Its contribution can therefore be charged by (6).
Four-hit exceptional planes still cost three triples, and ordinary
four-hit planes cost four. Unselected planes cause no problem: their
triple counts also dominate `34E_P/27`. Thus the strengthened version of
(2) is

    4 M <= T + R - 34 E/27.                              (7)

Combining (1), (4), and the balanced-degree bound gives

    M <= floor((27*(4960-L+floor((87L-4E_min(L))/3))
                -34 E_min(L))/108).                     (8)

The exact maximum over `0<=L<=165` is **1413**, with equality in this
permissive arithmetic test at exactly `L=42,43,44`. The every-characteristic
constant `8/7` instead gives **1419**. Neither number asserts a realizable
extremal arrangement or equality for the MCA numerator.

### A short Lean proof of the global arithmetic

[AffinePlaneDefect.lean](../../../ArkLib/Research/ProximityGap/Frontier/AffinePlaneDefect.lean)
sums the local prices over the full three-site lines and over **all**
noncollinear planes with at least four hits. For each plane the indicator
of being exceptional is one exactly when it has four hits including
a collinear triple. Every intersecting pair contributes to one of the
planes, so no edge term is lost. In the formal statement the per-plane
price is written as `4b + a E_P <= b(T_P + exceptional_P)`.

In place of the full degree optimization, the proof uses the two inequalities
`binomial(d,2) >= 3d-6` and `binomial(d,2) >= 4d-10`. Summing over sites gives
`E >= 9L-192` and `E >= 12L-320`. The first suffices when `L <= 42`,
the second when `L >= 43`. This recovers both upper bounds without a search.
The Lean hypotheses record the incidence identities and the geometric
inequalities proved above.

## Exact failure at the adjacent step

For every triple `S={i,j,k}` of distinct evaluation sites let `ell_S`
be its affine-interpolation obstruction, for example

    ell_S(w) = (x_j-x_i)(w_k-w_i) - (x_k-x_i)(w_j-w_i).

All three coefficients are nonzero, so different triples give
nonproportional linear functionals. There are `N = 4960` of them.
First choose `v` with all `ell_S(v)` nonzero. A union of `N` proper
hyperplanes cannot exhaust the row space if `q > N`. With this `v`
fixed, choose `u` avoiding the `binomial(N,2)` proper hyperplanes

    ell_S(u) ell_T(v) - ell_T(u) ell_S(v) = 0.

They are proper by nonproportionality. Thus `q > binomial(N,2) =
12,298,320` suffices. The scalars

    z_S = -ell_S(u)/ell_S(v)

are all finite and distinct. The fold fits an affine polynomial on
`S`, while `v` does not. Consequently **each of the 4960 triples is a
literal nonjoint MCA witness at three agreements**, for one fixed pair
of received rows. This is a field-uniform existence proof, not an
inference from a small-field sample.

Conversely every nonjoint witness contains a detecting triple, and each
detecting triple pins at most one label. The all-radius circuit cap is
4960. At three agreements the worst-case numerator is therefore exactly
4960 under the same field-size hypothesis.

At 28 errors every received pair has at most 1413 bad labels in odd
characteristic (and at most 1419 in arbitrary characteristic). At 29
errors one pair has 4960. Monotonicity gives safety at all earlier
integer counts. Hamming-step constancy gives the stated strict real
interval, with the endpoint `29/32` itself failing.

## The list endpoint on the same budget interval

Two agreement sites determine an affine word uniquely, including for
vector alphabets. Every list at two or more agreements therefore has
at most `binomial(32,2) = 496` members, below every budget in the stated
interval. At one agreement, fix any site and take every affine word
through the received value there. There are `q^w >= q > B` such words
at positive width `w`. Thus list decoding first fails at **31 errors**,
and is good at exactly the real radii below `31/32`. This does not rely
on an MCA-to-list implication.

## Width, checks, and proof limits

The upper bound also holds at every positive finite interleaving width
when `q > 4960`. For each selected bad label, choose a three-site vector
interpolation obstruction that is nonzero for the direction row. The
fold relation holds in every component. There are at most 4960 labels,
by the same detecting-triple argument. A linear functional on the output
alphabet can avoid all these nonzero obstruction vectors, since the
union of fewer than `q` proper hyperplanes cannot cover its dual space.
Projection retains every selected bad label and its nonjointness in
one scalar instance. Apply the scalar upper theorem. Repeating a scalar
construction in every component supplies the lower bound. This proves
the width assertion directly in the field-size range used here.

To reproduce the finite checks, run the following commands.

```sh
python3 -B scripts/probes/probe_affine_plane_defect.py
python3 -O -B scripts/probes/probe_affine_plane_defect.py
```

The self-contained checker uses only Python's standard library and
explicit exceptions, so optimized Python does not disable its checks.
It verifies all integer populations, the balancing identity, local
matching capacities, nine maximum-three states and 45 large-core states.
It also checks the characteristic-two Fano negative control and the
characteristic-three equality control for the local surplus bound. Independently it reconstructs every full line and
every noncollinear plane on seven 32-site configurations: generic data,
mixed cores of sizes two through six, ten disjoint three-cores, four
eight-cores, a mixed large-core arrangement, six cores sharing one
anchor, and a planar grid. It checks (1)--(4) and the exterior-plane
partition directly, including unselected planes and mixed supports.
Finally it constructs and independently interpolates all **4960**
nonjoint triple witnesses on `mu_32` in `F_998244353`, with deterministic
seed `2026121708`. The bounded search succeeds on its first attempt. The [five-agreement
companion proof](affine-four-core-defect.md) adds three explicit primes,
including a budget-1413 example, and further geometric controls.

The geometric argument and hyperplane-avoidance proof establish the
uniform assertions. The finite controls are regression checks, not a
claim of production closure. The earlier seven-agreement maximum remains
unresolved, including configurations with multiple joint triples and
large cores.
