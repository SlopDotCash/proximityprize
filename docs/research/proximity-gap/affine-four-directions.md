# Four rich directions exclude thirteen four-lines on fourteen sites

This gives the geometric and incidence lemmas for the
[fourteen-site case](affine-direction-prices.md). The affine obstruction
and the count of high sites are kernel-checked. The graph and Reed–Solomon
applications below are also proved in Lean, including the coordinate change.

## Statement and full written proof

Let P be fourteen distinct sites in the projective plane over a field F
with 2 and 3 nonzero. A full four-line means a projective line whose
intersection with P has **exactly four** sites. Then there are at most
**twelve** full four-lines. Larger full lines are allowed; no maximum-line
size assumption is needed.

Suppose there are b >= 13 full four-lines. A site lies on at most four:
the other sites on its incident four-lines are disjoint triples, so
3d <= 13. Let h be the number of degree-four sites. Since
4b = sum d <= 4h+3(14-h), we have h >= 10. At most four sites are low,
and the total number of four-lines touching a low site is at most twelve.
There is consequently a full four-line K all of whose sites have degree
four. This entire counting step is formalized in
`FourLineHighSites.exists_all_high_line`, for an arbitrary finite linear
incidence structure with fourteen sites and four-element blocks.

Send K to the line at infinity. Choose any two of its four sites as the
horizontal and vertical directions. This can always be done: choose nonzero
homogeneous representatives u,v of these two distinct points and choose
w outside K. The three vectors form a basis of F^3. Coordinates in this
basis send K to Z=0 and the selected two points to [1:0:0], [0:1:0].
The ten other sites have Z != 0, so dividing their first two coordinates
by Z gives ten distinct affine pairs. The remaining two sites on K are
[m:1:0], [n:1:0] with m,n nonzero and distinct.

Each of the four sites on K has precisely three other full four-lines.
Each such line contains its point on K and three affine sites. Lines of
the same direction are disjoint off K. Thus for each of the four
projections y, x, x-my, x-ny there are three distinct fibers containing
three sites each. They cover nine of the ten affine sites and leave one
site, so the full projection image has at most four values.

For the x and y projections let X and Y be their respective triples of
rich values. The two nine-site unions overlap in at least eight sites,
all in X x Y. A 3-by-3 grid missing at most one cell has at least two
complete rows: there are y != z such that X x {y,z} is contained in the
site set.

Project these rows by x-my. The two translated triples X-my and X-mz
have union size at most four, so their intersection has size at least
two. Hence m(y-z) is realized by at least two distinct ordered pairs
of X. The same holds for n(y-z).

**Triple difference lemma.** In characteristic different from two, all
nonzero repeated ordered differences of a three-element set are equal or
opposite. Indeed two different ordered pairs of the same nonzero
difference share an endpoint and form a three-term arithmetic progression;
they cannot be reverse pairs because 2 != 0. In {a,a+d,a+2d}, the only
nonzero repeated differences are d and -d. This last statement also
holds in characteristic three. Every case of this argument is checked
by `repeated_differences_equal_or_neg`; no ordering of the field is used.

Cancel y-z. Since m != n, it follows that n=-m.
Now shear coordinates by x'=x-my, y'=y. The horizontal class and the
former m class are the two coordinate directions. The old vertical class
has intercept x'+my = x'-(-m)y, and the old n class has intercept
x'-(n-m)y. Apply the **same complete-row extraction anew** to these
coordinate directions; the original rows need not stay complete.
The two remaining slopes -m and n-m are nonzero and distinct, so they
must be opposite. Thus n-m=m, whereas n=-m. Therefore 3m=0, a
contradiction.

## What Lean proves

`ArkLib/Research/ProximityGap/Frontier/AffineFourDirections.lean` proves
`no_four_triple_classes` over an arbitrary field with explicit 2 != 0
and 3 != 0. Its input is any finite set S of at most ten distinct pairs
and four directions y, x, x-my, x-ny, with m,n nonzero and distinct.
For each direction, the only geometric assumption is that three distinct
fibers have size at least three. Both the image-size bound and the full-row
extraction are proved. The final shear, its injectivity, and the renewed
row extraction are also proved.

This is slightly stronger than the immediate application: S need not
have exactly ten sites, and the three rich fibers need not be required
in advance to have size exactly three. The local repeated-difference
lemma needs only the characteristic-two exclusion.

`ArkLib/Research/ProximityGap/Frontier/FourLineHighSites.lean` proves
`exists_all_high_line`: a family of at least thirteen four-element blocks
on fourteen sites, with at most one block through each distinct pair,
has a block whose four sites all have block-degree four. The degree cap
and flag double-counting are proved rather than assumed.

Both files print axiom checks. Their target theorems use only
`propext`, `Classical.choice`, and `Quot.sound`. The unrestricted projective-plane statement uses the
written choice of a basis. The code application has its own complete
coordinate proof as follows.

## A kernel proof directly for arbitrary received pairs

[FourteenGraphLines.lean](../../../ArkLib/Research/ProximityGap/Frontier/FourteenGraphLines.lean)
proves `ProximityGap.FourteenCoreBound.at_most_twelve_cores`. Take any
injective evaluation map $D$ and arbitrary received rows $u,v$. On any
fourteen sites, at most twelve distinct four-site full simultaneous
agreement sets of pairs of affine codewords are supported. The sets are
the repository's `AffineCoreExclusion.IsCore` sets. No coplanarity
hypothesis or field size beyond the characteristic exclusions is needed.

Over the rational function field $F(T)$ replace the two values at each
site by $Y_i=u_i+T v_i$. For two affine messages $a,b$, the equality
$Y_i=a(D_i)+T b(D_i)$ is equivalent to both original equalities, by
comparing the coefficients of $1,T$. Every selected core is therefore
a full line of the scalar graph, also when restricted to the fourteen
sites. The extension preserves distinct abscissas and the nonvanishing
of two and three.

For the high line $K$ write $H_i=Y_i-(A D_i+B)$. Choose two sites $p,q$
of $K$. Off $K$ the map

    i ↦ ((D_i-D_p)/H_i, (D_i-D_q)/H_i)

is injective. Subtracting its two coordinates recovers a fixed nonzero
multiple of $1/H_i$. The other two sites $r$ of $K$ give distinct
nonzero slopes $m_r=(D_r-D_p)/(D_r-D_q)$. The projection $x-m_r y$ equals
$(1-m_r)(D_i-D_r)/H_i$. Each other selected line through $r$ is given by
$H_i=c(D_i-D_r)$ for a nonzero $c$. Thus it cuts out a whole fiber
off $K$. The same argument with scale one works at $p$ and $q$. The Lean
proof counts the three different fibers in each direction and applies
`no_four_triple_classes` directly.

## Independent exact checks and necessary characteristic assumptions

The standard-library verifier
`scripts/probes/probe_affine_four_directions.py` checks:

* All 42,837 three-element subsets over the listed primes from 3 through
  43 satisfy the repeated-difference conclusion.
* All ten 3-by-3 grids with at least eight cells have two complete rows.
* Every degree-count profile on fourteen sites with degrees at most four
  and incidence at least 52 has at least ten high sites and low incidence
  at most twelve.
* In characteristic two, PG(2,4) minus its PG(2,2) subplane has fourteen
  sites and **fourteen** full four-lines, each site of degree four.
* In characteristic three, take the thirteen sites of PG(2,3) inside
  PG(2,27), and add [1:t:t^2], where t^3-t+1=0. Its coordinates are
  linearly independent over F3, so it lies on no subplane line. The
  fourteen sites have **thirteen** full four-lines. The verifier checks
  every projective line over F27, including fullness.

The finite-field examples establish that neither characteristic
hypothesis may simply be discarded. They are not production-field probes
or evidence of an improved operational threshold.

## The affine ten-site cutoff is sharp

An exact additional kernel theorem, `eleven_sites_sharp`, gives eleven
points over F5 with three rich triples in each of the four directions
y, x, x-2y, x-3y:

```
(0,0) (0,3) (0,4) (1,0) (1,2) (1,4)
(2,1) (3,0) (3,3) (3,4) (4,3)
```

The three rich values are respectively {0,3,4}, {0,1,3}, {0,2,3},
and {0,1,4}. The proof uses ordinary kernel `decide` with explicit
three-value witnesses, not native evaluation. The Python verifier checks
this configuration independently. Thus `no_four_triple_classes` cannot
be extended from ten to eleven uniformly over the same class of fields.
This is a sharpness example for the affine lemma, not a statement about
the prize fields or a sharp projective fourteen-site construction.

## Reproduction and scope

Run these commands from the repository root.

```
scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.FourteenGraphLines
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FourPointDifferences.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FourLineHighSites.lean
python3 scripts/probes/probe_affine_four_directions.py
```

## Related sixteen-site lemma

The [unique difference theorem](../../../ArkLib/Research/ProximityGap/Frontier/FourPointDifferences.lean)
handles the four-element abscissa sets that arise on sixteen sites.
In characteristic zero or greater than seven, some nonzero directed
difference has exactly one ordered representation. The proof normalizes
the set to $0,1,x,y$ by a translation and scaling. Assuming every difference
repeats gives a finite set of choices for the second ordered pair in each
case. Linear combinations of the resulting equalities force a collision
among the four points or the vanishing of a positive integer at most eight.
The final theorem uses the field characteristic directly. This discharges
the difference lemma used in the [sixteen-site argument](affine-direction-prices.md).
