# Two tight local planes are excluded on the smooth order-32 grid

Two near-equality cases in the [line-pencil argument](affine-line-pencils.md)
can be removed. The ten-site case uses the evaluation grid only in
characteristic five. The nine-site case follows just from incidence.

## Results

**Ten sites, unconditional smooth-grid exclusion.** Let a field contain a
multiplicative coset of order 32. Ten distinct sites in a projective plane,
with no four collinear, cannot have thirteen collinear triples if a quotient
of two linear forms, finite at every site, maps them injectively into that
coset. In particular, a full ten-site received plane on the smooth grid,
whose largest full line has size three, has at most **twelve** full triples.
This holds in every eligible finite characteristic and in characteristic
zero. There is no field-size or budget qualification.

**Nine sites, unconditional geometric exclusion.** No nine distinct planar
sites, with no four collinear, have exactly ten triples of degrees
`(2,3,3,3,3,4,4,4,4)`, over any field and on any grid. The unique abstract
incidence type contains eight Hesse sites. Its ninth point is then forced
to complete two additional triples, contradicting the ten-triple count.
The proof works without a norm bound or a budget sieve.

The evidence is a written coordinate proof plus a self-contained exact
standard-library [verifier](../../../scripts/probes/probe_tight_planes.py).
The finite classifications and the characteristic-five projection census
are verified by exact enumeration. The companion
[Lean module](../../../ArkLib/Research/ProximityGap/Frontier/TightPlaneArithmetic.lean)
checks the coordinate obstructions, Hesse completion, and the uniqueness of
projection coefficients. It does not formalize the classifications or census.

## Pair complements make the classification small

A pair occurs in at most one triple. If `d_i` triples contain site `i`, its
degree in the graph of pairs unused by triples is `n-1-2d_i`.

At ten sites, no four collinear gives `d_i <= 4`. Thirteen triples force
`sum d_i=39`, hence degrees `(3,4,4,4,4,4,4,4,4,4)`. The unused graph has
degrees `(3,1,1,1,1,1,1,1,1,1)`, forming a three-edge star and three disjoint edges.
Normalize its edge set to

```
01 02 03 45 67 89.
```

At nine sites, the specified profile leaves degrees `(4,2,2,2,2,0,0,0,0)`.
The five nonisolated vertices must form two triangles sharing their center.
Normalize the unused edges to

```
01 02 03 04 12 34.
```

The verifier enumerates every triangle decomposition of the complement,
choosing an uncovered pair and branching over every available third site.
Every decomposition appears exactly once because its triangle
covering that pair is forced. It then takes orbits under every permutation
preserving the unused graph. There are no realizability assumptions in this
step.

| Sites | Labelled decompositions for fixed unused graph | Graph automorphisms | Orbit sizes |
|---|---:|---:|---|
| 9 | 24 | 192 | 24 |
| 10 | 144 | 288 | 48, 96 |

Here are the representatives. Each group of three digits denotes a triple.

```
N: 056 078 135 147 168 238 246 257 367 458
A: 046 058 079 123 147 159 168 248 257 269 349 356 378
B: 046 058 079 124 137 159 168 238 257 269 349 356 478
```

## Type A forces characteristic two

Normalize the projective frame `P1,P2,P5,P6` to

```
P1=(1,0,0), P2=(0,1,0), P5=(0,0,1), P6=(1,1,1).
```

It is a frame because none of its triples is in the complete incidence list.
The incidences successively force

```
P3=(1,1,0),       P9=(1,0,1),
P4=(1-t,-t,1),   P7=(0,-t,1),    P8=(1-t,1,1).
```

Here `P4` is on `P3 P9`. Its last coordinate can be normalized to one because
`P4 != P3`, and `t != 0` because `P4 != P9`. The formula for `P7` uses lines
147 and 257. The formula for `P8` uses 168 and 248. The remaining line 378 has
determinant `-2t`, so characteristic two is necessary. A field containing
an element of order 32 never has characteristic two.

Only nine of the ten points were needed for this contradiction.

## Type B has a single exceptional realization in characteristic five

Normalize `P1,P2,P7,P8` to the same four frame coordinates. The lines give

```
P1=(1,0,0),       P2=(0,1,0),    P7=(0,0,1), P8=(1,1,1),
P3=(1,0,1),       P4=(1,1,0),
P5=(0,1,t),       P6=(1-t,1,1),  P9=(t-t^2,1,t),
P0=(1-t^2,1+t-t^2,1).
```

All normalizations are forced without dividing by a parameter. In detail,
`P5` lies on 257, and its second coordinate is nonzero because `P5 != P7`.
Its parameter is nonzero because `P5 != P2`. Point `P6` is the intersection
of 168 and 356. Point `P9` is the intersection of 159 and 269. Point `P0` is the
intersection of 046 and 058. Each displayed intersection vector is nonzero
(the respective fixed coordinate is one).

The unused incidences 349 and 079 require

```
h=t^2+1=0,
f=1-t-t^2+2t^3-t^4=0.
```

The integral identities

```
f=(2t-t^2)h + 1-3t,
9h-(3t-1)(3t+1)=10
```

force `3t=1` and `10=0`. Outside characteristic two, this means characteristic
five and `t=2`. In characteristic two the forced `t=1` makes `P5=P6`, so type
B is in fact realizable only in characteristic five.

The complete exceptional realization, in label order `0,...,9`, is

```
(2,4,1), (1,0,0), (0,1,0), (1,0,1), (1,1,0),
(0,1,2), (4,1,1), (0,0,1), (1,1,1), (3,1,2).
```

The verifier checks all 120 triple determinants and projective distinctness.
Exactly the thirteen triples of B occur, and no four sites are collinear.
Thus the characteristic-five exception cannot simply be dropped on arbitrary
grids. Every realization of B over any characteristic-five extension is
projectively equivalent to this one over the prime field.

## Exhaust the exceptional projection in the exact root field

Let `K=F_5[z]/(z^8-2)`. The verifier proves this quotient is a field.
Multiplication by `z+z^2` cycles
through all 390624 nonzero residues and returns to one. Thus every nonzero
residue is a unit. Also `z^16=-1`, so `z` has exact order 32. Since
`ord_32(5)=8`, every characteristic-five field containing an order-32 subgroup
contains this field, and its subgroup is exactly the powers of such a `z`.
A coset may first be rescaled to that subgroup.

Write a projection as numerator/denominator linear forms. Scale its output
so `P1` maps to 1, and its denominator so its value at `P1` is 1. Set

```
x(P2)=b, x(P7)=c, x(P4)=d, x(P3)=e.
```

The five values `1,b,c,d,e` are distinct roots. Since `P4=P1+P2` and
`P3=P1+P7`, the forms are uniquely forced to

```
denominator=(1,g,h), numerator=(1,gb,hc),
g=(1-d)/(d-b), h=(1-e)/(e-c).
```

In particular their coefficients belong to `K`, even if the original
configuration and projection live in a larger field. This prevents an
extension-field escape from the finite enumeration.

Try every `31*30*29*28 = 755160` ordered frame assignment. For a source point
`(r,s,t)` the image is `(r+sgb+thc)/(r+sg+th)`. Reject zero denominators,
values outside the subgroup, and repetitions. The exact numbers surviving
successive tests appear in the table.

| Extra source site tested | Survivors |
|---|---:|
| No extra site | 755160 |
| 8 | 35280 |
| 5 | 112 |
| 6 | 28 |
| 0 | 0 |
| 9 | 0 |

The test uses generated field logarithms only as an exact representation.
All operations come from the stated quotient ring. Every defining frame
ratio is independently checked using polynomial multiplication. A positive
control projects the eight sites `[1,2,7,4,3,8,5,6]` to powers of `z` with
exponents `[0,1,12,22,6,11,17,27]`. Adding site 0 is impossible for every frame.
Therefore type B has no injective order-32 projection in any extension of
characteristic five. Together with type A's exclusion, this proves the
unconditional ten-site smooth-grid statement.

## The nine-site profile forces two extra triples

Delete site 0 from N. The remaining eight triples are isomorphic to

```
012 036 047 138 146 237 248 678,
```

namely the Hesse incidence list in
[four-hit-hesse-exclusion.md](four-hit-hesse-exclusion.md) with point 5 deleted.
An explicit map from Hesse labels to N labels is

```
0->1, 1->3, 2->5, 3->8, 4->7, 5->0, 6->6, 7->4, 8->2.
```

Here the map also names the ninth point. Hesse point 5 is N point 0. The two
N triples containing that point, 056 and 078, become Hesse triples 256 and
345. We prove that they force Hesse triples 058 and 157, which would be N
triples **012 and 034**, absent from its complete incidence list.

Use Hesse labels for the coordinate calculation. Normalize

```
P0=(1,0,0), P1=(0,1,0), P6=(0,0,1),
P3=(1,0,1), P4=(0,1,1),
P7=(s,1,1), P8=(1,t,1), P2=(a,b,0).
```

All these normalizations are justified by the indicated incidences and
point distinctness. Both `a,b` are nonzero. The lines 237, 248, 678 give

```
a=(s-1)b, b=(t-1)a, st=1.
```

Substitution and cancellation of nonzero `a` give `s+t=1`. Consequently
`ta=sb`, so rescale `P2` to `(s,t,0)`. Explicitly, `b` and `t` are nonzero
and the rescaling factor is `t/b`. In particular `s^2-s+1=0`, as in the
existing Hesse argument, but its cyclotomic consequence is not needed.

The intersection of `P2 P6` with `P3 P4` is now uniquely

```
P5=(s,t,1),
```

because the latter line has equation `x+y=z` and `s+t=1`. It lies on both
`P0 P8` and `P1 P7`. The respective line equations are `y=t z` and `x=s z`.
Thus both missing triples are forced, in every characteristic. In coordinate
form, `t*x-s*y=0`, `x+y=z`, and `s+t=1` imply `x=s*z` and `y=t*z`. Lean checks
this final implication even over a commutative ring. Its theorem
`hesse_completion_from_frame` also derives the two extra incidences directly
from all five raw frame/line equations above, over an arbitrary field.

Equivalently, every faithful planar realization of the ten specified triples
extends to all twelve Hesse triples. Hence those ten triples can never be
the **full** triple inventory. The nine-site obstruction is geometric and
requires no smooth-grid arithmetic.

## Exact moment restrictions for adjacent cases

Continue to assume no four sites are collinear. Write `E=sum_i binom(d_i,2)`,
the number of pairs of full triples meeting at a site. The same completion proof gives useful restrictions for the next
local pricing calculation, without recomputing any global bound.

* For **nine sites and ten full triples**, the degree sequence must be
  `(3,3,3,3,3,3,4,4,4)`, and **E=36**. The unused graph has six edges and
  every degree is even. Decompose it into edge-disjoint simple cycles.
  It is either a six-cycle or two triangles, disjoint or sharing one vertex.
  The shared-vertex case is exactly N and is impossible. The other two cases
  have six unused degrees two and three zero, giving the claimed profile.
* **Nine sites cannot have exactly eleven full triples**, on any grid over
  any field. The unused graph has three edges and every degree even, hence
  is one triangle L. Choose a triple M through one vertex of L. It meets L
  in just that vertex, since every pair within L is unused. Removing M from
  the incidence inventory leaves a bowtie and hence type N. Its geometric
  completion forces both L and M, so L cannot be absent.
* For **ten covered sites with twelve full triples**, the degree
  sequence is either `(3,3,3,3,4,4,4,4,4,4)` or
  `(2,3,3,4,4,4,4,4,4,4)`. Thus **E is 48 or 49**, in particular at most 49.
  A degree-one site would leave nine sites with eleven full triples upon
  deletion, which is impossible. If a degree-two site exists, deleting it
  leaves a nine-site ten-triple configuration whose degrees are all at least
  three. There can therefore be no second degree-two site. Now use
  `sum d_i=36` and `d_i<=4` to obtain the two stated profiles. The coverage
  hypothesis matters because an isolated tenth site added to a nine-site Hesse
  configuration has twelve triples and E=54.

The nine-site completion argument also applies to an inventory that omits
some actual triples. Its eight-point Hesse subset has unused-pair graph a
perfect matching, so no additional triple can appear on those eight points.
The coordinate frame remains valid. It is therefore legitimate to apply
it after *removing a triple from the inventory* in the eleven-triple proof.

Both moment bounds are sharp without the smooth-grid condition. Over Q,
the following first nine homogeneous points have exactly ten triples and
E=36. Adding the tenth gives exactly twelve triples and E=49.

```
(1,0,0), (0,1,0), (-1,1,-3), (0,0,1), (1,1,1),
(-1,2,-2), (1,0,2), (0,1,1), (-1,1,-1), (1,1,0).
```

The verifier checks every triple, all pair multiplicities, and both degree
sequences. These projective configurations can be put in an affine chart by
avoiding finitely many points with the line at infinity. A generic rational
linear coordinate then separates the sites. This establishes sharpness for arbitrary
injective grids. The order-32 grid imposes a further constraint.

## Application boundary and reproduction

For the scalar dimension-two four-hit argument, a full noncollinear received
plane is an affine plane inside the sites `(x,u(x),v(x))`. The ambient `x`
coordinate restricts to a quotient of linear forms on its projective
completion, with no poles at the sites. The evaluation coordinates are
distinct and lie in a multiplicative coset. Consequently both exclusions
apply to exactly the local objects priced by that argument. No replacement
of nonjointness by an unrestricted list condition is made. This is a local
restriction on the full noncollinear planes already counted there.

At ten sites with maximum line size three, pair disjointness gives at most
thirteen triples. The only thirteen-triple degree profile is the one proved
impossible above. At nine sites the conclusion removes only the specified
degree profile. The seven-site six-triple profile
is not addressed by this note. The global price and the exact smooth-grid
four-hit maximum remain uncomputed here.

```
python3 -B scripts/probes/probe_tight_planes.py
python3 -O -B scripts/probes/probe_tight_planes.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/TightPlaneArithmetic.lean
```

Both runs check complete orbit coverage, every displayed polynomial identity,
the 120 eleven-triple systems, the rational moment controls, the
characteristic-five positive control, and all 755160 projection frames.
The checks use explicit exceptions and remain active under `python -O`.

The Lean check passed with audited theorem dependencies restricted to
`propext`, `Classical.choice`, and `Quot.sound`. No admission or new axiom is used.
