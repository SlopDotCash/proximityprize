# Why a grid-independent four-hit bound of 1128 is false

There is an **exact 1136-label nonjoint MCA example at four agreements**,
in dimension two on an injective 32-site grid over `F_(65537^8)`. Its
underlying projective configuration has no collinear triple, exactly
1136 four-point planes, and exactly 416 ordinary three-point planes.
The grid is **not asserted to be a multiplicative coset**. This does not
refute the smooth-grid target 1128. It does refute a proposed proof of that
target using only arbitrary projective configurations, and the associated
universal lower bound of 448 ordinary planes.

## A small, completely explicit source configuration

Work first over `F_65537` on `E: y^2=x^3-x`. Put

```
Q = (17727,28728),   R = (1,0),
S = { (2i+1)Q + jR : 0 <= i < 16, 0 <= j < 2 }.
```

Exact group operations verify that Q has order 32 and R is an independent
point of order two. Embed each `(x,y)` as `(1,x,y,x^2)` in projective
three-space. The self-contained verifier computes every one of the 4960
three-point spans by minors. Every span has rank three. Normalizing the
plane equations gives the complete census

| Full plane size | Planes | Noncollinear triples consumed |
|---:|---:|---:|
| 3 | 416 | 416 |
| 4 | 1136 | 4544 |

All 4960 triples are accounted for. There are no larger planes.

The familiar elliptic-quartic explanation also generalizes the count.
For a finite abelian group H of order n, write `r_j(t)=#{a:ja=t}`. The
number of four-element subsets with sum t is

```
(n^3 - 6n^2 + 8n + 3n*r_2(t) - 6*r_4(t))/24.
```

This follows by inclusion-exclusion on coincidences in ordered quadruples;
the five partition types contribute the five displayed terms. For cyclic
H of order divisible by four, choose `t in 2H \ 4H`, giving
`n^3/24-n^2/4+7n/12`. For `H=C_(n/2) x C_2`, n divisible by eight, the
same choice gives `n^3/24-n^2/4+5n/6`, larger by n/4. At n=32 these are
1128 and 1136. On an elliptic quartic, four distinct points are coplanar
exactly when their group sum equals the hyperplane divisor class. The
specific coset above realizes the second count; the determinant census
checks it without relying on that geometric theorem.

## Making all planes into different finite MCA labels

A count of planes alone would not suffice: several planes might give the
same scalar, and their first coordinates might repeat. Here both issues
are resolved explicitly, over a finite field.

Let `theta` have minimal polynomial `T^8-3` over `F_65537`. The verifier
certifies its irreducibility by the Frobenius and gcd criterion. For a
source point `(x,y)` put

```
W = x^2 - 3*theta^2*x + 2*theta^3,
X = (y - 2*theta*x + theta^2)/W,
u = 1/W,                    v = (x-theta)/W.
```

These are the affine coordinates of an invertible projective change of
coordinates. W is nonzero, since it is a nonzero polynomial of degree
three in theta. Equality of two X coordinates would give a polynomial of
degree at most four; its degree-four coefficient forces the old x values
to agree, and then its degree-three coefficient forces the y values to
agree. Thus the new grid is injective.

For a source plane with coefficients `(a,b,c,d)`, let
`P(T)=a+bT+cT^2+dT^3`. Its new equation is

```
d + c*X + P(theta)*u + P'(theta)*v = 0.
```

The denominator P(theta) is nonzero. The label is therefore
`z=P'(theta)/P(theta)`, with affine decoder
`-d/P(theta) - c*X/P(theta)`. Two labels could coincide only if
`P'Q-PQ'` vanished at theta. This polynomial has degree at most four,
so it must vanish identically. In characteristic greater than three,
nonzero polynomials of degree at most three with equal logarithmic
derivatives are proportional. Different projective planes consequently
have different labels.

Every four-hit witness is nonjoint: joint affine explanations would put
its points on a projective line, while the source configuration has no
collinear triple. The verifier additionally evaluates each decoder on all
32 sites, checks the exact four-site support, and tests a nonzero direction
circuit. Thus the example is an actual received pair, not just a plane count.

This coordinate change works for any finite projective three-dimensional
configuration defined over a field of characteristic greater than three,
using an extension element of degree at least five. It is a useful way to
turn finite geometric counterexamples into literal MCA examples on
**some** injective grids. The construction selects the grid.

## Reproduction and scope

```
python3 -B scripts/probes/probe_four_hit_elliptic.py
python3 -O -B scripts/probes/probe_four_hit_elliptic.py
```

Only the Python standard library is used. Every check raises an explicit
error on failure. The finite-field construction and census are exact;
there is no random search, floating arithmetic, external code, or trusted
proof admission. The smooth-grid extremum and the length-`2^30` benchmarks remain open.
