# Nine more exact quarter-rate budgets on every smooth sixteen-site domain

Let F be a finite field of size q, let 16 divide q−1, and put
B=⌊q/2^128⌋. **For every B from 18 through 26, the first failing
MCA error count of the dimension-four code on every coset of μ₁₆ is
exactly eight**, at every positive interleaving width. The good real
radii are precisely δ<1/2. The endpoint fails.

This closes nine previously unclassified budgets in this finite exception
to the small-budget four-rate law. The earlier
[seven-error result](sixteen-mca-seven.md) gave M₇=16 and M₈≥18,
settling only budgets 16 and 17. The new ingredient is **M₈≥27** on
all fields in the stated window, using three noncollinear cubic heads.
We do not assert M₈=27. This is a computer-assisted written proof,
with a [replayable exact certificate](../../../scripts/probes/probe_sixteen_cubic_triangle.py)
and a [Lean algebra and literal-MCA bridge](../../../ArkLib/Research/ProximityGap/Frontier/SixteenCubicTriangle.lean).
The finite census and final threshold assembly are not kernel-checked.

## A triangle of cubic heads

Work first on xⱼ=zʲ, with z primitive of order 16. For two sites a,b
write Vₐᵦ(X)=(X−a)(X−b). Choose the exponent pairs

    I={12,5},   J={9,3},   K={15,11}.

Put A=V_I, B₀=V_J, c=z¹⁵, d=z¹¹, and

    D=(c−d)A(c)A(d),   s=B₀(c)A(d),   t=B₀(d)A(c),
    N₀=s(X−d)−t(X−c),
    N₁=cs(X−d)−dt(X−c).

Use the three polynomial pairs

    H₀=(0,0),   H₁=(A N₀,A N₁),   H₂=(D B₀,D X B₀).

All coordinates have degree at most three. D is nonzero because the
six designated sites are distinct. H₀ and H₁ agree at I, H₀ and H₂
at J, and H₁ and H₂ at K. Direct multiplication gives

    det(H₁,H₂)=D(s−t) A B₀ (X−c)(X−d).                 (1)

The Lean theorem `triangle_determinant` proves (1) over every field.
Its evaluation corollary proves noncollinearity away from the six
sites when s≠t. The certificate below includes this condition at the
unused site x₁₀.

The following assignment leaves site 10 free.

    j:  0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15
    H:  0 1 1 0 2 0 0 1 0 0  *  1  0  2  2  1

The assignment gives three seven-site joint cores.

    C₀={0,3,5,6,8,9,12},
    C₁={1,2,5,7,11,12,15},
    C₂={3,4,9,11,13,14,15}.

If a received pair Rⱼ differs from Hᵢ(xⱼ), its difference determines
a projective folding direction [α:β] with
α(Rⱼ,₀−Hᵢ,₀(xⱼ))+β(Rⱼ,₁−Hᵢ,₁(xⱼ))=0. The decoder αHᵢ,₀+βHᵢ,₁
then agrees on Cᵢ∪{j}, which has eight sites. There is no joint
explanation on this set. Two cubics explaining the seven core
sites must equal Hᵢ in both coordinates, and Hᵢ misses j. The Lean
`core_event` theorem proves this implication for an affine parameter
on the actual Reed–Solomon code.

The ordinary fifteen sites provide **24 distinct projective directions**.
This is an exact cyclotomic calculation, transferred to the finite
field as detailed below. Only the seven specified core matches are
needed. Additional matches after reduction would cause no difficulty.

## Filling the hole and making every direction finite

At x₁₀ the three head values are noncollinear. Choose a received pair
R∈F² avoiding both families of lines below.

* for each of the 24 old directions and each head value, the line
  through that value with the prescribed folding direction.
* the three lines joining pairs of head values.

There are at most 75 lines, covering at most 75q points. Since q>75,
a choice exists. It is different from each head value, yields three
pairwise distinct directions, and none is an old direction. Each has
a seven-core-plus-hole witness. Thus there are 27 projective bad
parameters for one received pair.

Finally make an invertible linear change of the two received rows and
of the head coordinates. The induced projective change of folding
parameters can place the point at infinity outside these 27 parameters,
since |P¹(F)|=q+1>27. All 27 now have the form u+γv. The change
preserves degree bounds, agreements, and the absence of a joint
explanation. The same received pair therefore gives M₈≥27 for finite scalars.

The Lean theorem `three_fresh_labels` proves an affine version for
any three distinct head values and at most 24 forbidden scalars,
using q>81. It first chooses the second received coordinate outside
the three second head coordinates, then avoids at most 72 old-label
values and nine ordered-pair collision values in the first coordinate.
`fill_hole` composes this construction with `core_event`, giving three
simultaneous literal MCA events after updating just the hole. One can
choose an affine chart for the 24 old directions before applying it.

## Exact cyclotomic transfer, including extension fields

The verifier computes in Z[z]/(z⁸+1). It constructs the heads and
cores, then retains 24 direction vectors by testing cross determinants
for exact equality. It checks all 276 determinants between retained
vectors, and the determinant (1) at the hole. All are nonzero.
The odd and even prime divisors of their integral norms, taken together,
are exactly

    2,3,7,17,31,47,79,97,113,127,191,193,223,239,241,
    257,271,337,367,433,449.

There are 67 distinct norms. The verifier computes each norm by successive
relative norms a(Y)²−Yb(Y)², and independently by an integer resultant
against z⁸+1. Trial division checks every reported prime, and the
factor powers are multiplied back to the original norm.

If an algebraic integer vanishes at any primitive sixteenth root in
characteristic p, p divides its norm. Indeed, evaluation supplies a nonzero
left kernel for its multiplication matrix modulo p. Consequently every
nonzero determinant remains nonzero whenever p is outside the displayed
set. This applies equally when z lies in a proper extension of F_p.

For every displayed odd p, the verifier computes the first p-power
at least 18·2^128 and checks that it is either at least 27·2^128 or
is not 1 modulo 16. No subsequent power can enter the interval,
since p≥3 and 3·18>27. Characteristic two cannot supply μ₁₆.
Thus **no displayed prime is admissible for any budget 18–26**.
All choices of the primitive root are covered by this norm test.
Scaling the input variable and relabelling sites transport the
construction to every smooth coset and enumeration.

## The preceding radius and the characteristic exceptions

The existing proof of M₇≤16 was recorded for characteristic at least
449. The new window includes three smaller characteristics.

| Characteristic | Extension degree | Budget |
|---:|---:|---:|
| 307 | 16 | 18 |
| 311 | 16 | 22 |
| 313 | 16 | 24 |

The new verifier replays the existing exhaustive seven-error proof
while retaining these three primes in **every** norm sieve. It changes
only the prime filter in a temporary copy of the source. All assertions
still pass. The census examines 150 seven-site seeds, 99 eight-site extensions, 32,036
nine-site checks with best score 12, and precisely four exceptional
pair matchings of weight 18 and one of weight 20. Thus all three list
facts used in the existing 226-versus-225 incidence contradiction
hold also at 307,311,313. The rest of that proof uses field-independent
interpolation and counting. This establishes M₇≤16 throughout the
new budget window. The old sixteen-label construction gives equality,
although the threshold needs only the upper bound.

Combining M₇≤16≤B<27≤M₈ proves first failure eight. Monotonicity and
Hamming-step constancy give the asserted strict interval of real
radii. Exact MCA interleaving stability gives every positive width.

## The neighboring finite cases and limits

The exact minimum characteristics in budgets 16–26 are below. Each
entry is p^r, describing the field of minimum characteristic at that
budget and domain length. The verifier enumerates primes up to the
first eligible one and checks powers using integers only.

| B | n=16 | n=32 | n=64 |
|---:|---:|---:|---:|
| 16 | 2053^12 | 9439^10 | 9439^10 |
| 17 | 449^15 | 449^15 | 449^15 |
| 18 | 307^16 | 307^16 | 307^16 |
| 19 | 2081^12 | 2081^12 | 2081^12 |
| 20 | 2087^12 | 2087^12 | 9631^10 |
| 21 | 2099^12 | 9679^10 | 9697^10 |
| 22 | 311^16 | 311^16 | 311^16 |
| 23 | 2111^12 | 2111^12 | 2111^12 |
| 24 | 313^16 | 313^16 | 313^16 |
| 25 | 2129^12 | 2129^12 | 2129^12 |
| 26 | 2137^12 | 2137^12 | 4289^11 |

The [budget-fifteen law](mca-budget-fifteen.md) remains a complete
four-rate table only through fifteen. At n=16 its next half-rate
boundary is not settled here. At n=32 the half-rate endpoint for
budgets at least 18 also requires more than the known 18-label lower
bound. At n=64 the half-rate fifteen-error count remains between
16 and 18. Budgets 16 and 17 are not resolved by the generic apolar
bound. For budgets 18–26 that bound and the 34-label endpoint witness
already give first failure sixteen there.

The established dimension-two table gives n=16 eighth-rate first
failures nine at B=18,19 and ten at B=20–26. The constant-code table
gives sixteenth-rate first failure twelve for all B=18–26. The new
quarter-rate entry is eight throughout. The half-rate entry remains open. The two named primes and the BLS
regime have much larger budgets.

## Reproduction and proof boundary

Run the certificate from the repository root with SymPy and a C++17 compiler.

```sh
python3 -B scripts/probes/probe_sixteen_cubic_triangle.py --upper
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SixteenCubicTriangle.lean
```

The C++ replay enables undefined-behavior checks and assertions. The
independent prime-field control at 65537 interpolates the heads and
checks all 27 finite labels and their eight-site witnesses. The written argument above and exact
integer certificate establish the characteristic-uniform result.
Lean verifies the two polynomial identities, noncollinearity criterion,
finite-field fresh-label construction, literal-MCA core bridge and
simultaneous hole-filling theorem, with only the three standard axioms.
No external computation is imported into Lean as a proof.
