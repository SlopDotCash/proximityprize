# Rank amplification for commuting semilinear orbits

[PrizeGaloisRank.lean](../../../ArkLib/Research/ProximityGap/Frontier/PrizeGaloisRank.lean)
proves a mixed-product estimate for Galois orbits. This gives an
alternative short-power estimate for the [gradient argument](dyadic-gradient.md)
using only semilinear algebra and a multiplication-table count.
The stronger linear-in-rank bound in that argument uses a separate
positive-semidefinite estimate.

## The theorem and its quantifiers

Let K be any field, V a finite-dimensional K-vector space, G a finite group,
and I a finite index set. For each g in G, let sigma_g be a field automorphism
and T_g an invertible sigma_g-semilinear map V to V. Let w(g,i) be vectors with

    T_g(w(h,i)) = w(gh,i)     for every g,h in G and i in I.

For any subset A of G put

    W_A = span_K { w(a,i) : a in A, i in I },     r_A = dim_K W_A.

Then, for every A,

    |A| r_G <= |G| r_A.                                      (density)

If G is abelian, then for every A,B,

    r_AB <= r_A r_B,                                         (product)
    |AB| r_G <= |G| r_A r_B.                                 (amplification)

In particular, with r=r_G and z=r_A,

    |AA| r <= |G| z^2.

Empty A, B or I, zero rows, repeated rows, nonfaithful actions and all
characteristics are included. No nonzero-rank assumption is required. The
product inequality itself does not require G to be finite. The field may be
finite or infinite; there is no field-size, code-rate or list-budget restriction
on this linear-algebra theorem.

The general interface requires only semilinear equivalences and their stated
compatibility on the rows. The stronger, directly applicable
`galois_orbit_rank_square` takes a homomorphism `G ->* RingAut K`, a finite
coordinate set D and rows `E : I -> D -> K`. It constructs the coordinatewise
semilinear maps and proves compatibility. In this specialization, no separate
rank-preservation, span-preservation or row-compatibility assumptions remain.

## Proof

An invertible semilinear map takes a subspace to a subspace of the same dimension.
The Lean proof restricts the equivalence to the subspace and derives rank equality
from the scalar-compatible additive equivalence, then takes cardinal-to-natural
conversion. This handles automorphisms of K that are not K-linear.

Choose a basis for W_G from the **labelled** generating family. Write its size as r.
For each g, retain basis labels (h,i) for which gh belongs to A. Apply T_g to those
rows. Their span still has dimension equal to the number retained and is contained
in W_A. Each fixed basis label is retained for exactly |A| choices of g, because
right multiplication by h permutes G. Summing the inequalities gives the density
bound. Coincident rows do not cause labels to be silently identified.

Choose a basis of W_A from its generating rows, say w(a_j,i_j), j=1,...,r_A.
For each j define

    U_j = span_K { T_b(w(a_j,i_j)) : b in B }.

Commutativity identifies these generators with T_{a_j}(w(b,i_j)), so dim U_j is
at most r_B. Applying T_b to the spanning relations for W_A shows W_AB is contained
in the sum of these U_j. Subadditivity of dimension gives r_AB <= r_A r_B.
Apply the density inequality to AB to obtain amplification. This is a finite
basis argument, without averaging over a field or dividing by its characteristic.

## Application to the dyadic gradient argument

For M=2^v, v>=2, take K=Q(zeta_M), G=Gal(K/Q) and V=K^s. The group has order
D=M/2, is abelian, and acts coordinatewise on a finite family of gradient rows E.
For the set S of short odd exponents, the formal theorem gives

    |SS| m <= D z^2,

Here $m$ is the rank of all conjugate rows and $z$ is the rank for
the labels in $S$. To see the strength of this estimate, let
$h=2^{\lfloor v/2\rfloor}$ and take the odd integers up to $h$ as $S$.
Their products are less than $M$. Count equal products $ab=cd$ by
putting $a/c=d/b$ in lowest terms. If the larger of the reduced numerator
and denominator is $j$, there are at most $2j$ such ratios, each with
at most $(h/j)^2$ choices of the two multipliers. Thus there are at most
$2h^2(1+\log_2 h)$ equal-product tuples. Cauchy–Schwarz gives
$$
 |SS|\ge \frac{h^2}{32(1+\log_2 h)},\qquad
 z^2\ge \frac{m}{32(1+\log_2 h)},
$$
using $h^2\ge M/2=D$.

The universal mixed-set inequality is formalized. The elementary
product count here and the identification of rational expansion rank
with the full conjugate rank are written steps. The latter follows from
the invertible embedding matrix. The geometric application to lists
requires further inputs, as detailed in the gradient proof.

## Verification

`#print axioms` is included for the span-invariance theorem and all five main
rank theorems. Each reports only `propext`, `Classical.choice`, and `Quot.sound`.
The focused source check is:

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeGaloisRank.lean
```

Independent fresh-kernel replay uses a separately emitted object outside the
checkout, leaving the repository build cache unchanged:

```sh
mkdir -p /tmp/pg-galoisrank/ArkLib/Research/ProximityGap/Frontier
lake env lean -DautoImplicit=false \
  -o /tmp/pg-galoisrank/ArkLib/Research/ProximityGap/Frontier/PrizeGaloisRank.olean \
  ArkLib/Research/ProximityGap/Frontier/PrizeGaloisRank.lean
lake env bash -c 'export LEAN_PATH="/tmp/pg-galoisrank:$LEAN_PATH"; leanchecker --fresh --verbose ArkLib.Research.ProximityGap.Frontier.PrizeGaloisRank'
```

Both the focused source check and the fresh-kernel replay completed successfully;
the latter returned exit code 0.

This replays the imported declarations and new declarations in a fresh Lean
kernel environment. It is a separate verification run, not an independently
implemented proof kernel.

The standard-library-only [exact probe](../../../scripts/probes/probe_pp26_galoisrank.py)
is reproduced with:

```sh
python3 scripts/probes/probe_pp26_galoisrank.py
```

It checks **463,008 ordered pairs of subsets** across seven row families over
each of Q(zeta_4), Q(zeta_8), Q(zeta_16), GF(4), GF(8) and GF(16). For each
family it checks the density inequality on every subset, the product inequality
and amplification on every ordered pair, and action compatibility. The families
include empty, zero, repeated, single, multiple and full-basis rows. Cyclotomic
arithmetic uses rational coefficients modulo X^(M/2)+1; finite-field arithmetic
uses exact binary polynomials and checks every nonzero inverse. Inverses used in
rational elimination are verified by multiplication. The probe also checks that
the chosen automorphism action is nontrivial on the coefficient field. A second
calculation checks 126 ranks by restricting scalars to Q or GF(2). Another 42
checks compare the full Galois-orbit rank with the base-field rank of the
coefficient expansion of the original rows; this tests the manuscript's
rank-descent identification but does not formalize it.

These finite checks are computational regression evidence, separate from the
universal kernel-checked theorem. No conjecture is needed for the rank lemma.
