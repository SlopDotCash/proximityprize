# Two outside decoders settle sixteen-site budgets 16 through 28

For every finite field of order `q` satisfying `16 | q−1` and
`16 ≤ B = floor(q/2^128) ≤ 28`, on every smooth sixteen-site coset, dimension-four
MCA first fails at **eight errors**, at every positive interleaving width.
The safe nonnegative real radii are exactly `δ<1/2`.

The new construction supplies **29 distinct bad labels**. In particular,
`M₈≥29`; the unrestricted maximum is still unknown. The lower bound works
in characteristic zero and every characteristic above 113, and also in
characteristic 97 with a suitable choice of primitive root. It works in
any field containing the sixteen roots: no assumption that they lie in
the prime subfield is needed. The exceptional characteristics for this
specific certificate are exactly `3,7,17,31,47,79,113` (characteristic two
cannot contain sixteen distinct roots).

This is a computer-assisted written threshold proof. The
[exact verifier](../../../scripts/probes/probe_sixteen_cubic_double_extra.py)
checks integral identities, norms, primitive-root selection, and the budget-28
endpoint. [Lean certifies the full characteristic window](../../../ArkLib/Research/ProximityGap/Frontier/SixteenCubicBudgetWindow.lean). [Lean](../../../ArkLib/Research/ProximityGap/Frontier/TwoOutsideCubicDecoders.lean)
checks simultaneous hole completion, distinctness of labels, and the
literal MCA-event bridge for an outside decoder. It does not certify the
finite tables or assemble the threshold theorem.

## Construction and all 29 labels

Use the same three cubic pairs `H₀,H₁,H₂` as in the
[28-label construction](sixteen-cubic-extra.md#the-fixed-fifteen-symbols).
For clarity, in `R=Z[z]/(z^8+1)` put `x_j=z^j` and

```
A=(X−x₇)(X−x₁),  B=(X−x₁₅)(X−x₆),  c=x₂,  d=x₉,
D=(c−d)A(c)A(d), s=B(c)A(d), t=B(d)A(c),
N₀=s(X−d)−t(X−c), N₁=cs(X−d)−dt(X−c),
H₀=(0,0), H₁=(A N₀,A N₁), H₂=(D B,D X B).
```

The new assignments at sites 0 through 15 are

```
* 0 1 1 2 0 0 0 2 1 1 1 2 0 0 0
```

The missing symbol is now at site 0. The three joint cores among the
other fifteen sites are

```
C₀={1,5,6,7,13,14,15},
C₁={1,2,3,7,9,10,11},
C₂={2,4,6,8,9,12,15}.
```

Their 24 noncore incidences give distinct ordinary projective bad labels.
Each uses seven core sites and one discrepant site. Four core sites
force a putative joint cubic explanation to be that head, contradicting
the discrepancy.

There are two further seven-hit decoders, with supports

```
S₁={2,3,11,12,13,14,15},
S₂={5,6,9,10,11,12,13}.
```

For each support, let `a₈,b₈` be eight times the two cubic interpolants
on its first four listed sites. They are integral since twice the inverse
of every root difference lies in `R`, and a cubic Lagrange denominator
has three such factors. At the fifth listed site define

```
U=8u−a₈, V=8v−b₈, α=8V, β=−8U, f=V a₈−U b₈.
```

The verifier checks all seven identities `αu+βv=f` on each support.
It also certifies that the residual `(U,V)` is nonzero after the
permitted specializations. Four anchors and this residual rule out
jointness. Both directions differ from all 24 ordinary directions.

Write the two triples as `(α₁,β₁,f₁)` and `(α₂,β₂,f₂)`. Set

```
Δ=α₁β₂−β₁α₂,
X₀=f₁(x₀)β₂−f₂(x₀)β₁,
Y₀=α₁f₂(x₀)−α₂f₁(x₀).
```

The hole is `(u(x₀),v(x₀))=(X₀/Δ,Y₀/Δ)`. Both outside decoders then
have eight hits. The verifier certifies `Δ≠0` and every pair determinant
of the following 29 discrepancy vectors:

- the 24 ordinary discrepancies;
- the two outside residuals `(U,V)`;
- the three homogeneous hole discrepancies
  `(X₀−ΔH_i,1(x₀),Y₀−ΔH_i,2(x₀))`.

There are `1+binom(29,2)=407` nonvanishing checks. Thus the last three
vectors give three further, distinct bad head labels. This yields
`24+2+3=29`. The two outside equations determine this completion uniquely.

Labels here mean projective annihilators of the discrepancies. A constant
invertible change of the two received rows can move an unused projective
point to infinity. All 29 labels then become finite challenge values.
The field has more than 29 elements under the stated characteristic and
root hypotheses. The row change preserves polynomial degree and jointness.
For any coset `a·μ₁₆`, substitute `X/a` in every decoder and assign the
same values at `a x_j`; degree and every agreement are preserved.

## Exact specialization, especially characteristic 719

The 407 expressions have 122 distinct nonzero absolute norms, of at most
289 bits. Each is checked twice: by iterated relative norms and by an
independent integer resultant against `z^8+1`. Factoring the norms,
checking each factor's primality by trial division, and multiplying back
gives exactly

```
2,3,7,17,31,47,79,97,113,127,191,193,223,239,241,257,337,593,719.
```

At all other odd primes every primitive root works. At a prime in this
list, let `P(z)` be the product of the 407 expressions reduced modulo
`z^8+1`. The degree of `gcd(P,z^8+1)` is the number of bad primitive roots
in an algebraic closure; the polynomial `z^8+1` is separable. The exact
gcd calculation, repeated with independent polynomial arithmetic, gives:

| Characteristic | Number of bad roots out of eight |
|---|---:|
| 3,7,17,31,47,79,113 | 8 |
| 97,191,239 | 6 |
| 193,337,593 | 4 |
| 127,223,241,257,719 | 2 |

A field containing one primitive sixteenth root contains all eight, so
any good root in this calculation is available in the supplied field.
Changing the generator only reorders the same subgroup.

For **719** the bad gcd is `z²−95z+1`. The verifier instead uses
`z²+95z+1`. Its discriminant is a nonsquare modulo 719, so the quotient
is the field of order `719²`. Direct arithmetic in its quadratic basis
checks `z⁸=−1` and all 407 nonvanishing expressions. Thus this primitive
root works in `F_(719^14)`, which contains `F_(719²)` because `2 | 14`.
Of the eight primitive roots, precisely six work. Excluding all primes
dividing a norm would incorrectly discard this eligible field.

For every prime below 719, exact repeated multiplication finds no power
in `[28·2^128,29·2^128)` whose multiplicative group has order divisible
by 16. It verifies that `719^14` is in that interval and has the required
roots. Thus **719 is the exact minimum characteristic** at budget 28.
In particular every eligible characteristic exceeds 113, so the new
witness applies to every field in this budget window.

## One witness across thirteen budgets

For a smooth sixteen-site grid, the subgroup order divides `q−1`.
Write `q=p^e`. The [Lean arithmetic theorem](../../../ArkLib/Research/ProximityGap/Frontier/SixteenCubicBudgetWindow.lean)
shows that the following are the **only** possibilities below characteristic
449 at budgets 16 through 34.

| Characteristic | Degree | Budget |
|---:|---:|---:|
| 307 | 16 | 18 |
| 311 | 16 | 22 |
| 313 | 16 | 24 |
| 167 | 18 | 29 |
| 317 | 16 | 30 |

The proof rejects characteristic two by parity. For each integer base
`p=3,…,448` it checks a power below `16·2^128` and another two exponents
later at least `35·2^128`. Only the intervening power can qualify.
Exact division, the subgroup congruence and proper factors of composite
candidates give the table. Lean checks the characteristic alternatives
and the exclusion of the last two rows through budget 28. The displayed
degrees and budgets follow by direct powering.

In particular, **every field in the larger 16–34 window has M₈≥29**.
The [seven-error bound](sixteen-mca-seven.md) gives `M₇≤16` in
characteristics at least 449. Its [extended census](sixteen-cubic-triangle.md#the-preceding-radius-and-the-characteristic-exceptions)
covers 307, 311 and 313. Combining these facts gives

```
M₇ ≤ 16 ≤ B < 29 ≤ M₈    for 16 ≤ B ≤ 28.
```

Monotonicity gives the first failing integer. The Hamming grid gives
the strict real-radius boundary, and exact interleaving stability gives
every positive width. The seven-error census and the specialization
calculations are external certificates. The arithmetic theorem alone
makes no assertion about message counts. At budget 29 the displayed
witness no longer exceeds the allowed number of bad labels.

## The fixed template has maximum 29

At the certified reference prime `2^128−159`, enumerate every four-subset
of the fifteen assigned sites, interpolate both rows, and group nonzero
residuals by projective direction. This captures every seven-hit decoder:
any such support contains four interpolation anchors. The complete census
finds three joint seven-site heads, 24 ordinary labels, and exactly the
two outside seven-hit decoders above. Every eight-hit decoder after any
hole completion has at least seven old hits. Consequently any completion
has at most `24+2+3=29` labels. The displayed completion attains the bound.
An independent scan of all 12,870 eight-subsets of the completed word
confirms exactly 29 bad labels in the reference field.

The [graph-rank transfer](sixteen-rich-quartets.md#rank-transfer-with-inversion)
transfers this whole census when `p>2^96`, or more generally
`p^|⟨p,−1⟩ mod 16|>2^192`. Fixing head zero uses eight head coefficients;
comparing two decoded cubics brings the graph matrix to at most sixteen
columns, each row having at most eight unit entries. The norm bound is
`2^192`; inversion and Frobenius force the displayed power of `p` to
divide any nonzero minor that drops rank. The reference prime passes the
guard. Thus this is the exact maximum for this fixed fifteen-site
template, arbitrary last symbol and invertible constant row changes,
in every field satisfying that guard. It is **not** a global upper bound
and is not claimed in characteristic 719 by rank transfer.

## Reproduction and remaining problem

```sh
python3 -B scripts/probes/probe_sixteen_cubic_double_extra.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/TwoOutsideCubicDecoders.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SixteenCubicBudgetWindow.lean
```

The Lean axiom audits are limited to `propext`, `Classical.choice`,
and `Quot.sound`. No admissions or `native_decide` are used. The Python
certificate uses exact integers and finite-field arithmetic throughout.

This advances the last construction from 28 to 29 labels and settles
budget 28. Budget 29 and the unrestricted value of `M₈` remain open.
The four-noncollinear-rich-head bound requires its stated hypothesis;
it does not extract rich heads from every large bad family. No named
prime at production length, BLS-to-256-bit production cutoff, or full
four-rate classification is changed.
