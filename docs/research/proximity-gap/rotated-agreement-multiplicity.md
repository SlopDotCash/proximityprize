# A four-message bound from multiple agreement intersections

[The simultaneous determinant obstruction](sunflower-determinant-barrier.md)
covers orders up to $k-2048$. [Testing a common receiver](core-restriction-contraction.md)
then excludes a realization of the selected supports.

At length `n=2^30` and dimension `k=2^29`, there are four explicit marked
supports of **715,827,876 sites each** with the following properties on every
smooth coset, over either named prime and throughout the BLS-to-256-bit regime:

* For every receiver, at most **three distinct messages** can hit one of these
  four supports in its entirety.
* Every proper subfamily is realizable by distinct messages with a common
  receiver. The receiver may depend on the chosen subfamily.
* Every pair meets in fewer than `k` sites. Every triple passes the earlier
  rotation-edge budget, for **every** rotation to which that budget applies.

These are unconditional **written** statements. The new
[Lean module](../../../ArkLib/Research/ProximityGap/Frontier/RotatedAgreementMultiplicity.lean)
proves the almost-full-agreement independence lemma, determinant square-factor
identities, leading-coefficient and degree bounds, the factor `X^3`, a weighted
root-count lemma, and the production arithmetic. The complete marked-support
construction and its assembly are written below. The
[exact replay](../../../scripts/probes/probe_rotated_agreement_multiplicity.py)
checks local patterns, actual polynomials, and smaller support matrices over
the actual primes; those calculations are not a substitute for the production
proof.

The corresponding error count is **357,913,948**. This is a restricted list
bound, not a new unrestricted safe error count or failure witness. It does not
improve any of the four LIST or MCA cutoffs.

## Multiple intersections force determinant multiplicities

Let `F` be a field, let `z` have finite multiplicative order `n`, and let
`f_0,...,f_3` be four affinely independent polynomials of degree at most `D<n`.
Take marked agreement sets `S_i` with one arbitrary receiver on a nonzero
coset `u<z>`. Additional unmarked agreements are allowed. Put

$$
 P=f_1-f_0,\quad Q=f_2-f_0,\quad R=f_3-f_0,\qquad
 W(X)=\det\begin{pmatrix}
 P(X)&Q(X)&R(X)\\
 P(zX)&Q(zX)&R(zX)\\
 P(z^2X)&Q(z^2X)&R(z^2X)
 \end{pmatrix}.
$$

For `x` on the coset, let `A_j(x)` be the subset of the four messages whose
marked sets contain `z^j x`, for `j=0,1,2`. Define

$$
 d(x)=\max\left(0,\max_{\varnothing\ne J\subseteq\{0,1,2\}}
 \left[|J|+\left|\bigcap_{j\in J}A_j(x)\right|-4\right]\right).
 \tag{1}
$$

Then the new multiple-intersection budget is

$$
                         \boxed{\sum_{x\in u\langle z\rangle}d(x)
                                      \le 3D-6.}                 \tag{2}
$$

To prove the local contribution, fix a nonempty row subset `J`, of size `s`,
and `c` common message labels. When `s+c>4`, choose one common label as the
base message and subtract its column. These constant invertible column
operations preserve the determinant up to sign. The `c-1` other common-label
columns vanish at `x` in all `s` chosen rows. Every determinant term uses at
least `s+c-4` entries from this zero rectangle. Each entry is divisible by
`X-x`, so `(X-x)^(s+c-4)` divides `W`. Taking the largest such exponent proves
the local multiplicity in (1). This argument does not require consecutive
support runs.

In particular, a pair agreeing on all three rotated sites contributes one;
a triple agreeing on two of them contributes one; a triple agreeing on all
three contributes **two**. The triple omitting message zero also contributes
two: replace the columns by `P,Q-P,R-P`, then cyclically permute them. Lean's
`square_factor_without_base` checks this often-missed case.

For completeness, nonvanishing and the degree budget use only elementary
polynomial algebra. Replace `P,Q,R` by a constant echelon basis of their span,
with distinct leading degrees `a<b<c<=D`. The determinant changes by a nonzero
constant. Its coefficient in degree `a+b+c` is

$$
 \operatorname{lc}(P)\operatorname{lc}(Q)\operatorname{lc}(R)
 (z^b-z^a)(z^c-z^a)(z^c-z^b),
$$

which is nonzero because `D<n`. Hence `W!=0` and `deg W<=3D-3`.
Expansion by coefficient exponents shows that a nonzero term uses three
distinct exponents. Their sum is at least three, so `X^3` divides `W`.
The Lean proof also checks the three low coefficients directly. All evaluation
sites are nonzero; their root multiplicities therefore total at most
`(3D-3)-3`. This proves (2). There is no characteristic-zero transfer or
large-prime norm estimate.

The local bound depends on **intersections across several rotations**, with
multiplicity retained. The earlier two-column determinant counts roots from
one pair-only class at adjacent sites; its single-triple bounds do not imply
(2) for four messages.

## Almost-full agreement removes the independence hypothesis

For any finite family of distinct degree-at-most-`D` polynomials, let `H` be
a set on which all but at most one member agree with a common received value.
If `|H|>D`, the family is affinely independent.

Indeed suppose `sum c_i=0` and `sum c_i f_i=0`. At `x` in `H`, subtract the
received value from every evaluation. At most one summand remains, so each
message with nonzero coefficient agrees with that value. Every two such
messages therefore agree on all of `H`. Root counting makes them equal,
contrary to distinctness. A relation with only one nonzero coefficient is
inconsistent with `sum c_i=0`. This proves that all coefficients vanish.

This is fully formalized as `no_affine_relation`, for an arbitrary finite
index type. The strict inequality is necessary: multiples of a degree-`D`
split polynomial can all agree on its `D` roots while lying on one affine
line. The replay includes this boundary case.

## An exact three-message cap on ten labelled blocks

Choose integers `a,b>=2` and `D`, and assume

$$
\begin{aligned}
 6b+4a&\le n, &3(a+b)&>D,\\
 4a&>D, &2b+3a&>D,\\
 3b+5a&\le 2D-2, &6(b-2)+8(a-2)&>3D-6.             \tag{3}
\end{aligned}
$$

Take ten disjoint consecutive blocks in the primitive cyclic ordering. Label
six blocks, each of size `b`, by the six pairs of `{0,1,2,3}`. Label four
blocks, each of size `a`, by its four triples. Any ordering of these ten blocks
works. Unused sites carry no marks. Let `S_i` be the union of blocks whose
label contains `i`. Thus

$$
 |S_i|=3b+3a,\quad |S_i\cap S_j|=b+2a,\quad
 |S_i\cap S_j\cap S_k|=a,\quad \bigcap_i S_i=\varnothing.
 \tag{4}
$$

Suppose four distinct messages hit these supports for one receiver. The four
triple blocks lie in the almost-full-agreement locus, of size `4a>D`.
The messages are consequently affinely independent. Each pair block has
`b-2` starting sites whose first three rotations remain in that block; each
triple block has `a-2` such starts. These starts are disjoint, so (1) gives

$$
 \sum_x d(x)\ge6(b-2)+8(a-2)>3D-6,
$$

contradicting (2). Boundary starts may contribute further; they are not
needed. Since `|S_i|>D`, one fixed receiver has at most one message hitting a
specified support. Thus the number of distinct messages hitting **any** of
these four supports is at most three.

This cap is attained, and every proper subfamily is realizable. Choose any
three supports and subtract the first message, leaving two polynomials of
degree at most `D`, hence `2(D+1)` unknown coefficients. At the triple's common
core there are `2a` agreement equations. Its three pair-only sets each have
`b+a` sites and give one equation per site. There are at most

$$
                  2a+3(b+a)=3b+5a<2(D+1)
$$

equations. A nonzero solution exists over the given field. It has three
distinct messages: if two coincide, the third coincides with them on
`2b+3a>D` marked sites and hence identically, making the normalized solution
zero. Choose the receiver to equal these common values on overlaps and the
unique required value on singleton marks. It is arbitrary elsewhere.
Restricting such a witness covers smaller subfamilies. No common receiver
across the different proper subfamilies is asserted.

For a selected triple, its common core has size `a`, and each pair-only set
has size `b+a`. For **every** rotation, the sum of internal edges of those
three sets is at most `3(b+a)`. Assumption (3) gives
`3(b+a)<=2(D-a)-2`, exactly the earlier
[triple rotation budget](geometric-block-compatibility.md). All those tests
pass. The new proof uses the fourth message and double root multiplicities.
The earlier [missing-block constructions](geometric-block-list-cap.md) already
showed that separate proper-subfamily realizability is insufficient in other
geometries; that phenomenon itself is not claimed as new here.

The construction is uniform in length. For any integers `b>=18` and
`0<=h<=8`, take

$$
 a=3b-4,\qquad n=18b-16+2h,\qquad D=n/2-1=9b-9+h.
$$

All inequalities (3) hold, and the proper-triple coefficient surplus is
`4+2h`. Conversely every even `n>=308` has this form by taking
`b=floor((n+16)/18)` and `2h=n-(18b-16)`. Thus every dyadic length at least
512 has the exact restricted cap three, over every field containing its
primitive root. The separate 256-site controls also satisfy (3).
The asymptotic agreement density is `2/3`; this is not a statement about the
unrestricted list threshold there. Lean checks the parameter inequalities
as `uniform_parameters`.

## Production substitution and scope

Use the following integers:

| Quantity | Value |
|---|---:|
| `n`, `D=k-1` | 1,073,741,824; 536,870,911 |
| Pair block `b`, triple block `a` | 59,652,324; 178,956,968 |
| Used sites; unused sites | 1,073,741,816; 8 |
| Hits per message; corresponding errors | 715,827,876; 357,913,948 |
| Pair intersection | 417,566,260 |
| Triple edge total upper bound; permitted total | 715,827,876; 715,827,884 |
| Almost-full-agreement sites | 715,827,872 |
| Weighted root lower bound; permitted total | 1,789,569,660; 1,610,612,727 |
| Excess root multiplicity | 178,956,933 |
| Coefficient surplus for every proper triple | 12 |

These values satisfy (3). A nonzero scaling of the domain preserves the
argument. At any positive finite interleaving width the same exact cap of
three holds: a scalar linear projection can preserve the distinctness of any
four vector messages while preserving their joint marked agreements. Avoid
one proper hyperplane for each of six pairs; a field with more than six
elements suffices. Every field containing the production subgroup meets this
condition. Scalar witnesses embed in every positive width.

The field-uniform restricted theorem applies to both named benchmark primes,
whose 128-bit list budgets are `n` and `2n`, and to the much larger BLS-to-256-bit
budgets. It does not count arbitrary agreement supports, so it moves no
unrestricted threshold in either regime.

The remaining global obstacle is to force enough of these weighted
multiple-intersection configurations in an arbitrary oversized list, or to
price the families that avoid them. Neither a forbidden quartet nor a small
local rank computation supplies that population estimate.

## Reproduction and proof boundary

Run these checks from the repository root.

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/RotatedAgreementMultiplicity.lean
python3 -B scripts/probes/probe_rotated_agreement_multiplicity.py
```

The Lean file prints axiom dependencies and uses only `propext`,
`Classical.choice`, and `Quot.sound`. Echelon-basis assembly, the zero-rectangle argument for (1),
the support construction, proper-subfamily dimension argument, and vector
projection remain written proofs; there is no end-to-end formal production
list theorem in this file.

The replay checks all **4,096** triples of four-bit hit masks. Independent
integer minors give the maximal local row rank, including a minor of absolute
value one at the predicted rank. It also checks **180** actual polynomial
quartets and **5,184** site multiplicities, **3,064** old triple rotation
budgets, and **12** full support ranks (forward and reversed elimination) on
256 and 512 sites over P1, P2, and BLS. It explicitly constructs **24** proper
triple receivers and rechecks their original equations and distinctness.
Both the strict `|H|>D` boundary and the required rotation-order guard have
negative controls. The smaller grids are controls, not extrapolation to
production. It also checks 747 instances of the uniform parameter family.
