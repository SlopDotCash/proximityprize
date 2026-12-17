# Short primitive integer kernels and two omitted hits

The finite-box argument and its two-omission consequence are kernel-checked in
[PrizePigeonhole.lean](../../../ArkLib/Research/ProximityGap/Frontier/PrizePigeonhole.lean).
The result applies to arbitrary finite integer matrices and arbitrary fields.
It supplies the local rank argument needed in a gradient version of the
[dyadic puncture method](dyadic-punctures.md). It does not prove the global
list bound or determine a prize threshold.

The precise improvements over the conservative short-relation argument are:

- Height `2sR` suffices at rational rank at most `s/2`, instead of `4sR`.
- Primitive normalization removes the characteristic restriction from the local
  rank obstruction. The matrices may be reduced into any field or field extension.
- Among distinct omissions, all but at most one have rank **strictly greater**
  than `s/4`. When four divides `s`, this gains one rank over the non-strict test.
- Different omissions may have different numbers of rows, bases, and ranks.

These are local algebraic improvements. The construction and counting of
suitable tuples still require separate results.

## A kernel theorem in arbitrary dimension

Let `V` be any finite integer matrix with `s` columns, entries bounded in absolute
value by a natural number `R`, and rational row rank `r`. For every natural
number `A` such that

\[
                 (2sRA+1)^r < (A+1)^s,
\]

there is a nonzero integer vector `b` with

\[
 |b_j|\le A\quad\text{for every }j,\qquad Vb=0.
\]

There is no assumed positivity or independent-row hypothesis in this theorem;
the strict cardinality inequality excludes impossible degenerate cases.
The number of rows need not equal `r`.

Choose `r` independent **original rows**, not an arbitrary rational basis.
This preserves the coefficient bound. Map the `(A+1)^s` points in
`{0,...,A}^s` to the outputs of those rows. Each output is an integer in
`[-sRA,sRA]`. Two different inputs have identical outputs. Their difference
is the required short vector for the selected rows. The rational span
argument then gives all original row equations, as exact integer equalities.
No denominators are reduced modulo a prime.

This is `short_integer_kernel_of_rank`; `short_integer_kernel` is its
row-count version. Both are universal Lean proofs by pigeonhole, not finite
computations. `reduced_span_annihilated` proves that an exact integer kernel
vector annihilates the span of the reduced original rows over any field.

If `s>0`, `A>0`, `2sR<=A`, and `2r<=s`, the box inequality follows from

\[
            2sRA+1\le A^2+1<(A+1)^2.
\]

For `r=0`, it instead follows directly from `(A+1)^s>1`. This handles odd
`s` and zero rank without fractional powers. Lean checks these cases in
`half_rank_box`.

## Primitive normalization removes a field-size condition

For any nonzero integer kernel vector, let `d` be the gcd of its coordinates
and write `b=dg`. Then `g` is still in the integer kernel and
`|g_j|<=|b_j|`; its coordinates have gcd one. These statements are proved by
`primitive_integer_kernel`.

For every field `F`, at least one coordinate of a primitive integer vector
has nonzero image in `F`. Indeed, if all vanish, the characteristic divides
all its coordinates and hence divides their gcd one. This also excludes
characteristic zero. `primitive_reduction_nonzero` formalizes the argument
using the characteristic of the arbitrary field.

One must use the **last coefficient nonzero after reduction**, not necessarily
the last nonzero integer coefficient. Later integer coefficients can be
nonzero multiples of the characteristic. Truncating them to zero does not
change either field-valued pairing. The Lean proof explicitly makes this
truncation. It does not assume every individual coefficient survives.

## The greedy tuple condition

Let `F` be any field, `s>0`, and fix ordered pairs

\[
              (\lambda_j,\tau_j\lambda_j)\in F^2,
              \qquad \lambda_j\ne0,\quad 0\le j<s.
\]

For a positive integer `A`, call the tuple separated if, for every index `j`
and every integer vector `a` of height at most `A` supported strictly before
`j`,

\[
 X=\sum_i a_i\lambda_i\ne0
 \quad\Longrightarrow\quad
 \sum_i a_i\tau_i\lambda_i\ne\tau_jX.
\]

Integer coefficients in these sums are mapped to `F`. This is exactly
`GreedySeparated`, with all support and coefficient quantifiers explicit.

There cannot be a vector of height at most `A` which is nonzero after
reduction and simultaneously annihilates the two displayed rows. Otherwise,
choose its last surviving coordinate `j`. The prefix pairings are

\[
 X=-b_j\lambda_j\ne0,\qquad
 Y=-b_j\tau_j\lambda_j=\tau_jX,
\]

contrary to separation. This is `greedy_no_reduced_short_relation`.

## Two omissions, including different row spaces

Suppose `A>0`, `2sR<=A`, and the tuple is separated. Fix a nonzero scale
`c` and two distinct elements `x,y` of `F`. Let `V_x,V_y` be any finite
integer matrices with `s` columns and entries bounded by `R`. Suppose their
respective reduced row spans contain

\[
 D_x=(-\lambda_j(c\tau_j-x))_j,
 \qquad D_y=(-\lambda_j(c\tau_j-y))_j.
\]

If `r_x,r_y` are their rational row ranks, then

\[
                         s<2(r_x+r_y).
\]

**Proof.** Otherwise their stacked matrix has rational rank at most `s/2`.
The kernel theorem and primitive normalization produce an integer kernel
vector of height at most `A` which is nonzero over `F`. Pairing it against
`D_x,D_y` gives

\[
 xX-cY=0,\qquad yX-cY=0,
 \quad X=\sum_j b_j\lambda_j,\quad Y=\sum_j b_j\tau_j\lambda_j.
\]

Subtract and use `x!=y` to obtain `X=0`; then `c!=0` gives `Y=0`.
This contradicts separation. Lean proves every step in
`two_omissions_rank_obstruction`, including the rank bound for stacking.
There is **no characteristic-size assumption** in its statement.

For any finite family of distinct omission sites, there is consequently at
most one omission with `4r_x<=s`. The theorem
`many_omissions_high_rank` proves

\[
 \#\{x:4r_x>s\}+1\ge\#\{\text{marked sites}\}.
\]

In particular, `k+2` marked sites yield at least `k+1` omissions of rank
strictly greater than `s/4`. This is a theorem about actual integer matrices
and their reduced row spans, not an assumed rank inequality.

## Application boundaries

For gradient matrices of tuple locators, the intended coefficients satisfy

\[
 R=(s+1)!\prod_{j=0}^s\binom sj.
\]

Taking `A=2sR` meets the local theorem's height condition for every `s>=1`.
The [gradient argument](dyadic-gradient.md) uses
`lambda(u)=u(y(u)-f(u))/L_{A_0}(u)` and `u=c*tau`, so its omission derivative
has exactly the form `D_x`. The claims that this derivative belongs to the
reduced expansion-row span and that the entries are bounded by `R` remain
mathematical inputs to the present formalization. They are not Lean axioms.

The surrounding dyadic application has `n=2^ell`, `k=n/d` for
`d` in `{2,4,8,16}`, prime `p` with `n | p-1`, and arbitrary positive
interleaving width. Its characteristic-transfer argument still imposes
`p>H^(M/2)`, where `M|n` is a power of two and
`H=(2s)! A^(2s)`. Primitive normalization does **not** remove that separate
condition. Reducing `A` from `4sR` to `2sR` reduces the norm cutoff
by the exact factor `2^(sM)`, if the surrounding argument is used unchanged.
This is a written substitution into its parameters, not a formalization
of characteristic transfer.

The global written result concerns
`P=binom(n,k+1)/n`, `J=min(n,log2(p))`, and a saving
`L(k+2)<=P*2^(-Omega(J^(1/6)))`. Its exact first-failure interval is
`P*2^(-c*n^(1/6))<=floor(p/2^128)<P` for a sufficiently small absolute
positive `c` and sufficiently large dyadic `n`. Those field sizes grow
exponentially in `n`; this local result establishes no named length-`2^30`,
256-bit benchmark integer. The cyclotomic ratio estimate, its transfer,
short-power rank amplification, locator-gradient construction, geometric
count and global asymptotics are outside this Lean file. No full-prize
solution or end-to-end proof is claimed.

## Verification

The focused Lean command is

```sh
LEAN_NUM_THREADS=4 scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizePigeonhole.lean
```

It succeeds. The printed axioms of the main results are exactly
`propext`, `Classical.choice`, and `Quot.sound`. There are no new admissions
or externally asserted mathematical axioms.

The independent exact probe is

```sh
python3 scripts/probes/probe_pp26_pigeonhole.py
```

It checks 7,341 integer-kernel instances, including all 6,561 two-by-four
matrices with entries in `{-1,0,1}`; 2,640 half-rank box comparisons; and
486 bounded row lines across six separated tuples. All six tuples have
exactly one low-rank omission, so the omission tests are nonvacuous.
The prime fields are 10007, 65537 and 1000003, with primality checked by
integer trial division. Primitive witnesses are also tested in
characteristics 2, 3, 5 and 101, including cases below the height bound.
These finite checks use integers and rational Gaussian elimination only.
They are regression evidence, not proof of universal quantifiers or of
production behavior. The universal local statements are the Lean results.
