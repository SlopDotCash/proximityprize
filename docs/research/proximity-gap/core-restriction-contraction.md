# Fixed-receiver consistency contracts the remaining dimension

[Sampling only from a given family](family-multiplier-floor.md) can behave
differently. The contraction here uses uniform random supports.

At the production length `n=2^30`, the abstract families in the
[determinant and cropping barrier](sunflower-determinant-barrier.md) can
be chosen with a further constraint. For each allowed agreement count,
**2,048 selected supports force every compatible scalar receiver to be a
single global degree-below-`k` polynomial**. Consequently all their local
messages are equal. These supports cannot be part of a realization with
distinct messages at one receiver, although they pass all the earlier
intersection and shifted determinant tests through order `k-2048`.

The same choice works simultaneously over every prime field of order
below `2^256` admitting the production domain, every primitive root used
to label that domain, and every nonzero coset scale. This includes the
two named primes and the BLS12-381 scalar field. The assertion concerns
selected, nested crops, not arbitrary crops or all families passing the
earlier tests.

This is a written unconditional existence and counting theorem. It does
**not** improve an unrestricted LIST or MCA cutoff. Its new ingredient
is a quantitative bound on the fixed-receiver compatibility space,
rather than a criterion that simply asks whether that space has full
constraint rank.

## A core-completion contraction for any MDS code

Let `F` be any field and let `C` be an `[n,k]` linear MDS code in `F^n`,
with `k<n`. Thus restriction of `C` to any `k` coordinates is an
isomorphism onto `F^k`. Fix `k<=t<=n`. Let `V` be any linear receiver
space containing `C`, of dimension `k+d`. For a `t`-set `T`, put

$$
 V_T=\{w\in V:\text{ there is }c\in C\text{ with }w|_T=c|_T\}.
$$

The same receiver vector occurs throughout this definition. In
particular, it cannot be chosen independently for different supports.
Then

$$
 \boxed{\quad
 \frac1{\binom nt}\sum_{|T|=t}(\dim V_T-k)
 \ \le\ \frac{n-t}{n-k}\,d .\quad}                 \tag{1}
$$

Here and below all averages are finite rational averages. No assumption
on field size, characteristic, or generic evaluation points is needed.

**Proof.** Write `L_T:V -> F^T` for restriction. Since `C` restricts
injectively to `T`, the preimage of `L_T(C)` has dimension

$$
 \dim V_T=\dim\ker L_T+k
          =\dim V-\operatorname{rank}L_T+k.          \tag{2}
$$

Choose a uniform `k`-set `K`, then a uniform `t`-set `T` containing `K`.
Each `t`-set has the same number `binom(t,k)` of such cores, so the
marginal distribution of `T` is uniform. The coordinate functionals
indexed by `K` are linearly independent on `V`: any relation would
restrict to a relation on `C`, where restriction to `K` is surjective.
All `n` coordinate functionals span `V*`, since they separate vectors
of the subspace `V` of `F^n`. Extend the `k` functionals at `K` to a
basis of `V*` by exactly `d` additional coordinates, indexed by a set
`B_K` disjoint from `K`.

For every `T` containing `K`, the observed functionals at
`K union (B_K intersect T)` are independent. Therefore

$$
 \operatorname{rank}L_T\ge k+|B_K\cap T|,
 \qquad \dim V_T-k\le |B_K\setminus T|.             \tag{3}
$$

Each of these `d` additional coordinates is omitted by a uniform
extension of `K` with probability `(n-t)/(n-k)`. Average (3) over the
extensions and then over the cores. This proves (1). Equivalently,
without probability notation, the exact count behind the proof is

$$
 \sum_{\substack{|T|=t\\K\subseteq T}}|B_K\setminus T|
   =d\binom{n-k-1}{t-k}.
$$

Double-count the pairs `K subset T` and cancel `binom(t,k)` to get
`(n-k) sum_T(dim V_T-k) <= binom(n,t)(n-t)d`.

The MDS property is used to make **every** `k`-set an eligible core.
For Reed–Solomon evaluation of degree-below-`k` polynomials at any
`n` distinct field points, ordinary interpolation supplies this property.

## Iteration constrains all receivers at once

Let `T_1,...,T_m` be independent uniform `t`-subsets. Start with
`V_0=F^n` and iteratively impose consistency:

$$
 V_j=\{w\in V_{j-1}:w|_{T_j}\in C|_{T_j}\},\qquad
 d_j=\dim V_j-k.
$$

Every `V_j` contains `C`. Conditional on all earlier supports, (1)
applies to the now fixed space `V_{j-1}`. With `c=(n-t)/(n-k)`,

$$
 \mathbb E d_m\le (n-k)c^m,
 \qquad
 \Pr[V_m\ne C]\le(n-k)c^m.                         \tag{4}
$$

The second inequality uses `d_m>=1` whenever `V_m!=C`.
This counts **all possible receivers simultaneously** through a
dimension; there is no union bound over `|F|^n` words. For finite or
infinite fields alike, the number of ordered `m`-tuples of `t`-sets
admitting any compatible receiver outside `C` is at most

$$
             \binom nt^m (n-k)c^m.                 \tag{5}
$$

When `V_m=C`, any compatible receiver is a codeword. Since `t>=k`,
each local codeword agreeing with it on a support is uniquely that
same codeword. For RS codes, all the local polynomials are equal.
This is a restriction on a tuple using all `m` supports. It does not
say that a noncode receiver cannot interpolate one, or even `m-1`,
of them.

## Production statement with simultaneous field uniformity

Use the four exact crop windows from the earlier barrier:

| Rate | `k` | Allowed integer `t` |
|---|---:|---:|
| 1/2 | 536,870,912 | 706,740,225 through 736,100,352 |
| 1/4 | 268,435,456 | 471,859,201 through 501,219,328 |
| 1/8 | 134,217,728 | 304,087,041 through 333,447,168 |
| 1/16 | 67,108,864 | 203,423,745 through 232,783,872 |

For every row and every `t` in its window,

$$
 0<c\le83/96<1,\qquad (83/96)^5<1/2.
$$

Thus `m=2048`, with `floor(m/5)=409`, gives

$$
       (n-k)c^{2048}<2^{30-409}=2^{-379}.           \tag{6}
$$

For each prime `p<2^256` with `n` dividing `p-1`, and each element
`zeta` of exact order `n`, label the sites by `x_i=a*zeta^i`.
There are fewer than `2^256` choices of prime and at most `n=2^30`
choices of `zeta` per prime. All nonzero choices of `a` give the same
code subspace in these indexed coordinates, since replacing `f(X)`
by `f(aX)` is an invertible change of polynomial coefficients.
There are four rates and fewer than `n` allowed sizes per rate.
The union bound using (6) is consequently strictly below

$$
        2^{256+30+2+30-379}=2^{-61}.                \tag{7}
$$

No estimate of the number of primes is needed. This assertion ranges
over prime fields, not all extension fields or all arbitrary grids at
once. The single-code estimate (4) does apply to any fixed injected
grid over any field.

## Coupling with the almost-full-order determinant barrier

We now construct the supports simultaneously with the earlier parents;
we do not condition (4) on an event that could bias the crops.
For each rate, sample the `M=2^128+1` independent Bernoulli parent sets
`S_i` with that row's density from the earlier note. Independently
sample a uniform ordering of all `n` sites for every label. Move the
elements of `S_i` to the front of that ordering, preserving the relative
orders within `S_i` and its complement, and call the result `sigma_i`.

Conditional on `|S_i|=s`, the set `S_i` is uniform among `s`-sets,
and both internal orders are uniform and independent. Each particular
permutation is obtained with probability
`1/(binom(n,s)*s!*(n-s)!)=1/n!`. Thus `sigma_i` is uniform even
conditional on its parent's size. The permutations for distinct labels
are independent. For every size `t`, take `T_i(t)` to be the first `t`
sites in `sigma_i`. For fixed `t` these supports are independent and
uniform, and for each label the supports are nested as `t` increases.

On the good parent event of the earlier theorem, every allowed size
is at most `|S_i|`. Hence every selected support is an actual crop
`T_i(t) subset S_i`. The failure probability for the four parent
events is less than `4*2^-8059`. Apply (7) to the first 2,048 labels.
Without requiring independence between the parent and contraction
events, their union failure is less than

$$
                    4\cdot2^{-8059}+2^{-61}<1.
$$

Fix an outcome outside that union. For each rate this gives one parent
family and one nested sequence of crops per label such that:

1. **Every** arbitrary crop in the stated window has pair intersections
   at most `k-1`, no sunflower triple, and satisfies all the weighted
   zero-rectangle determinant budgets for every order `2<=r<=k-2048`,
   every `r+1` distinct labels and every `r` distinct cyclic shifts.
2. For the **selected nested crops**, simultaneously for every allowed
   size, every prime field and every root/coset choice above, the first
   2,048 local consistency constraints leave exactly the RS code.
3. In particular the selected `M`-support array has no realization by
   `M` distinct degree-below-`k` messages at one scalar receiver.

The last conclusion also holds at every positive finite interleaving
width when these sets are joint agreement supports. Apply the scalar
statement separately to each receiver coordinate: every local message
equals the same global polynomial in every coordinate, hence all vector
messages coincide. No additional union over widths is needed, because
the scalar conclusion already quantifies over every receiver.

The supports themselves remain distinct by the earlier pair bound.
The conclusion is not that all families satisfying item 1 are
unrealizable. It is an existence separation showing precisely that
these determinant and sunflower tests can miss a binding coefficient
constraint even at production length and almost full determinant order.

## Explicit finite check using actual polynomial coefficients

The [exact replay](../../../scripts/probes/probe_core_restriction_contraction.py)
also contains eight literal subsets of the cyclic 128-site domain,
each of size 86, at dimension 64. Every pair meets in at most 63 sites.
Exhaustive shifted tests modulo a common translation check:

| Determinant order | Tested label/shift choices | Largest charge | Budget |
|---|---:|---:|---:|
| 2 | 7,112 | 102 | 124 |
| 3 | 560,070 | 125 | 183 |

These are the earlier weighted zero-rectangle charges, not merely
pairwise intersection tests. The test enumerates all shift sets
containing zero; translation invariance of the sum covers every shift
set. Permuting columns or labels does not change that charge.

For each support choose 64 core sites and write its Lagrange
interpolant. Each of the remaining 22 sites supplies one actual
linear equation on the receiver. Stacking the eight supports gives a
`176 by 128` matrix. Over each of the following primes its rank is
exactly 64, so its kernel is exactly the global RS code:

```
365375409332725729550921208179070755120141565953
730750818665451459101842416358141509841924915201
52435875175126190479447740508185965837690552500527637822603658699938581184513
```

Both a standalone Gaussian elimination and FLINT compute this rank.
The replay selects and verifies one primitive 128th root in each field;
this finite check does not quantify over all root choices.
As a separate representation, normalize the first local polynomial
to zero by subtracting it from every message and from the receiver.
At each site shared by multiple supports, equate the values of their
polynomials. The resulting matrix on `7*64` polynomial coefficients
has rank 448 over all three primes, checked by FLINT. Thus it forces
all normalized polynomials to zero. These equations use the same
polynomial coefficients at every site, rather than independently
assignable local row jets.

This 128-site example is a reproducible computational control. It is
not a Lean certificate, a production-size matrix computation, or a
transfer of small-length ranks to length `2^30`. The production result
is proved separately by (1)--(7).

## Boundary cases and the remaining obstacle

The contraction is sharp at its first step: for `V=F^n`, every
`t`-restriction has rank `t`, and `dim V_T-k=n-t`, equal to the
right side of (1). At `t=k`, every restriction is consistent, so there
is no contraction. For `t=n`, one restriction leaves exactly `C`.

The MDS guard cannot be dropped. Over `F_5`, take
`C={(a,b,a+b,0)}` in `F_5^4`, `V=F_5^3 times {0}`, and `t=3`.
Here `d=1`; three of the four supports leave excess dimension one
and the remaining support leaves zero. Their average is `3/4`,
larger than the proposed MDS factor `1/2`. The replay checks this
and the endpoint and equality controls exactly.

Nor can selected crops be replaced by arbitrary crops in the
global-receiver conclusion. A word with a single nonzero error is
not a degree-below-`k` codeword when `k<n`. Whenever parents have
room to avoid that site, all their crops can do so and use the zero
local polynomial. The replay exhibits this boundary at size 85 for
the eight 86-site parents. All these local messages coincide, so
this does not refute a possible stronger theorem requiring distinct
messages after arbitrary cropping; that problem remains open.

For an actual large RS list the support distribution is adversarial
and depends on one receiver. Formula (4) does not license treating
those supports as independent uniform subsets. All realizable arrays
could lie in the small exceptional class counted in (5). Turning the
new constraint into an all-center list bound therefore needs a proof
that a sufficiently large distinct-message list contains a tuple
outside that exceptional class, or a different quantitative control
of its compatibility space. Neither is proved here. No change to the
stronger applicable production LIST or MCA endpoints is claimed.

There is a concrete obstruction to directly reusing the conditional
core sampling on a true list. A `k`-site core can belong to at most one
of its distinct messages' supports, since its received values determine
that message by interpolation. For one chosen crop per message,
conditioning on an occupied `k`-core therefore pins that crop, rather
than leaving a uniform family of extensions. A useful adversarial
recurrence must retain additional information, such as the joint
coefficient constraints on multiple smaller cores. The testable invariant
here is the dimension of their common receiver space, computed by the
stacked Lagrange equations; a support-density estimate cannot substitute
for that dimension.

## Formal scope, prior work and reproduction

The [fixed-receiver Lean module](../../../ArkLib/Research/ProximityGap/Frontier/FixedReceiverRestriction.lean)
proves membership in the compatibility space, its description as
`C sup ker L`, the exact dimension identity (2), the residual-dimension
bound from observed rank, and equality with the code at zero defect.
The [core-averaging Lean module](../../../ArkLib/Research/ProximityGap/Frontier/CoreRestrictionContraction.lean)
proves the missing-coordinate count, double counting over cores,
the exact normalized inequality from core-completion witnesses,
basis completion inside a finite spanning vector family, and the
resulting average rank-defect inequality for families with every
`k`-core independent. It also proves iteration of a rational contraction
and the production rational constants. All fourteen theorems have
explicit axiom reports and use
only `propext`, `Classical.choice`, and `Quot.sound`.

The coordinate-dual application of the two modules to an arbitrary
MDS receiver space, and the probabilistic coupling and
production existence assembly above are written proofs, not an
end-to-end Lean theorem. No finite probe is promoted to a formal proof.

The compatible-space and Lagrange matrix descriptions already appear
in [forced Vandermonde](forced-vandermonde.md), along with stronger
deformation criteria for its different MCA purpose. We use those
standard linear descriptions rather than claim them as new. The
advance here is the explicit average contraction, its iterated
field-independent count, and the simultaneous production separation
from the almost-full-order determinant barrier. The proof uses
ordinary MDS information sets, extension of an independent set to a
basis, rank-nullity, and finite averaging.

Run from the repository root:

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FixedReceiverRestriction.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/CoreRestrictionContraction.lean
ulimit -v 25165824
python3 -B scripts/probes/probe_core_restriction_contraction.py
```

Besides the explicit matrices, the replay checks 812 missing-coordinate
counts, 160 receiver-subspace averages, all 784 two-support trajectories
in an eight-site example, the non-MDS counterexample, and the exact
production decay and union arithmetic. All arithmetic is integral,
rational, or modular.
