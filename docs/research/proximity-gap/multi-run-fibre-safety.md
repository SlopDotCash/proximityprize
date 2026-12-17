# Sparse runs, interlaced fibres, and a quantitative obstruction

At the BLS half-rate pole-palette predecessor, one arbitrary received word
has at most

$$
 V=124993774531172359980404791003093379865
   < B=154095187621958656428822154526901524485                 \tag{1}
$$

messages in the following union of classes, at every positive finite
interleaving width:

* At some dyadic fibre size, in some primitive quotient ordering, the
  message has enough **fully agreeing fibres** within eight cyclic
  intervals, with at most 100,000 omitted original sites charged as
  whole fibres. The precise rounding and envelope requirement are below.
* At some dyadic quotient of size at most 128, the message has enough
  fully agreeing fibres, with **arbitrary** quotient support.

The bound is less than 81.12% of the BLS budget. The receiver need not be
invariant under a power map. At fibre size one the first class allows
arbitrarily placed holes in eight intervals. Larger fibres admit many
interlaced copies of those intervals in the original cyclic order.

This is a finite bound on actual messages around one receiver, but it
**does not bound the unrestricted list**. The earlier near-budget
construction supplies one receiver with at least

$$
 26655068453954528731481515394773462812                       \tag{2}
$$

messages outside this entire union. Thus a proposed proof that all
production lists have this geometry is false, even with every dyadic
scale and primitive ordering available. The example is below budget;
it is not a counterexample to predecessor safety.

The new algebraic result is an exact rank formula for full-fibre
geometric locator spaces, including unequal, overlapping blocks and
arbitrary arity. Lean proves the residue-wise relation identity and the
localized support-packing theorem used here. Endpoint covering, rank
and duality applications, the full structured list theorem, and the
construction behind (2) are **written proofs**, not end-to-end Lean
statements. The full-fibre equivalence itself is prior work.

## 1. Sparse support packing in any cyclic ordering

Let a code be evaluated at `n` distinct field elements. Its messages
are vectors of polynomials of degree at most `D`; their width is any
fixed positive integer. Fix `D<t≤n` and put `g=t-D`. Choose any cyclic
ordering of the sites, not necessarily a multiplicative ordering.
A qualifying message has a marked set `H` of exactly `t` true agreements
contained in a cyclic union `K` of at most `r` intervals, with
`|K|≤t+s`. Assume `r≥1` and `0≤s<g`.
Additional agreements anywhere are allowed. The holes `K\H` need not
have any geometric structure.

Choose positive integers `C,w,b` such that

$$
 n\le bw,\qquad C r(w-1)\le2(g-s)(C-1).                     \tag{3}
$$

Then the number of distinct qualifying messages satisfies

$$
                 L\le 2C\binom{b+2r-1}{2r}.                \tag{4}
$$

This theorem is field-uniform. The structured restriction, rather than
any property of a large prime, allows a bound far below the ordinary
pairwise-support bound. It is not a new unrestricted bound beyond
Johnson.

### Endpoint covering and the local Plotkin bound

Partition the cyclic indices, represented as `0,…,n-1`, into at most
`b` consecutive cells of at most `w` sites. The indicator of `K` changes
at at most `2r` positions. Pad its transition multiset to length `2r`
with repeated pairs at position zero. Its signature consists of its
value at site `n-1` and the sorted multiset of the cells containing its
padded transitions. There are at most `2 binom(b+2r-1,2r)` signatures.
Empty cells, if needed for this upper bound, add no patterns. Empty and
full envelopes are covered by the phase and paired dummy transitions.

For one signature let `U` be the union of the indicated cells with the
last site of each cell removed. Thus `u=|U|≤2r(w-1)`. Two envelopes of
that signature have the same indicator outside `U`: at the end of each
cell all transitions in that cell have occurred, and their parity is
fixed by the signature. The initial phase handles the wrap at zero.
Every marked `H` differs from this common outside pattern at at most
`s` sites.

Two distinct messages have at most `D` common marked hits. Indeed,
some coordinate polynomial differs and has at most `D` roots. Their
binary marked supports therefore have Hamming distance at least `2g`.
Their outside distance is at most `2s`, so their restrictions to `U`
have distance at least `2(g-s)`.

For `L_0` such restrictions, count unordered pair distances. Each binary
coordinate contributes at most `L_0^2/4`. Consequently

$$
 \binom{L_0}{2}\,2(g-s)\le uL_0^2/4,
 \qquad L_0(4(g-s)-u)\le4(g-s).                             \tag{5}
$$

The latter also holds for `L_0=0`. Condition (3) implies
`C(4(g-s)-u)≥4(g-s)>0`, hence `L_0≤C`. Summing over signatures proves
(4). The proof uses the standard binary Plotkin inequality; the sparse
endpoint covering supplies its small effective coordinate set.

`SparseRunPacking.localized_plotkin` and `localized_cap` formalize
(5), the outside-distance loss, and the resulting integral cap. The
signature definition and numerical budgets are formal; the mapping
from cyclic envelopes to signatures and the RS application are written.
The test includes equality in (5), wrapping intervals, full/empty
patterns, repeated endpoints, and the failure when `s=g`.

## 2. Exact ranks after full-fibre lifting

Let `z` have order `n`, `a≠0`, `d|n`, and `q=n/d`. The map `x↦x^d`
sends the smooth coset `a μ_n` onto `a^d μ_q`; each fibre has `d`
distinct sites. A quotient geometric locator is

$$
 P_{s,b}(Y)=\prod_{j=0}^{b-1}(Y-a^d(z^d)^{s+j}).
$$

Its lift `P_{s,b}(X^d)` is exactly the locator of the complete fibres
over that quotient block. In the original cyclic ordering these sites
are `d` translates of the block, spaced by `q` exponents.

Fix `0≤M<n` and any finite indexed family `(s_i,b_i)`, `0≤b_i≤q`.
A summand with `db_i>M` is zero. For `0≤r<d` with `r≤M`, set

$$
 M_r=\left\lfloor\frac{M-r}{d}\right\rfloor,\qquad
 T_r=\bigcup_{i:b_i\le M_r}
        \{s_i-j\pmod q:0\le j\le M_r-b_i\}.
$$

Then

$$
 \boxed{\dim\sum_i P_{s_i,b_i}(X^d)F[X]_{\le M-db_i}
       =\sum_{0\le r<d,\ r\le M}\min(M_r+1,|T_r|).}        \tag{6}
$$

**Proof.** Split each cofactor uniquely into residue classes of its
exponents modulo `d`. Multiplication by a polynomial in `X^d`
preserves those classes. In residue `r` the resulting space is exactly
`Σ_i P_(s_i,b_i)(Y) F[Y]_(≤M_r-b_i)`, and different residues are in
direct sum. Since `M_r<q`, the
[geometric locator rank theorem](geometric-block-list-cap.md#1-exact-rank-of-geometric-locator-spaces)
computes its dimension as the corresponding summand in (6).

`FibreRunDescent.assemble_coeff` proves coefficient extraction and
`assemble_eq_zero_iff` proves independence of the residues. The theorem
`lifted_relation_iff` splits an arbitrary relation among the lifted
locator multiples into exactly its quotient relations. These are
formal polynomial identities over every field. The degree-truncated
dimension formula (6) uses written linear algebra and the earlier
written exact rank theorem. No production matrix is enumerated.

For example, the earlier all-but-one-block configuration lifts with no
loss of its high-arity obstruction. On a quotient take `m` disjoint
equal geometric blocks of length `b`, a disjoint common marked core of
size `c`, quotient dimension `k_q`, and
`t_q=c+(m-1)b`, `g_q=t_q-k_q+1`, `2≤g_q≤b+1`.
Assume `0≤c≤k_q-1` and the blocks and core fit the quotient. At original
dimension `d k_q`, the exact maximum over receivers for these `m`
labelled supports is

$$
                  \min(m,\lceil b/(g_q-1)\rceil).           \tag{7}
$$

For `h≥2` selected labels the compatible scalar receiver space modulo
common polynomial receiver values has dimension

$$
                    d\max(0,b-(h-1)(g_q-1)).                \tag{8}
$$

Here receiver values are considered on the union of the blocks after
removing the common core. Divide message differences by the core
locator and split residues. Apply the earlier quotient duality
calculation to each residue. Zero dimension forces all messages equal;
any nonzero class gives distinct messages, because two equal messages
with disjoint omitted blocks force the receiver to be that polynomial.
This proves (7)-(8), including sharpness, over the same field. For
vector width `v`, (8) is multiplied by `v`, while (7) is unchanged.

At `d=2^20`, the BLS half-rate parameters give `q=1024`, `k_q=512`,
`t_q=525`, `g_q=14`. Take `m=7`, `b=78`, `c=57`. Seven such
interlaced supports cannot all be realized by distinct messages,
although every proper subfamily can be realized separately. Raising
`b` to 79 and reducing `c` to 51 preserves `t_q` and admits all seven.
The required hits are `525d=550502400`, above the predecessor target.
These supports have millions of separated components in the original
order. Proper subfamilies may use different receivers. This is a
lifted application of the earlier sharp obstruction, not an exclusion
of all seven-message lists.

## 3. An arbitrary receiver descends on complete fibres

Write `k=d k_q`. Every degree-below-`k` polynomial uniquely has the form

$$
                  f(X)=\sum_{r=0}^{d-1}X^r A_r(X^d),
                  \qquad\deg A_r<k_q.                      \tag{9}
$$

For each quotient point `y`, interpolate the receiver values on its
`d`-point fibre by a polynomial of degree below `d`, with coefficients
`b_r(y)`. Equality at all `d` sites is equivalent to
`A_r(y)=b_r(y)` for every `r`, since a degree-below-`d` polynomial
cannot have `d` distinct roots unless it is zero. Thus full-fibre
agreement becomes vector-valued agreement on the quotient. Width `v`
becomes width `dv`; no invariance of the receiver or message is assumed.

This equivalence and residue reassembly are prior work in
[CarbonListSmoothFoldedRigidity](../../../ArkLib/Research/ProximityGap/Frontier/CarbonListSmoothFoldedRigidity.lean)
and its [note](carbon-list-smooth-folded-rigidity.md).
`FibreRunDescent` reproves the evaluation, degree and fibre equality
identities with minimal imports to support the new relation theorem;
it does not claim a new descent principle.

Complete fibres are essential. On one fibre, the locator of `d-1`
sites matches the zero receiver there but not at the remaining site;
its residue vector is nonzero. More generally `t` arbitrary agreements
force only `max(0,t-(d-1)q)` complete fibres. Already at `d=2` this is
far below the quotient degree dimension at the production parameters.
So (9) gives no automatic descent of an arbitrary high-agreement list.

## 4. Production certificates and all-scale union

Use the BLS scalar prime, `n=2^30`, `k=536870912`, `D=k-1`, and
`t=549453955`, hence `g=12583044`. This is the predecessor agreement
count of the **written** [pole-palette failure](pole-palette.md):
first failure at most 524287870. It is distinct from the weaker
formal failure bound in the current benchmark table.

Direct applications of (3)-(4) give:

| Class | `r` | `s` | `C` | `w` | Cells `b` | Total cap |
|---|---:|---:|---:|---:|---:|---:|
| One fixed cyclic order | 10 | 1000000 | 20 | 2200779 | 488 | 14164902005916790669571168556019602000 |
| Any primitive order | 8 | 100000 | 17 | 2937187 | 366 | 62491304247860788828667370756322099200 |
| Any primitive order | 7 | 5000000 | 15 | 2022146 | 531 | 15512448035941856323163131640587223040 |

A primitive rotation and its inverse define the same interval family.
There are `n/4` orderings up to this reversal; cyclic starting points
already vary within one ordering and cause no extra factor. The first
row does not require a smooth domain. Each row is below `B`.

For the all-scale theorem choose `d=2^j`, `0≤j≤29`, and set

$$
 q=n/d,\quad k_q=k/d,\quad t_q=\lceil t/d\rceil,\quad
 s_q=\lfloor100000/d\rfloor,\quad
 w_q=\lceil2937187/d\rceil,\quad g_q=t_q-k_q+1.
$$

The precise first class in (1) consists of messages with a set of
exactly `t_q` fully agreeing fibres contained in a union of at most
eight quotient intervals of total size at most `t_q+s_q`, for at least
one scale and primitive ordering. Omitted fibres may lie anywhere
inside this envelope. This charges at most `d s_q≤100000` original
sites. It does **not** allow one arbitrary missing physical site to
count as a full fibre.

For every scale the following exact inequalities hold:

$$
 s_q<g_q,\quad q\le366w_q,\quad
 17\cdot8(w_q-1)\le2(g_q-s_q)16.                            \tag{10}
$$

For example, `w_q-1=floor((2937187-1)/d)` and
`g_q-s_q≥(g-100000)/d`, which preserve the local price. The ceiling
inequality `q≤366w_q` follows from `n≤366·2937187`.
Lean also checks all 30 integer instances directly. There are
`max(1,q/4)` primitive quotient orderings up to reversal; the maximum
handles `q=2`. Their total over these scales is exactly `n/2`.
The quotient theorem at width `dv`, (4), and a union bound yield

$$
 U=(n/2)\,17\cdot2\binom{381}{16}
  =124982608495721577657334741512644198400.                   \tag{11}
$$

Multiple appearances of a message only make this upper bound larger.
Scales `d>k` add no new qualifying messages: they require agreement on
the entire original domain and are already covered at scale one.
For comparison, applying the sharper earlier one-run theorem on each
quotient gives a total one-run cap of 22548572972 over the same scales
and orderings, with no holes.

For quotient sizes at most 128, interval geometry can be dropped
entirely. Distinct vector messages cannot agree with the receiver on
the same `k_q`-subset. Counting such subsets gives the elementary bound

$$
             L_q\le\left\lfloor
                  \binom q{k_q}/\binom{t_q}{k_q}\right\rfloor. \tag{12}
$$

There is no ordering factor for this arbitrary-support count.
For `q=128,64,32,16,8,4,2`, the caps respectively are
`11166035450782323014515425536774150`, `55534064877048198`,
`35357670`, `1430`, `14`, `2`, `1`. Their sum is
`11166035450782323070049490449181465`. Adding this to (11)
proves (1), even though the classes overlap. This uses the old descent
and ordinary interpolation packing; the all-scale union with the new
sparse-run class is the additional production certificate.

## 5. An actual production family outside the entire class

The [earlier dyadic pullback construction](dyadic-norm-carry-fibres.md)
uses the existing pole-palette histogram on the half-length domain,
then substitutes `X^2`. Selecting the 15650 most populous difference
vectors gives total population

$$
 N=38822103804192483510242894437853911725176.
$$

One common locator class contains at least

$$
 M=\lceil N/256\rceil=151648842985126888711886306397866842677
$$

distinct messages, each with at least
`2(131·2^21-1+floor(2^21/(2·15650)))=549453956` agreements.
Choose exactly `M` of them. The earlier written polynomial construction
supplies one actual BLS receiver for these messages; this is not an
abstract support family. The new probe replays the attributed
histogram and top-population count exactly. It does not enumerate the
production messages or formalize the histogram computation in Lean.

At most `V` of those messages can belong to the class of (1), so at
least `M-V` lie outside it. This is exactly (2), and exceeds 17.29% of
`B`. Outside the eight-run class alone there are at least
`M-U=26666234489405311054551564885222644277` messages, more than 17.3%
of `B`. Thus even the all-scale geometric cover leaves a substantial
actual population to control. Earlier restricted-family obstructions
such as [reserved fibres](pp26-orbit.md) did not count the complement
of this enlarged eight-run, sparse-hole, all-scale class.

The local packing argument uses only pairwise distances after adding
geometry; it cannot bypass the unrestricted support barriers in
[the no-go filter](surveys/2026-11-27-no-go-map.md#8-a-filter-for-new-proposals).
Formula (6) adds exact high-arity information for interlaced block
locators. A missing step is to force an appropriate full-rank
configuration, or otherwise price the scattered-support remainder,
in every over-budget actual list. The existence of the family above
rules out replacing that step with universal membership in this class.

## 6. Formal scope and reproducibility

The new files are:

* [SparseRunPacking.lean](../../../ArkLib/Research/ProximityGap/Frontier/SparseRunPacking.lean):
  localized Plotkin inequality, integral class cap, signature-count
  expression, production arithmetic, and complement-count arithmetic.
* [FibreRunDescent.lean](../../../ArkLib/Research/ProximityGap/Frontier/FibreRunDescent.lean):
  residue coefficient extraction, zero and relation equivalences,
  fibre evaluation and degree identities, and all-scale/coarse-support
  integer certificates.
* [Exact replay](../../../scripts/probes/probe_multi_run_fibre_safety.py):
  exhaustive cyclic masks and sparse holes, exact maximum-clique checks,
  independently multiplied fibre locators, lifted rank matrices,
  original simultaneous-message equations, arbitrary receiver fibre
  interpolation, puncture failures, and production counts.

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SparseRunPacking.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FibreRunDescent.lean
python3 -B scripts/probes/probe_multi_run_fibre_safety.py
```

The Lean statements print only `propext`, `Classical.choice`, and
`Quot.sound`. Tests use exact integer and modular arithmetic, including
both named primes and the BLS prime; no characteristic transfer is
inferred from small fields. Endpoint covering and the full structured
list theorem remain written, as does the old production construction.
The all-scale certificate is not a formal theorem of unrestricted
prize safety. No MCA or unrestricted list cutoff is improved here.

The production substitutions use the BLS scalar prime. The bounds on
the [full list](grand-list-experiments.md) also need to cover messages
outside these classes.
