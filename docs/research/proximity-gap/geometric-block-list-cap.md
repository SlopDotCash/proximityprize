# Sharp list caps for consecutive agreements and geometric block patterns

Fix a primitive cyclic ordering of a smooth Reed–Solomon domain. At the
BLS half-rate predecessor, **at most 42 distinct messages can each agree
with one arbitrary receiver on a consecutive run of 549,453,955 sites**.
The analogous caps at the two named-prime predecessors are **12 and 12**.
All three caps are attained. These are bounds on actual messages around
one receiver, at every positive finite interleaving width, with an extra
consecutive-agreement requirement. They are not unrestricted list bounds.

A second consequence excludes seven prescribed supports at the BLS
predecessor although every proper subfamily is separately realizable.
All their triples satisfy the previous rotation-edge inequalities, for
every rotation. The new restriction uses simultaneous compatibility.

The proofs below are written. Lean verifies the nonvanishing of every
geometric-locator coefficient, the resulting Vandermonde annihilator
certificate, the polynomial chain identities and selected production
arithmetic. The dual-code argument, exact ranks, support combinatorics,
and full list-cap theorems are not yet formalized end to end.

## 1. Exact rank of geometric locator spaces

Let `F` be any field, `z` have order `n`, and `a` be nonzero. For integers
`s` and `0≤b≤M<n`, put

$$
 P_{s,b}(X)=\prod_{r=0}^{b-1}(X-a z^{s+r}),\qquad
 V_{s,b}=P_{s,b}\,F[X]_{\le M-b}.
$$

For any finite collection of blocks, including overlapping blocks,
unequal lengths and blocks crossing the cyclic origin, define

$$
 T=\bigcup_i\{s_i-j\pmod n:0\le j\le M-b_i\}.
$$

Then the **exact rank formula** is

$$
 \boxed{\dim\sum_i V_{s_i,b_i}=\min(M+1,|T|).}                 \tag{1}
$$

This extends the previous [full-column-rank certificate](geometric-block-compatibility.md#4-more-than-three-blocks-a-written-full-column-rank-theorem):
it also determines the deficient and full-row-rank cases, and allows
unequal and overlapping blocks. No large determinant or transfer from
characteristic zero is used.

### Proof

First write `Q_M(X)=∏_{r=0}^{M-1}(X-z^r)=∑c_j X^j`. The endpoint identity

$$
 Q_M(zX)(zX-z^M)=z^M(zX-1)Q_M(X)
$$

gives, for `1≤k≤M`,

$$
 (z^k-z^{M+1})c_{k-1}=z^M(z^k-1)c_k.                         \tag{2}
$$

Starting from `c_M=1`, this proves every `c_j≠0`, since `M<n`.
This is Lean's `coefficient_ne_zero`, not an assumed Gaussian-binomial
formula. Thus the coefficient columns of `P_{s,M}` are nonzero diagonal
scalings of `(1,a z^s,…,(a z^s)^M)`, with their rows reversed. Distinct
starts have Vandermonde rank up to `M+1`. Lean's
`rotated_locator_separates` checks the equivalent row-annihilator
statement for more than `M` distinct parameters.

For `e=M-b`, the `e+1` long locators

$$
                     P_{s-j,M},\qquad 0\le j\le e,            \tag{3}
$$

are divisible by `P_{s,b}`. Their cofactors have left roots
`s-j,…,s-1` and right roots `s+b,…,s+M-j-1`.
Evaluate these cofactors at `a z^{s-r}`, successively for `r=1,…,e`.
All columns with `j≥r` vanish, while column `j=r-1` is nonzero:
the furthest possible root is exactly `M` exponent steps away, and
`M<n`. This triangular evaluation forces the first `e` coefficients
of any relation to vanish. The last cofactor is nonzero, so its
coefficient vanishes too. Hence (3) is a basis of `V_{s,b}`.
Taking the union of these bases and applying Vandermonde proves (1).

The order guard is essential to this proof and its coefficient
conclusion. At `M=n`, the locator is `X^n-1`; its scalar rotations
span at most two dimensions. The replay includes this failure over
the actual prime fields.

## 2. The dual-code calculation

On `N` distinct sites `x_j`, let `W` be the evaluations of polynomials
of degree at most `d<N-1`. Set `M=N-d-2`. The standard dual description is

$$
 W^\perp=\{(\omega_j R(x_j))_j:\deg R\le M\},\qquad
 \omega_j=\Bigl(\prod_{k\ne j}(x_j-x_k)\Bigr)^{-1}.            \tag{4}
$$

For completeness, orthogonality is the coefficient of `X^{N-1}` in
Lagrange interpolation of a product of degree at most `N-2`.
Both sides have dimension `N-d-1`, proving equality.

Let `E_i` be the coordinate subspace supported on an allowed error set
`B_i`. A receiver has a qualifying message on the complement of `B_i`
precisely when it belongs to `W+E_i`. Therefore

$$
 \left(\bigcap_i(W+E_i)\right)^\perp
       =\sum_i(W^\perp\cap E_i^\perp).                         \tag{5}
$$

Under (4), the summand consists of polynomials divisible by the locator
of `B_i`. Nonzero diagonal weights do not affect ranks. Formula (1)
therefore computes these simultaneous receiver spaces when the allowed
error sets are geometric intervals. This is ordinary finite-dimensional
duality; it does not assume the receiver is polynomial.

## 3. A sharp bound for consecutive-hit messages

Let `0≤D<t≤n`, `g=t-D≥2`, and `h=n-D-1`. Fix a primitive rotation `z`.
For every receiver on the entire smooth coset, the number of distinct
degree-at-most-`D` messages having **some** consecutive run of at least
`t` agreements in this ordering is at most

$$
                 \boxed{\max\left(1,
                   \left\lfloor\frac{n-D-2}{g-1}\right\rfloor\right).} \tag{6}
$$

The start of the run can depend on the message. Additional agreements
outside the selected run are allowed.

Choose one length-`t` run per message. Its complement is an error interval
of length `e=n-t`; denote its start by `s_i`. Distinct messages cannot
have starts fewer than `g` cyclic steps apart: their selected agreement
runs would overlap in more than `D` sites. Thus the cyclic gaps between
successive starts are at least `g`.

In (4), `M=n-D-2`, and the shortened dual space at this interval is
`P_{s_i,e} F[X]_{≤g-2}`. Its shifted starts in (1) are

$$
                    s_i-g+2,\ldots,s_i,
$$

exactly `g-1` sites. These short intervals are pairwise disjoint.
For a list of size `L`, (1) and (5) give rank `min(h,L(g-1))`.
If `L(g-1)≥h`, the receiver lies in `W`. Since `t>D`, it then has only
one qualifying message. Every list with `L≥2` must consequently satisfy
`L(g-1)<h`, which proves (6).

For vector-valued messages, apply (4)-(5) to each receiver coordinate.
The pairwise root argument still separates distinct vectors, and
full rank makes every coordinate a codeword. Thus the same upper bound
holds at every positive finite width.

### Explicit sharpness at the production predecessors

Put `L=floor((n-D-2)/(g-1))`. The following sufficient conditions hold
in all three rows below:

$$
       L\ge2,\qquad (L-1)g<e,\qquad (L-1)g\le t.              \tag{7}
$$

Choose error intervals `E_i=[ig,ig+e-1]` for `0≤i<L`, without wrapping;
let `H_i` be their complements. The last two inequalities in (7) ensure
that the intervals fit and all overlap. Adjacent hit sets have
`|H_{i-1}∩H_i|=t-g=D`.
Let `A_i` be the monic locator of that intersection. Define

$$
 f_0=0,\qquad f_i=\sum_{j=1}^i A_j\quad(1\le i<L).            \tag{8}
$$

For `i<k`, the set `H_i∩H_k` lies in every intermediate adjacent
intersection: the union of the two endpoint error intervals contains
all intermediate error intervals. Thus every summand of `f_k-f_i`
vanishes on `H_i∩H_k`. The messages prescribe consistent receiver values
wherever their marked hit sets overlap. Define the receiver by these
values, and arbitrarily elsewhere. Each message has its `t` marked hits.
Their coefficients at degree `D` are `0,1,…,L-1`, so they are distinct
in each actual prime below. Lean checks the degree, coefficient and
nested-root identities of (8).

The same existence argument works over any field admitting the domain:
choose `L` distinct coefficients `α_i`, with `α_0=0`, and replace `A_i`
by `(α_i-α_{i-1})A_i`. Such coefficients exist since the field has at
least `n+1` elements. This general scaling is written, not formalized.
Embedding the scalar construction in one coordinate gives sharpness
at every positive width.

Here `n=2^30` and `D=536870911`.

| Predecessor | Required hits `t` | Exact maximum for a fixed primitive ordering | Dual slack `h-L(g-1)` | Common error interval in (8) |
|---|---:|---:|---:|---:|
| P1 | 578816246 | 12 | 33526904 | 33526893 |
| P2 | 578814772 | 12 | 33544592 | 33544581 |
| BLS | 549453955 | 42 | 8383106 | 8383065 |

A rotation and its inverse have the same consecutive subsets. There are
`φ(2^30)/2=2^28` primitive orderings up to reversal. Consequently at most
**11,274,289,152** messages at the BLS predecessor can have such a run
in *any* primitive ordering, for one fixed receiver. The corresponding
union bound is 3,221,225,472 at each named predecessor. The latter exceeds
the named budgets, so it does not establish their safety. No structural
claim says that an arbitrary qualifying message must have a long run.

## 4. Missing-block caps and minimal simultaneous obstructions

Take `m≥3` disjoint geometric blocks `B_i`, each of size `b`, and a
disjoint common core `C` of size `c`. Assume `mb+c≤n`, `2≤g≤b+1`, and

$$
 t=c+(m-1)b,\qquad D=t-g\ge0.
$$

The marked support with label `i` is `C` together with every block
except `B_i`. For one receiver, the exact maximum number of distinct
messages hitting supports of this form is

$$
                \boxed{\min\left(m,\left\lceil\frac b{g-1}\right\rceil\right).} \tag{9}
$$

This is a maximum over receivers; every receiver satisfies the bound.
For a chosen subfamily of `q≥2` labels, the vector space of compatible
receiver values on the union of the blocks, modulo common polynomial
receiver values, has dimension

$$
                         \max(0,b-(q-1)(g-1)).                 \tag{10}
$$

To prove this, first remove the common core: subtract one message and
divide by its locator. The reduced degree is
`d=D-c=(m-1)b-g`; the block union has `N=mb` sites.
Now `M=N-d-2=b+g-2<n`. Each shortened dual space in (5) is
`P_{s_i,b} F[X]_{≤g-2}`. The corresponding shifted-start intervals
have length `g-1≤b` and are disjoint, because the original equal-length
blocks are disjoint. Their sum has rank `min(b+g-1,q(g-1))`.
Subtract this from `dim W^⊥=b+g-1` to obtain (10).

Each selected message is uniquely determined by its marked hits, since
`N-b>d`. If two selected messages coincide, their disjoint error sets
force the receiver on the block union to equal that common polynomial;
then all selected messages coincide. Thus every nonzero class in (10)
produces `q` pairwise distinct messages. Conversely zero dimension
forces equality. Multiply reduced differences by the core locator to
restore the original parameters. This proves both sides of (9), over
the original field, without a genericity assumption.

At `b=(m-1)(g-1)`, all `m` supports cannot be realized by distinct
messages, but **every proper subfamily** can be. At `b+1`, reducing
the core by `m-1` to preserve `t`, a one-dimensional nonzero quotient
realizes all `m` messages. Extra unmarked hits are allowed.

At the BLS predecessor the last forbidden configurations are:

| Number `m` of marked supports | Block size `b` | Common core `c` | Pair intersection `t-b` | Sharp local cap |
|---|---:|---:|---:|---:|
| 4 | 37749129 | 436206568 | 511704826 | 3 |
| 5 | 50332172 | 348125267 | 499121783 | 4 |
| 6 | 62915215 | 234877880 | 486538740 | 5 |
| 7 | 75498258 | 96464407 | 473955697 | 6 |

For seven supports, the shortened dual coefficient space has dimension
**88,081,301**. Formula (1) proves its required rank without constructing
that matrix. Increasing the block size to 75,498,259 and decreasing the
core to 96,464,401 permits seven genuine messages at the same `t`.

For a selected triple, the common marked core includes the other
`m-3` blocks, and the three pair-only sets are its three omitted blocks.
The previous determinant budget is `2(2b-g)-2`. For every rotation the
number of marked internal edges is at most `3b`. All four new BLS rows
have `b≥2g+2`, so

$$
                         3b\le4b-2g-2.
$$

Hence every triple passes those inequalities automatically, independently
of placement or rotation. This is a higher-order obstruction that cannot
be recovered solely from the individual triple edge budgets. It also
shows that separate realizability of all proper subfamilies does not
imply simultaneous realizability: the receivers for the proper
subfamilies may differ.

The analogous four-support last forbidden blocks at P1 and P2 have
sizes 125,836,002 and 125,831,580, cores 201,308,240 and 201,320,032,
and pair intersections 452,980,244 and 452,983,192. Both have local
cap three. The replay includes all these substitutions.

## 5. Validation and remaining obstacle

Run the following commands from the repository root.
```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/GeometricBlockVandermonde.lean
python3 -B scripts/probes/probe_geometric_block_list_cap.py
```

The Lean checks print only `propext`, `Classical.choice`, and `Quot.sound`.
The standard-library replay uses exact modular integers. It checks
unequal overlapping locator ranks and their independent triangular
bases, original simultaneous-message equations, the weighted dual
orthogonality, actual-prime compatible proper families and boundary
families, and independently decodes every interval of constructed sharp
receivers. The production matrices and lists are not enumerated.
Small-field computations are controls; the uniform conclusions follow
from the proofs above.

The new caps concern very structured actual agreement sets. There is
no theorem forcing an over-budget arbitrary list to contain many such
sets, or to contain one of the excluded missing-block configurations.
The scattered-support population, the unrestricted half-rate
predecessor, dimension 134, and the other rate thresholds remain open.
The named-prime and BLS predecessor substitutions are distinct benchmark
rows, not a claimed exact answer throughout the BLS-to-256-bit regime.
