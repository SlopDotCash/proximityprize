# Family sampling can preserve millions of receiver directions

The [uniform-support contraction](core-restriction-contraction.md) does
not extend to averaging over an arbitrary actual message family. At
`n=2^30`, all four prize rates admit **more than `2^128` distinct scalar
messages at one receiver**, with every coordinate covered by an agreement
support, whose common receiver space has an explicit stationary excess
of 4,194,304 dimensions at the first three rates and 2,097,152 at the
fourth. The messages have full affine degree: subtracting any one
polynomial cannot put the entire family below degree `k-1`.

A finite propagation certificate determines the **entire** compatibility
space: its excess is exactly those numbers over **every field admitting
the domain**. Lean checks the finite certificates and their abstract
propagation rule. The written production proof uses polynomial root
counting and a decomposition retaining every residue channel. Independent
matrix calculations at both named primes and BLS check the result; no
safety transfer from a smaller code is used.

There is also a general conditioning identity. Subtracting the interpolant
on a common core and dividing by its locator preserves the excess
dimension exactly. Selecting a subfamily first can only increase it when
the ambient domain is retained.

These are obstructions to a proposed recurrence, not new list-failure
constructions or improved LIST/MCA thresholds. The examples lie at lower
agreement counts than the open safety frontier. A recurrence with stronger
hypotheses restricted to that frontier is not refuted here.

## 1. An actual-family multiplier floor

Let `D` be any injected `n`-site field grid and `C_k` its code of
polynomials of degree below `k`. Mark supports `S_i`, and suppose distinct
polynomials `f_i` agree there with **one fixed receiver** `w`. Define

$$
 V(\mathcal S)=\{v\in F^D:\ v|_{S_i}\in C_k|_{S_i}\text{ for all }i\},
 \qquad d(\mathcal S)=\dim V(\mathcal S)-k.
$$

Assume `s>=1`, `deg f_i<=k-s`, and `|S_i|>=k`. If at least two
messages are distinct, then

$$
 C_k\ \oplus\ \{q\cdot w:\deg q<s\}\ \subseteq V(\mathcal S),
 \qquad \boxed{d(\mathcal S)\ge s}.                         \tag{1}
$$

Products with a receiver are coordinatewise evaluations. The indicated
map on pairs `(p,q)` is injective; thus the direct-sum claim includes
injectivity of the multiplier evaluation.

For compatibility, on `S_i` the mixed receiver `p+q*w` agrees with the
polynomial `p+q*f_i`, whose degree is below `k`. For injectivity, suppose
`q*w=p` for one codeword `p`. On each of two distinct messages' supports,
the polynomials `q*f_i` and `p` have degree below `k` and agree at at least
`k` distinct points. Hence both equal `p` identically. Cancellation in
`F[X]` forces `q=0`, and then `p=0`. This proves (1).

The conclusion holds for any distribution on the given supports, with
arbitrary weights, repeated samples, or adaptive selection. The explicit
space in (1) is preserved by every restriction. In particular, taking it
as the current receiver space gives `d_T=d=s` for every support `T` of
the family. No bound `E d_T <= c*d` with `c<1` is possible there.
Starting instead from all receivers leaves at least these `s` dimensions
after every number of steps.

Two useful extensions have the same proof.

* If only the differences `f_i-f_0` have degree at most `k-s`, apply
  (1) to `w-f_0`. Thus common leading coefficients cannot hide degree room.
* If a function `v:D -> F*` and polynomials `g_i` with that degree room
  satisfy `w(x)=v(x)g_i(x)` on each support, apply (1) to `w/v`.
  The functions `q/v` are rational multipliers when `v` is a polynomial.
  This second extension can give many directions even when the original
  messages have full affine degree.

The first [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/FamilyMultiplierFloor.lean)
proves the actual-family dimension bound, both extensions, the injective
mixed evaluation map, and preservation of degree room under common-locator
division. These are statements about actual polynomials and one receiver,
not assumptions about a rank computed by a probe.

## 2. Common-core normalization preserves defect exactly

Let `K` be contained in every support of a selected family, with
`c=|K|<k`. For `v` in its compatibility space, let `p_K` be the unique
polynomial of degree below `c` interpolating `v` on `K`. Off `K`, put

$$
 v'(x)=\frac{v(x)-p_K(x)}{L_K(x)},\qquad
 L_K(X)=\prod_{a\in K}(X-a).
$$

A compatible polynomial `f_i` satisfies
`f_i=p_K+L_K*g_i`, with `deg g_i<k-c`. Conversely any compatible
shortened receiver `v'`, together with arbitrary `c` core values,
reconstructs a compatible `v` by this formula. The interpolation and
reconstruction are linear. Consequently

$$
 V(\mathcal S)\simeq F^K\oplus V(\mathcal S\setminus K;k-c),
 \qquad
 \boxed{d(\mathcal S)=d(\mathcal S\setminus K;k-c)}.          \tag{2}
$$

This does not require a special form of the receiver or its messages.
It is an information-core identity for any MDS code, with polynomial
locator division identifying the shortened RS code in this case.

The [second Lean module](../../../ArkLib/Research/ProximityGap/Frontier/CoreConditioningDefect.lean)
proves its underlying linear identity. If `C` is a subspace of `V` and
`L:V -> W` is already surjective on `C`, then

$$
 C+\ker L=V,\qquad
 \dim V-\dim C=\dim\ker L-\dim(C\cap\ker L).                 \tag{3}
$$

Here `L` is restriction to the common core. Discarding supports first
enlarges the compatibility space; (2) then preserves its new defect.
So this operation, by itself, cannot reduce the original defect.
It can still help another invariant or reduce the population, which
(2) does not estimate.

For the multiplier floor there is an additional robustness statement.
Subtract one normalized message and divide by `L_K`. The new messages
have degree at most `(k-c)-s`, because the old differences had degree
at most `k-s`. A pair still distinct implies `c<=k-s`. Thus (1) again
supplies `s` directions, even if one now **deletes every uncovered
coordinate** and works only on the union of the remaining supports.
The two surviving supports still have at least `k-c` sites. A
nonvanishing twist can be removed before this normalization.

## 3. Explicit full-degree families at production length

Take `n=M*h`, `k=b*h`, with `M` a power of two and `b` even. Set
`m=b+1`. Let `zeta` generate the quotient group `mu_M`. Use every
`m`-subset `T` of that group with product one, and let

$$
 L_T(Y)=\prod_{a\in T}(Y-a),\qquad
 Q_T(Y)=\frac{Y^{b+1}-1-L_T(Y)}{Y}.                           \tag{4}
$$

The leading and constant terms in the numerator cancel, so `Q_T` is a
polynomial of degree at most `b-1`. On the original grid `mu_n`, define

$$
 w(x)=x^{k+h-1}-x^{-1},\qquad
 f_T(X)=X^{h-1}Q_T(X^h).                                     \tag{5}
$$

Then `deg f_T<=k-1`, and

$$
                 w(x)-f_T(x)=x^{-1}L_T(x^h).
$$

Thus the exact agreement support is the union of the `m` full fibres
over `T`, of size `t=k+h`. Different `T` give different polynomials
and different codewords. These are the standard fixed-product reciprocal
centres used in the earlier [list construction](reciprocal-fiber-lists.md).
The construction itself is not claimed as new.

Since `m` is odd, multiplication of `T` by `zeta^a` changes its product
by `zeta^(ma)`, running once through all `M` products. Each rotation orbit
has size `M`: a nontrivial stabilizer has even order dividing `|T|`, which
is impossible. Hence the product-one class has **exactly**

$$
                      N=\binom M{b+1}/M                     \tag{6}
$$

members. The following choices all have `N>2^128`, checked in Lean by
exact binomial arithmetic. They therefore exceed the budget at both
named primes and throughout the sponsor's prime range below `2^256`.

| Rate | Quotient `M` | `b` | Fibre size `h` | Exact agreements `t` | Exact full-family defect |
|---|---:|---:|---:|---:|---:|
| 1/2 | 256 | 128 | 4,194,304 | 541,065,216 | 4,194,304 |
| 1/4 | 256 | 64 | 4,194,304 | 272,629,760 | 4,194,304 |
| 1/8 | 256 | 32 | 4,194,304 | 138,412,032 | 4,194,304 |
| 1/16 | 512 | 32 | 2,097,152 | 69,206,016 | 2,097,152 |

The formulas work over every field containing a primitive `n`th root;
there is no field-size argument in (4)--(6). For a nonzero smooth coset,
rescale the variable. This transports supports, polynomial degrees and
the receiver space bijectively. The exact defect assertion uses the
propagation proof below; (8) alone gives its lower bound.

### Every coordinate is covered

There is no hidden defect from never-observed coordinates. In exponent
notation, every `a` belongs to an `m`-subset of `Z/MZ` with sum zero.
Choose `u,v` distinct from each other and from `a`, with `a+u+v=0`.
The forbidden choices of `u` are `a`, `-2a`, and the at most two solutions
of `2u=-a`, so such a triple exists. There are `M/2-1` disjoint pairs
`{j,-j}` excluding the self-opposite sites `0,M/2`. At most three pairs
meet the triple. Complete it using `(m-3)/2` unused opposite pairs.
There are enough because `m<=M-5` in every row of the table.
This gives the desired zero-sum subset. Each full physical fibre is
therefore covered as well.

### Full affine degree, but a large rational multiplier space

The coefficient of `Y^(b-1)` in `Q_T` is `sum(T)`. To exhibit two
messages with a difference of degree exactly `k-1`, use the exponent set

$$
 T=\{0,1,M-1\}\ \cup\
       \bigcup_{j=2}^{(m-1)/2}\{j,M-j\}.
$$

Replace `0,1` by `M/2,M/2+1` to obtain `T'`. Both sets have `m`
elements and exponent sum zero modulo `M`. Their root sums differ by
`2(1+zeta)`, which is nonzero in every field admitting the production
domain. Thus `deg(Q_T-Q_T')=b-1`, and after the twist in (5) the
difference degree is `k-1`. No common polynomial translation can put
both messages below that degree.

Nevertheless, removing the nonvanishing twist `x^(h-1)` exposes `h`
independent receiver directions. Explicitly, put

$$
 w_j(x)=x^j(x^k-x^{-h})
       =x^{k+j}-x^{n-h+j},\qquad 0\le j<h,
 \quad W=C_k+\operatorname{span}\{w_0,\ldots,w_{h-1}\}.      \tag{7}
$$

On the support over `T`, `w_j` agrees with `X^j Q_T(X^h)`, whose
degree is below `k`. The actual receiver is `w_{h-1}`. These `h`
directions are independent modulo `C_k`: their high exponent blocks
are disjoint, and all exponents are below `n`. Evaluation of polynomials
of degree below `n` on the grid is injective. Consequently

$$
                       \dim W=k+h.                           \tag{8}
$$

Every support fixes this same subspace. Thus the original contraction
factor `(n-t)/(n-k)<1` fails for family sampling at `V=W`, with equality
`d_T=d=h` for every label. Quotienting out the actual receiver line
still leaves `h-1` dimensions. Any fixed number of additional removed
directions leaves the corresponding positive remainder when that
number is below `h`.

The same lower bound holds for every subfamily retaining two distinct
messages. By Section 2 it survives arbitrary common-core normalization,
including deletion of newly uncovered coordinates. This is not a claim
that the subfamily remains above the sponsor budget.

## 4. Dual restriction spaces and exact production ranks

A full fibre pattern admits an exact decomposition keeping all `h`
residue channels. Every function on `mu_n` has a unique expression

$$
                    v(x)=\sum_{j=0}^{h-1}x^j v_j(x^h),
$$

where each `v_j` is an arbitrary function on `mu_M`. Indeed on the
fibre over `y`,

$$
              v_j(y)=\frac1h\sum_{x^h=y}x^{-j}v(x).          \tag{9}
$$

The fibre sum vanishes on every nontrivial character, proving inversion.
The characteristic does not divide `h` because the `n`th roots are
present and distinct. A global degree-below-`k=b*h` polynomial corresponds
to `h` independent quotient polynomials of degree below `b`. Restriction
to the union of whole fibres over `T` is consistent if and only if each
channel is consistent on `T`. Thus, for any family of such supports,

$$
 \dim V_{\rm physical}=h\dim V_{\rm quotient},\qquad
 d_{\rm physical}=h\,d_{\rm quotient}.                       \tag{10}
$$

This is a direct sum of the actual equations in the **same field**.
It applies only to the specified full-fibre supports. It does not infer
unrestricted list safety on the physical grid from quotient safety.
Related residue decompositions already appear in
[multi-run fibre safety](multi-run-fibre-safety.md).

For one quotient support `T` of size `b+1`, the local parity row is

$$
 H_T(y)=\begin{cases}
  \displaystyle\frac1{\prod_{a\in T\setminus\{y\}}(y-a)},&y\in T,\\
 0,&y\notin T.
 \end{cases}
$$

Its kernel is the degree-below-`b` restriction space. Every row
annihilates the `b+1` functions

$$
                    1,Y,\ldots,Y^{b-1},\ Y^b-Y^{-1}.         \tag{11}
$$

### A field-independent propagation certificate

Let the seed exponents be `A={0,...,b-1,b+1}`, of size `b+1`.
Suppose a compatible quotient receiver vanishes on `A`. A propagation
step consists of four integers `(u,v,x,y)` with the following properties:

* `u,v` are distinct seed sites; the core is `K=A minus {u,v}`.
* `x` is a previously known zero outside `K`, and `y` is a new site.
* The sum of the exponents in `K union {x,y}` is zero modulo `M`.

This is a product-one support of size `b+1`. Its local polynomial has
degree below `b` and vanishes at the `b` distinct sites `K union {x}`.
The polynomial is zero, so the receiver also vanishes at `y`.

The [propagation Lean module](../../../ArkLib/Research/ProximityGap/Frontier/CyclicCorePropagation.lean)
contains explicit lists of respectively **127, 191, 223 and 479 steps**.
Its kernel checks every membership, distinctness, bound and exponent-sum
condition, as well as coverage of the entire quotient grid. It also
proves the abstract induction passing any valid forcing rule through a
checked list. The Python replay separately parses these same literal
lists and checks the actual sets in each step.

Consequently restriction of the compatibility space to `A` is injective:
a receiver zero on `A` is zero everywhere. Its dimension is at most
`b+1`. The functions in (11) are independent and already belong to that
space, so it is exactly the span of the functions in (11).
`agreement_forces_zero` formalizes the local polynomial forcing rule.
Its application to the indexed certificates and the final dimension
argument are written proofs; the combinatorial certificates and
propagation induction are kernel checked. No exceptional-prime
determinant computation enters.

Combining this equality with (10) proves that the **full production
compatibility space is exactly `W`** in every field admitting the grid.
This is stronger than checking the equality at the named primes alone.

The certificate gives a sharp finite recurrence as well. In its order,
each new quotient parity row has a nonzero coefficient at `y`, a site
absent from every previous row's support. Its other sites lie in the
seed and earlier forced sites. Thus the first `j` rows are independent,
with rank exactly `j`. After retaining every residue channel, the first
`j` physical supports have rank exactly `j*h`. Starting from all
receivers, their excess is therefore

$$
                 d_j=n-k-jh\quad(0\le j\le M-b-1).          \tag{15}
$$

The final value is `h`, and every remaining support preserves that
space. Hence **127, 191, 223 or 479 specified labels already compress
all receivers to the exact stationary space** in the respective rows.
This is an operational family recurrence with a proved endpoint, not
an average over the full slice. Its support-pattern hypothesis is the
finite propagation certificate; a general population bound still needs
to force an appropriate certificate or control the invariant endpoint.

### Independent modular and physical-grid controls

The [exact replay](../../../scripts/probes/probe_family_multiplier_floor.py)
also selects `2M` product-one supports by a deterministic seeded procedure
and checks the rank of their stacked rows by FLINT **and an independent
modular Gaussian elimination**. It also checks annihilation of every
column in (11), direct Lagrange denominators, the exact hits of the two
explicit full-degree witnesses, and matching quotient/production roots.

For each of the two named primes and BLS it independently reproduces the
following ranks, now proved universally by propagation:

| Rate | Quotient row rank | Production row rank | Entire production excess |
|---|---:|---:|---:|
| 1/2 | 127 | 532,676,608 | 4,194,304 |
| 1/4 | 191 | 801,112,064 | 4,194,304 |
| 1/8 | 223 | 935,329,792 | 4,194,304 |
| 1/16 | 479 | 1,004,535,808 | 2,097,152 |

The selected subset of rows already reaches the upper bound `M-b-1`.
These modular calculations are checks on the universal result, not its
proof or a transfer between primes. The script also compares direct
physical Lagrange equations with the full fibre Fourier equations at
length 64, in the first named field.

The universal rank conclusion covers every primitive root choice.
Replacing `zeta` by `zeta^u`, with `u` odd, also permutes the
whole product-one support class by multiplying all exponents by `u`.
It conjugates the coordinate system and preserves rank. Coset scaling
is again an invertible polynomial change of variables.

### Density balance does not remove the floor

The full support class has nearly uniform site frequencies. In every
production row, each quotient site occurs with probability within
`2^-70` of `m/M`. Every pair of distinct quotient sites occurs with
probability within `2^-70` of `m(m-1)/(M(M-1))`. These are exact integer
comparisons, independently checked by cyclic character sums and a
subset-sum dynamic program. They imply the corresponding single-site
balance at every physical site, and the pair balance for sites in
**different** fibres. Two sites in the same fibre always occur together;
no uniform physical two-site claim is made.

Here is the complete counting formula used in that check. Let `A_j(r)`
count `j`-subsets of `Z/MZ` with exponent sum `r`. The cyclic character
filter gives

$$
 A_j(r)=\frac1M\sum_{d\mid\gcd(M,j)}
       (-1)^{j+j/d}\binom{M/d}{j/d}c_d(r),                   \tag{12}
$$

where for dyadic `d>1`, `c_d(r)` is `d/2` if `d|r`, `-d/2` if
`d/2|r` but `d` does not divide `r`, and zero otherwise; `c_1(r)=1`.
To prove (12), a character of order `d` gives
`prod_a(1+z*chi(a))=(1-(-z)^d)^(M/d)`. Extract the coefficient
and group characters by order. This is a finite counting identity,
not a statement about the production field's characteristic.

Let `E_0=A_0` and `E_j(r)=A_j(r)-E_{j-1}(r)`. Then `E_j` counts
subsets avoiding zero. The number of class members containing `a` is
`E_b(-ma)`. The number containing distinct `a,a+d` is

$$
       \sum_{j=0}^{b-1}(-1)^j E_{b-1-j}(-ma-(j+1)d).         \tag{13}
$$

Translation by `-a` and expansion of the factors excluding `0,d`
prove these identities. The independent dynamic program adjoins each
nonzero exponent, keeping subset size and sum modulo `M`; it reproduces
every `E_j(r)` used by (13). Thus mere marginal coverage or low-order
incidence balance does not justify the family-average contraction.

## 5. What a corrected recurrence must retain

Write `U_i=C_k^perp intersect F^{S_i}` for the local dual restriction
space. The function `r(J)=dim(sum_{i in J} U_i)` is monotone and
submodular, and `d(J)=n-k-r(J)`. In the examples every `U_i` annihilates
`W`, so the full dual sum has rank `n-k-h`. Submodularity is fully
respected while the
excess stops at `h`. It cannot alone force decay below this floor.
Likewise, exterior powers through order `h` of the unchanged space
`W/C_k` survive; taking exterior powers does not remove a common
invariant subspace.

An explicit corrected quantity in this example is

$$
        d_{\rm rem}(J)=\dim(V(J)/W)=d(J)-h.                  \tag{14}
$$

It is computable by the same stacked polynomial constraints, and is
zero for the full family over every field admitting the grid. The `h`
directions
can equivalently be recorded as one surviving quotient direction in
**each** of the `h` residue channels. Retaining only one channel or
only the actual receiver would lose this information.

For a general actual list, an analogous explicit rational-multiplier
space must be justified from the messages or receiver, and a bound on
the remaining quotient must still be proved. Defining the invariant
space to be the unknown full intersection would give a tautological
criterion and is not a solution. No general decay theorem for (14),
no extraction theorem at the current safety agreements, and no new
unrestricted cutoff is established here.

The main construction is periodic and lies at `t=k+h`, well below the
agreement windows of the previous abstract barrier. Therefore it does
not establish realizability of that barrier or rule out a contraction
specific to those higher-agreement windows. It supplies an unconditional,
fully realizable production test that any unrestricted family-average,
core-conditioning, or rank-only proposal must pass.

## Validation and attribution

The three Lean modules have nineteen theorems with explicit axiom reports;
only `propext`, `Classical.choice`, and `Quot.sound` occur. The RS
interpretation of core normalization, the fixed-product construction,
the full-fibre direct sum, and the root-bound application of the
propagation certificates are written proofs. Lean checks the complete
finite propagation certificates, their abstract soundness, and the
general multiplier and core identities. There is no end-to-end Lean
production-rank theorem. The modular ranks and incidence comparisons
are separately replayed exact arithmetic.

The fixed-product centres are attributed to the existing reciprocal-fibre
construction and Al Kindi's construction cited there. The recent
[product-circuit transfer](pp26-lines.md) also uses the product-fibre
population lower bound; that bound is not a gain here. The compatible-space
and local interpolation matrices are already used in
[forced Vandermonde](forced-vandermonde.md). Their two polynomial
multiplication directions are a special case of the general degree-room
floor. The new contribution is the family-sampling obstruction with
core-normalization invariance, the hidden rational multiplier floor at
full affine degree, and its sharp production rank and balance checks.
No earlier construction is counted as a new endpoint gain.

Run from the repository root:

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FamilyMultiplierFloor.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/CoreConditioningDefect.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/CyclicCorePropagation.lean
ulimit -v 25165824
python3 -B scripts/probes/probe_family_multiplier_floor.py
```

The replay includes 1,020 propagation steps, 5,040 exhaustively counted
small quotient subsets,
1,200 conditioned-core identities, a direct physical-grid versus fibre
Fourier comparison, the twelve production quotient ranks checked by two
algorithms, all one- and two-site quotient counts, and exact population
arithmetic. All comparisons use integer, rational or finite-field
arithmetic. Timing output is informational only.
