# Large abstract families survive shifted determinant tests and arbitrary cropping

[Testing one receiver](core-restriction-contraction.md) then separates
these abstract families from actual Reed–Solomon lists.

At `n=2^30`, each of the four rates admits **2^128+1 distinct abstract
agreement supports** of every size in the intervals below. Every pair meets
in at most `k-1` sites. Every three supports fail to form a sunflower, even
when each support is chosen by arbitrary cropping from a larger parent.
The same family satisfies the weighted intersection determinant budget for
**every order through k-2048, every choice of distinct message labels, and
every choice of distinct cyclic shifts**, simultaneously.

This is an unconditional **written existence theorem about sets**. It is
not a Reed–Solomon list construction, a safety theorem, or a numerical
improvement to LIST or MCA. It shows that these particular necessary
conditions, even together, cannot bound a family by the sponsor's budget.
Polynomial compatibility at one receiver remains essential.

The [Lean source](../../../ArkLib/Research/ProximityGap/Frontier/SunflowerDeletionBarrier.lean)
proves the nonuniform sunflower deletion inequality, its sharpness when
crop sizes are unrestricted, and supporting arithmetic. It does **not**
formalize the probabilistic existence argument. The
[exact verifier](../../../scripts/probes/probe_sunflower_determinant_barrier.py)
checks its finite rational certificates and independent local controls.
No random sampling or floating-point calculation is used.

## Statement and quantified windows

Identify the cyclic sites with `Z/nZ`. Let `q` be the rate denominator,
`k=n/q`, `D=k-1`, `M=2^128+1`, and `R=k-2048`. Choose `beta` from this table.

| Rate | beta | Smallest crop size t | Largest crop size t | Maximum determinant order |
|---|---:|---:|---:|---:|
| 1/2 | 11/16 | 706,740,225 | 736,100,352 | 536,868,864 |
| 1/4 | 15/32 | 471,859,201 | 501,219,328 | 268,433,408 |
| 1/8 | 5/16 | 304,087,041 | 333,447,168 | 134,215,680 |
| 1/16 | 7/32 | 203,423,745 | 232,783,872 | 67,106,816 |

For each row there exist indexed parent sets `S_1,...,S_M` such that:

1. Each size lies in `[(beta-1/512)n,(beta+1/512)n]`.
2. Distinct parents meet in at most `D` sites.
3. Every triple has at least `3n/32` sites belonging to exactly two parents.
4. The determinant inequalities defined below hold for all orders
   `2 <= r <= R`, all `r+1` distinct labels, and all `r` distinct shifts.

**For these same parents**, for every integer

$$
             (\beta-15/512)n<t\le(\beta-1/512)n,                 \tag{1}
$$

and every independent choice of subsets `T_i subset S_i` of size `t`, the
cropped sets are distinct, have pair intersections at most `D`, satisfy all
of the same determinant inequalities, and have no sunflower triple.
This includes adaptive choices of the crops after inspecting the entire
parent family. The windows in the table are the exact integer windows (1).
The strict lower endpoint cannot be replaced by a weak one in the deletion
argument.

Here a sunflower triple means that its three pair intersections are equal.
Any sunflower with at least three members contains such a triple.
In particular this result also excludes extraction of a larger sunflower
by first deleting arbitrary memberships down to the specified size.

## The determinant statistic

Fix `r+1` distinct labels `i_0,...,i_r` and distinct shifts
`a_1,...,a_r` in `Z/nZ`. Write

$$
 A_j(x)=\{\ell\in\{0,\ldots,r\}:x+a_j\in S_{i_\ell}\},\qquad
 d(x)=\max\left(0,\max_{\varnothing\ne J\subseteq\{1,\ldots,r\}}
    \left[|J|+\left|\bigcap_{j\in J}A_j(x)\right|-(r+1)\right]\right).
                                                               \tag{2}
$$

The tested budget is

$$
                        \sum_x d(x)\le r(D-r+1).                \tag{3}
$$

It specializes to the weighted four-message test in
[RotatedAgreementMultiplicity](rotated-agreement-multiplicity.md).
For actual scalar polynomials, consider the determinant of the `r`
differences from the first message, evaluated at the `r` rotations.
A common intersection of `c` hit labels on `s` rows provides, after choosing
one of those labels as the base, an `s` by `c-1` zero rectangle. Each
permutation term has at least `s+c-r-1` factors vanishing at that site.
Thus (2) is a lower bound on the root multiplicity.

If this determinant is nonzero, expanding by polynomial coefficient
exponents uses `r` distinct exponents. Its degree is at most
`rD-r(r-1)/2`, and it is divisible by `X^(r(r-1)/2)`. The nonzero domain
therefore has root budget (3). For consecutive powers of a rotation of
order greater than `D`, affine independence of the messages makes the
determinant nonzero by the usual leading Vandermonde argument. Arbitrary
shifts need not have this nonvanishing property. The abstract family
satisfies (3) even for those shifts, so it passes a stronger set of tests
than the necessary nonzero-determinant tests.

Cropping decreases every intersection in (2); it cannot increase `d(x)`.
For `r=1`, (3) is just the pair intersection bound already imposed.

### Sharpness of the local multiplicity statistic

The statistic (2) is the best forced determinant multiplicity from these
zeroth-order row equalities alone, over every field. This is a local
statement with unconstrained first derivatives, not a polynomial
realization on the full domain.

Make a bipartite graph whose left vertices are the `r` rows and whose right
vertices are the `r+1` labels, joining row `j` to labels outside `A_j`.
The unmatched-row form of Hall's theorem gives maximum matching size

$$
 m=r-\max_J\left(|J|-\left|\bigcup_{j\in J}A_j^c\right|\right)_+
   =r-d.
$$

For completeness, this form follows by adjoining `d` dummy right vertices,
each adjacent to every row: the defining inequalities give Hall's
condition, so a matching covers all rows with at most `d` dummy matches.
Conversely every matching leaves at least `|J|-|N(J)|` rows unmatched.

Let `v_0=(-1,...,-1)` and `v_c=e_c` for `1<=c<=r`. These are the images
of the coordinate vectors under
`(u_0,...,u_r) -> (u_1-u_0,...,u_r-u_0)`.
Any `r` distinct such vectors form a matrix of determinant `+1` or `-1`.
For a matched row choose `v_c` at its matched non-hit label. Fill unmatched
rows with `T v_c`, using distinct unused labels. At `T=0` every row obeys
all the required hit equalities: a matched residual is supported only at a
non-hit label, and an unmatched residual is zero. The resulting determinant
is exactly `+T^d` or `-T^d`. The lower multiplicity `d` is therefore attained.

The verifier independently computes the intersection maximum and a maximum
matching on every two- and three-row mask, and checks these projected row
vectors and their extensions in characteristic two. The general argument
above explains why the conclusion is characteristic independent.

## Deletion cost and its formal boundary

For any three finite sets `A,B,C`, define

$$
 E=((A\cap B)\setminus C)\cup((A\cap C)\setminus B)
        \cup((B\cap C)\setminus A).
$$

If cropped subsets `A',B',C'` form a sunflower, every point of `E` loses
at least one membership. Hence

$$
 |E|\le (|A|-|A'|)+(|B|-|B'|)+(|C|-|C'|).                       \tag{4}
$$

This holds for unequal original and cropped sizes and is proved in Lean.
The lower bound is sharp when crop sizes are not prescribed: take

$$
 A'=A\setminus((B\setminus C)\cup(C\setminus B)),\quad
 B'=B\setminus(C\setminus A),\quad C'=C.
$$

These sets form a sunflower and delete exactly `|E|` memberships. Lean
proves this construction as `exists_sunflower_at_deletion_cost`; it does
not claim simultaneous prescribed sizes are always attainable.

For parents from the theorem, cropping to (1) would delete fewer than
`3*((beta+1/512)n-t)<3n/32` memberships in any triple, contradicting (4).
Also `t>D`; the pair cap therefore makes all cropped sets distinct.

## Probabilistic construction with explicit finite certificates

Choose each membership `(i,x)` independently with probability `beta`.
All spaces are finite; an upper bound below one on the failure probability
proves existence without executing an enormous random construction.

### Sizes, pairs, and triples

The exact rational gaps, checked both in Lean and in the verifier, are

$$
 1/q-\beta^2\ge1/128,\qquad
 3\beta^2(1-\beta)-3/32\ge1/64.                                 \tag{5}
$$

For any fixed label, pair, or triple the indicators at different sites are
independent. Hoeffding's bounded-variable inequality gives failure bounds
`2 exp(-8192)`, `exp(-131072)`, and `exp(-524288)`, respectively.
For the pair event, failure of the integer cap `D=n/q-1` means intersection
size at least `n/q`; there is no lost unit in the second gap of (5).
Since `exp(-u)<2^(-u)` for positive `u` and `M<2^129`, the respective union
bounds are smaller than

$$
                  2^{-8062},\quad2^{-130814},\quad2^{-523901}.   \tag{6}
$$

### Local exponential moments

For fixed labels and shifts the `r(r+1)` bits at one site are independent;
this uses **distinct shifts**. Let `mu_r=E[2^d]` for this local random matrix.
The identity for a nonnegative integer variable bounded by `r` is

$$
 \mu_r=1+\sum_{d=1}^r2^{d-1}\Pr[\text{charge}\ge d].             \tag{7}
$$

At order two direct enumeration gives

$$
               \mu_2=1+2\beta^3+3\beta^4-6\beta^5+4\beta^6.
$$

For orders three through nine use the rigorous upper bounds

$$
 U_d=\min\left(1,\sum_{s=d}^r\binom rs
       \Pr[\operatorname{Bin}(r+1,\beta^s)\ge r+1+d-s]\right).
                                                               \tag{8}
$$

A row subset of size `s` has a binomial number of common labels, so a union
bound proves (8). For all four densities the verifier establishes exactly

$$
              \left(1+\sum_d2^{d-1}U_d\right)^{64}
                   \le2^{64r/q-1}\quad(3\le r\le9),             \tag{9}
$$

with the same inequality for the exact order-two moment.
There are no numerical logarithms in these certificates.

For `10<=r<=63` the simpler rectangle union bound gives

$$
 V_r=1+\sum_{d=1}^r\sum_{s=d}^r2^{d-1}\binom rs
             \binom{r+1}{r+1+d-s}\beta^{s(r+1+d-s)}\ge\mu_r.
                                                               \tag{10}
$$

The verifier checks `V_r^(2q)<=2^r` for every order and every rate, using a
common integer denominator. This and (9) give 248 exact finite inequalities.
Independent Fraction calculations check the common-denominator code at
orders ten through twelve; exhaustive local enumeration checks the order-two
polynomial and the order-three upper bound.

### All large orders

Here is a uniform proof, rather than an extrapolation from finite orders.
First set `b=3/4`, so every chosen `beta<=b`, and `h=floor(r/2)`. Write the sum
`V_r-1` as the sum over rectangle sides `s,c` with `s+c>=r+2`, weighted by
`2^(s+c-r-2) binom(r,s) binom(r+1,c) b^(sc)`.

For a rectangle with smaller side `a<=h`, the other side is at least
`r+2-a>=h+2`. There are at most two orientations. For either orientation,
choose the small side in at most `(r+1)^a` ways. The complementary size
of the large side is at most `a-1`. Summing over complementary sizes,
and bounding the power of two by `2^(a-1)`, costs at most
`2^(a-1)(r+2)^(a-1)`. The elementary bound
`sum_{j=0}^u binom(r+1,j)<=(r+2)^u` follows by encoding a subset of size
at most `u` as a sorted padded word of length `u` over `r+2` symbols.
Thus both orientations together cost at most

$$
 \frac{A^a}{r+2},\qquad A=2(r+1)(r+2)b^{h+2}.
$$

For rectangles with both sides greater than `h`, use `sc>=(h+1)^2` and
sum all binomial coefficients. Their total is at most

$$
                         B=2^{3r}b^{(h+1)^2}.
$$

Consequently, whenever `A<1`,

$$
                  \mu_r\le1+\frac{A}{(r+2)(1-A)}+B.             \tag{11}
$$

At `r=64,65`, exact rational comparisons give `A<1/2`, `B<1/4`.
Increasing `r` by two multiplies `A` by
`(3/4)(r+3)(r+4)/((r+1)(r+2))<1`, since
`r^2-9r-28>0` for `r>=64`. It multiplies `B` by
`64*(3/4)^(2h+3)<=64*(3/4)^67<1`. Thus the two bounds hold for every
`r>=64`. Equation (11) is then strictly smaller than `3/2`, since
its middle term is at most `1/(r+2)<1/4`. In particular

$$
                            \log_2\mu_r<1\quad(r\ge64).        \tag{12}
$$

Lean verifies the initial rational comparisons, the two-step polynomial
inequality and the last envelope inequality. The rectangle counting and
induction are written proofs. Five independent exact rectangle sums at
orders 64, 65, 66, 96 and 128 check both parts of the envelope separately.

### A growing exponential weight reaches almost the full dimension

For `r>=256`, replace the base two by `theta=2^(r/8)`. Let
`nu_r=E[theta^d]`. Since `(7/6)^8>2`,

$$
                  \theta<(7/6)^{r+1}.
$$

For the rectangle in (10), put `c=r+1+d-s`. Its area satisfies

$$
           sc-d(r+1)=(s-d)(r+1-s)\ge0.
$$

Therefore `theta^d beta^(sc)<=(7/8)^(sc)`. The general form of (7) has
coefficients `theta^d-theta^(d-1)<=theta^d`. The rectangle union bound gives

$$
 \nu_r\le1+\sum_{s+c\ge r+2}\binom rs\binom{r+1}c(7/8)^{sc}
       \le V_r(7/8),                                           \tag{13}
$$

where the last inequality just inserts weights `2^(s+c-r-2)>=1`.
Thus the same envelope (11) applies, now with `b=7/8`.
At `r=256,257`, exact rational checks again give `A<1/2`, `B<1/4`.
The two-step ratio for `A` is less than one because
`r^2-25r-68>0` for `r>=256`; the ratio for `B` is at most
`64*(7/8)^259<1`. Consequently

$$
                       \log_2\nu_r<1\quad(r\ge256).          \tag{14}
$$

Lean proves the rectangle area inequality, both tilted base checks,
the ratio inequality and the rational comparison `(7/6)^8>2`.
The important feature is that the exponential weight grows with `r`;
the local moment remains bounded because a positive charge requires
a rectangle whose area grows at least as `d(r+1)`.

### Dependence across sites: read-r Hölder

The local charges at different sites are dependent. Treating them as
independent would invalidate the construction. Instead use the following
finite product inequality (the equal-exponent case of Finner's inequality).
If independent coordinates feed nonnegative functions `f_x`, and each
coordinate is used by at most `r` functions, then

$$
             E\prod_x f_x\le\prod_x(E f_x^r)^{1/r}.             \tag{15}
$$

A direct proof integrates one coordinate at a time. Conditionally on all
other coordinates, apply ordinary Hölder to the at most `r` factors
containing that coordinate, padding by constant-one factors. Replace each
involved factor by its conditional `r`-norm. Repeat for the next coordinate.
The replacements compose because taking the `r`th power cancels the previous
`r`th root. After all coordinates have been integrated, the right side of
(15) remains. This is a finite-sum argument; no independence of the local
charges is assumed.

For our fixed labels and shifts, a membership bit at position `y` is used
precisely at starts `x=y-a_j`, hence exactly `r` times. Apply (15) with
`f_x=2^(d(x)/r)`. Markov's inequality yields

$$
 \Pr\left[\sum_x d(x)>r(D-r+1)\right]
 \le 2^{-H_r},\qquad
 H_r=\frac{r(D-r+1)-n\log_2\mu_r}{r}.                           \tag{16}
$$

For `r<=9`, (9) gives `H_r>=n/(64r)-r`; for `10<=r<=63`, (10) gives
`H_r>=n/(2q)-r`. These are all at least **1,800,000**. For
`64<=r<=255`, (12) gives

$$
 H_r>n/q-r-n/r\ge n/16-256-n/64=\mathbf{50,331,392}.             \tag{17}
$$

The weak last inequality is formalized as `ordinary_order_tail`.
For orders at most 63, the number of ordered label/shift tests is less than
`2^(6+129*64+30*63)=2^10152`. For orders 64 through 255 it is less than
`2^(8+129*256+30*255)=2^40682`. Their union failure probabilities are at most
`2^-1789848` and `2^-50290710`.

For `256<=r<=k-2048`, use (15) with `f_x=theta^(d(x)/r)` and (14).
The Markov exponent is now strictly greater than

$$
       \frac r8(k-r)-\frac nr
       =r\left(\frac{k-r}{8}-\frac n{r^2}\right).             \tag{18}
$$

The bracket is at least **192** throughout this interval. Indeed, if
`r<=4096`, use `k>=2^26`, `r>=256` to lower bound it by
`(2^26-4096)/8-2^30/256^2=8,371,712`. If `r>=4096`, use
`k-r>=2048` to lower bound it by `2048/8-2^30/4096^2=192`.
Lean proves this as `tilted_order_tail`.

At any fixed order the number of tests is smaller than
`M^(r+1)n^r<2^(159r+129)`. The per-order failure probability is thus less
than `2^(-33r+129)`. There are fewer than `2^29` orders, since `k<=2^29`.
Their entire union has failure probability smaller than

$$
                     2^{29+129-33\cdot256}=2^{-8290}.           \tag{19}
$$

Adding these three determinant bounds and the three bounds (6) gives
total failure probability below `2^-8059<1`. The parent family exists.
The deterministic cropping argument then gives all the asserted
conclusions simultaneously. The read-r argument applies to arbitrary
distinct shifts, including choices adapted to the family after it is drawn.

## Why simply testing all remaining orders cannot repair the argument

There is a separate, unconditional obstruction to imposing (3) at every
order without its nonvanishing hypothesis. This uses ordinary incidence
averaging, not a new list bound.

A family of `M` supports of size at least `t` has a `c`-site common core
contained in at least `r+1` labels whenever

$$
                         M\binom tc>r\binom nc.                \tag{20}
$$

Count incidences between labels and their `c`-subsets. If every `c`-subset
belonged to at most `r` labels, the opposite inequality would hold.
For those `r+1` labels, at each start count the rows landing in the common
core. These rows have all `r+1` labels in their intersection, so (2) is at
least their number. Every shift is a permutation. Summing gives
`sum_x d(x)>=r*c`, for **any** distinct shift tuple.

Take `r=k-c+1`. Then (3) permits only `r*(c-1)`, so it fails. At the lower
end of each crop window, exact binomial products give the following
certificates for (20):

| Rate | c | Order at which some labels necessarily fail (3) |
|---|---:|---:|
| 1/2 | 164 | 536,870,749 |
| 1/4 | 84 | 268,435,373 |
| 1/8 | 55 | 134,217,674 |
| 1/16 | 42 | 67,108,823 |

The same certificates hold at larger crop sizes. The verifier checks (20)
both with binomial coefficients and with an independent falling-product
ratio. At each table row, the adjacent value `c+1` fails this sufficient
inequality at the lower crop size; no claim of optimality among all
possible extraction arguments is made.

For actual degree-below-`k` polynomials sharing `c` hits, all differences
are divisible by the degree-`c` core locator. Their span has dimension at
most `k-c=r-1`. The order-`r` determinant is therefore identically zero,
and cannot be used for root counting. Thus these unavoidable large-order
failures explain why the nonvanishing guard matters; they do not prove
that an actual list is too large. An extension beyond the main theorem
must retain the polynomial affine-rank profile, rather than impose every
formally available support inequality unconditionally.

## Relation to the frontier and limitations

The coordinator's prospective weighted LIST first-failure floors
`347761964,594658991,757021939,863267039` correspond to agreement counts
`725979860,479082833,316719885,210474785`, all inside these windows.
At half rate the stronger reported safe endpoint `351449266` has next
agreement count `722292557`, also inside the window. These are arithmetic
comparisons only; the result does not certify those endpoints or improve
them. It also includes the restricted four-support agreement count
`715827876` from the previous round: that special configuration is excluded
by a determinant, while enormous different abstract families pass all the
tests studied here.

The named primes have budgets `n` and `2n`. The sponsor regime has budget
`floor(p/2^128)<2^128` for `P_BLS<=p<2^256`. The abstract population exceeds
both types of budget, and restricting to any smaller number of labels
preserves every property. This does not transfer the crop windows to the
named-prime optimal endpoints, and no finite-field realization is claimed.
No field appears in the existence proof.

Earlier [pair-intersection barriers](../../../ArkLib/Research/ProximityGap/Frontier/AgreementSupportBarrier.lean)
and [rotation-mask barriers](common-rotation-masks.md) already ruled out
pairwise counting alone. The new point is simultaneous compatibility with
all the higher weighted determinant intersection tests through order
`k-2048`, together with robustness against arbitrary sunflower cropping.
The elementary probabilistic method, Hölder/Finner inequality, Hall matching
and determinant root counting are standard tools, not claimed as new.

The obstruction does not cover derivatives, actual nonzero determinant
values, coefficient equations across sites, determinant orders above the
stated bound, or other support constraints. Affine independence and a
nonzero determinant can justify (3) but do not alone make (3) reject these
families. A positive amplification proof must use an additional constraint
of actual polynomial lists; this note does not rule out that programme.

## Reproduction and verification scope

Run the following commands from the repository root.
```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SunflowerDeletionBarrier.lean
ulimit -v 25165824
python3 -B scripts/probes/probe_sunflower_determinant_barrier.py
```

Every new Lean theorem has an explicit `#print axioms`; dependencies are
confined to `propext`, `Classical.choice` and `Quot.sound`. No new admissions,
untrusted decision procedures or imported research assumptions are used.

The replay checks all 64 two-row and 4,096 three-row masks, their matching
witnesses, projected ranks and every single-bit deletion; all 19,683
three-site original/cropped patterns; 20 exact dependent-product controls;
a repeated-shift negative control; 248 finite moment inequalities; five
large-order envelope controls; both tilted envelope bases and the rectangle
area identity; the four crop intervals; the terminal common-core certificates by two
independent formulas; and the union-bound
arithmetic. The small controls test formulas and guard conditions, not
production behavior by extrapolation. The full existence theorem, local
sharpness argument, probability inequalities and their assembly remain
written mathematics, explicitly separate from the kernel-checked lemmas.
