# Third-order Taylor rank with a joint cap on the high jets

Lean proves a new common-parent rank inequality for genuine third-order
Taylor interpolation, including arbitrary finite source supports. A
specialization to a joint cap on the two highest jet exponents gives a
rank bound of **158** on a block with **168** source columns. The nonzero
pattern has a matching of size 168, so this loss of ten dimensions uses
coefficient identities. No production LIST or MCA endpoint changes.

The polynomial identity is the third-order cubic from
[mca-third-flags.md](mca-third-flags.md). The new formal result extends
[the second-order common-parent method](cubic-parent-mca.md) to four
homogeneous variables and retains the joint high-jet cap. The fourth variable
appears in the actual substitution and the cubic identity.

## Rank theorem

Work over any field, including characteristics two and three. In source
variables `(u,v,w,z)` use the substitution

$$
 (u,v,w,z)=(V-B+C-E,V,B,C),
$$

with output weights `(0,1,2,3)`. Put

$$
 T=u^2z+u^2w-2uvw-uv^2+v^3,\qquad d=u-v.
$$

The images have weighted order at least three and one, respectively.
For example, the weight-three initial form of `T` is
`V²E−2VBC+B³`, which is nonzero in every characteristic.
Every source monomial `u^a v^i w^j z^l` in `T^k d^h` satisfies

$$
 a+i+j+l=3k+h,\quad j+l\le k,\quad
 2k\le i+2j+3l\le3k+h.
$$

Let `S(t,L,W,H)` consist of all degree-`t` monomials with
`L ≤ i+2j+3l ≤ W` and `j+l ≤ H`. Write `R(t,L,W,H;c)` for the
rank of substitution on this space followed by retaining output weight
strictly below `c`. For `D=3k+h`, assume

$$
 D\le t,\quad D\le W,\quad k\le H.
$$

Use natural subtraction in

$$
 U=S(t-D,(L-2k)_+,W-D,H-k).
$$

Then the [formal band theorem](../../../ArkLib/Research/ProximityGap/Frontier/ThirdTaylorParentBand.lean)
`rank_mixed` proves

$$
 R(t,L,W,H;c)+|U|\le |S(t,L,W,H)|+C_3(t-D,(c-D)_+),
$$

where `C₃(r,q)` counts degree-`r` output monomials of weight below `q`.
The theorem needs explicit guards. Saturated subtraction alone does not ensure
containment when the parent exceeds the degree, derivative ceiling or
high-jet cap. The replay includes a separate failing containment for
each omitted guard, as well as empty bands, zero truncations and zero
parent powers.

The proof multiplies the residual space by the nonzero polynomial
`T^k d^h`. This map is injective. The kernel of its residual truncation
at `c-D` maps into the kernel of the original truncation at `c`.
Rank-nullity then gives the bound. All multiples use one residual
coefficient system; charging that system once per monomial loses the
saving.

[ThirdTaylorParent.lean](../../../ArkLib/Research/ProximityGap/Frontier/ThirdTaylorParent.lean)
also proves `finite_polynomial_parent_rank` for an arbitrary nonzero
parent of certified output order and arbitrary finite source and
homogeneous residual supports. The band specialization discharges the
support condition using the actual polynomial, without a rank assumption.

## Concrete strict block

Take `(t,L,W,H;c)=(16,10,18,5;16)`.

| Parent | Source columns | Residual monomials | Residual output bound | Rank upper bound |
|---|---:|---:|---:|---:|
| `T²` | 168 | 61 | 53 | 160 |
| `d T²` | 168 | 51 | 41 | **158** |

Both rows are kernel-checked over every field. The second is
`ThirdTaylorParentBand.strict_block`.

The [independent replay](../../../scripts/probes/probe_third_taylor_parent.py)
constructs the integer substitution matrix in two ways. It has 174
output rows, a matching of size 168, and rational rank **156**, checked
again after reversing both matrix orders. Exact elimination gives 156
also over the primes `2,3,5,7,101,2^61−1`. These computations do not prove
field-uniform equality. The common-parent theorem gives the upper bound 158.
The [twelve independent kernels](third-joint-kernel-basis.md) now lower
the field-uniform upper bound to **156**, matching the rational rank.
Removing the joint cap leaves a containing band of 218 columns and
rational rank 173, so restriction from that containing space plus the
column count does not supply this improvement. The residual map for
`T²` has 53 outputs and rational rank 50. Using 50 in the first row
would leave one more dependency to explain.

The probe checks 1,722 boundary certificates against rational
elimination, all parent support containments by integer polynomial
expansion, and the multinomial coefficient formula against direct
substitution. It uses no floating-point arithmetic. Its finite tests
support debugging; the field-uniform inequality is the Lean theorem.

## Scope and reproduction

Run from the repository root:

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdTaylorParent.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ThirdTaylorParent
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdTaylorParentBand.lean
python3 -B scripts/probes/probe_third_taylor_parent.py
python3 scripts/forbidden_tokens.py ArkLib/Research/ProximityGap/Frontier/ThirdTaylorParent.lean ArkLib/Research/ProximityGap/Frontier/ThirdTaylorParentBand.lean
```

If the older parent import is missing, build it with
`./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.QuadraticTaylorParent`.
All printed theorem axioms are contained in
`propext`, `Classical.choice`, `Quot.sound`.

To apply this local rank saving to a production code, one needs a
translation argument for the joint cap, a full interpolation profile
and a bound on all exceptional scalars or list elements. The
[operational bounds](full-prize-review.md) remain unchanged by this theorem.
