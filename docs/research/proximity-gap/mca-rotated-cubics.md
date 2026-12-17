# Two independently rotated cubic congruences at order 512

A proposed half-rate failure construction uses two negative-doubling trees instead of the opposite inverse-pair tree at order 256. The resulting degree-seven denominator gives the right baseline. But **at every benchmark prime at least the BLS scalar prime, even one nonjoint label per pole site per mask falls short of budget**. This is a restriction on these particular simultaneous path conditions. No assumption of distinct field values or a calibrated center is needed.

## The proposed construction and its limit

Write $h=2^{21}$, $n=512h$, $k=256h$ and $Y=X^h$. Scale a smooth coset to the subgroup and choose a quotient generator $z$ of order 512. Fix any shift $1\le d<512$, $a=z^d$, and
$$
                     D(Y)=Y(Y^3-1)(Y^3-a^3).
$$
Among the quotient points its poles are exactly $1,a$, since cubing permutes that group. Any two rotations reduce to these by scaling. The support mask $T$ has 263 elements of the quotient excluding both poles. Its characteristic vector is $x_j$ in exponent coordinates modulo 512.

For each $s\in\{0,d\}$ and odd residue $i$, prescribe the integer sum
$$
                  \sum_{t=0}^8 x_{s+(-2)^t i}.
$$
The 512 targets may be arbitrary, but are fixed over the family. This is the natural joint version of [the cubic quotient construction](new-quotient.md). In the chart $Y/z^s$, each internal factor can be replaced by both child factors times a scalar and a monomial of degree one modulo the cubic. Expanding all factors gives the prescribed leaf multiplicities. The total number of replacements is the sum of target multiplicities minus 263, as each binary expansion adds one factor. Fixing residual scalars and the constant term if needed therefore gives a common remainder of the monic locators $L_T$ modulo $D$. In the bound we give these phase restrictions away for free.

For a reference $R=L_{T_0}$ with the same remainder, $f_T=(R-L_T)/D$ has degree at most 255. With a common factor $H(X)$ of degree $h-1$ having $h-1$ grid roots outside the selected fibres, $H(X)f_T(X^h)$ has degree below $k$ and matches the ordinary center $HR/D$ above $T$ and on those common zeros away from the poles. The baseline is $264h-1=n-520093697$ hits when the common zeros are all usable. We would need another 21 hits to improve 520,093,677. A natural proposal is to use shifts of derivative values at either pole, as in the order-256 construction.

In fact allow arbitrary received rows. For each mask allow any fixed polynomial pair $F_T,G_T$ of degree below $k$. Each counted scalar $\lambda$ must have approximant $F_T+\lambda G_T$, agree on one fixed patch for that mask plus some subset of the two pole fibres, and have no joint explanation there. This permits a different subset for each scalar. The usual derivative construction has $G_T=0$. On the fixed patch either at most one scalar can fit or the received pair equals $(F_T,G_T)$ there, by subtracting two fold identities. In the second case nonjointness requires a hit at a pole site where the received pair differs from $(F_T,G_T)$. Such a site determines at most one scalar. Hence at most $2h$ labels per mask are possible, even if all but one of the required extra hits are free. The same subtraction works componentwise at every positive width. The count also applies with scalar polynomials and scaled smooth coordinates.

[McaPatchLabels.lean](../../../ArkLib/Research/ProximityGap/Frontier/McaPatchLabels.lean)
proves the one-label rule, the per-mask cap and the aggregate comparison
given the mask bound below. Its two input rows are the received values
minus the proposed approximants. The finite mask count is a separate
calculation.

## Uniform mask count

The following upper bounds allow all 263-subsets satisfying the two path vectors, with both poles excluded. Multiplication of the indices by an odd unit commutes with the unshifted parent operation and transports the shifted tree and its targets. Thus the shift representatives are exactly the powers of two shown.

| Shift representative | Initial nullity | Residual nullity after test blocks | Mask upper bound |
|---:|---:|---:|---:|
|1|0|0|1|
|2|125|0|32248627200000000000000000000000|
|4|125|0|34857547187097600000000000000000|
|8|125|13|23412265571589903895605083635712|
|16, 32, 64|125|21|31490689898749964919070231887872|
|128|125|13|23412265571589903895605083635712|
|256|126|126 before tree bound|537045476627290375563204972482|

The worst bound times $2h$ is **146203149597032212070400000000000000000**, less than the BLS budget 154095187621958656428822154526901524485 by 7892038024926444358422154526901524485. Thus this construction cannot supply the required labels for any prime at least the BLS scalar prime in the sponsor range.

## Counting conditional binary fibres

Reduce every path equation, both exclusions and the size equation modulo the auxiliary prime 10007. This only enlarges the set of possible binary assignments. The right sides need never be known. At each step suppose the preceding test blocks are fixed. For a new ordered block of coordinates $j_1,\ldots,j_b$, adjoin $x_{j_i}-t_i=0$ with fresh variables $t_i$. Eliminate the original coordinates first. Any residual equations on the new variables have the form $Ct=c$, where $C$ is independent of the earlier choices and of the path targets. Each such equation has a fresh last variable with coefficient $-1$. At most
$$
                       \max_y |\{t\in\{0,1\}^b:Ct=y\}|
$$
binary words can extend the earlier choices. Enumerate the $2^b$ words to compute this maximum. Now condition on the current block by dropping the tag coefficients from the echelon rows. The new right sides again do not affect future coefficients. Multiply the successive maxima and at the end multiply by $2^u$ for the remaining nullity $u$. Projection to free coordinate positions is injective after the block choices. Repeated coordinates across different blocks are harmless.

The replay lists the exact test blocks. For shift 2 use the union of two short sibling comparisons sharing their first two odd leaves. For shift 4 use pairs of four-step path prefixes in either chart. For shifts 8 through 128 put $v=3d/4$. In increasing order of odd $j$ modulo 64, traverse each orbit by $2v$, pairing $j$ with $j+v$ and marking both residues. Each test uses the ten indices $a(b+c)$ modulo 512 for $c\in\{0,64\}$ and
$$
           (a,b)=(1,j),(-2,j-v),(1,j+v),(-2,j),(4,j).
$$
All block schedules are just choices of coordinates. Their utility comes entirely from the computed ranks and binary fibre sizes. No optimality of the schedules is asserted.

## The opposite shift

At $d=256$ the replay checks that all $x_j-x_{j+256}$ are fixed modulo 10007 by the affine system. Indeed adjoining each difference as a fresh row gives no new pivot. The differences belong to $\{-1,0,1\}$, so they are fixed as integers. The vector on indices 1 through 255 then determines the original mask. Projecting each unshifted path modulo 256 gives a path under negative doubling modulo 256 and a last term at 256, which is excluded. Replacing each indexed bit by its representative changes the path total by a fixed amount. We get one complete binary tree with eight levels of bits and arbitrary fixed path targets.

For a constant target $t$ on an $l$-level tree put $F_0(t)=[t=0]$ and $F_l(t)=F_{l-1}(t)^2+F_{l-1}(t-1)^2$. For any target vector the number is at most the geometric mean of $F_l$ on the leaf targets. At one level this is immediate. At higher levels condition on the root bit and apply induction in each half. Their product is bounded by the geometric mean over all leaves of $F_{l-1}(t-b)^2$ for each bit $b$. Hölder over the leaves gives the claim after summing over the two root bits. Take $\max_t F_8(t)$ to get the last row.

## Verification and scope

Run `python3 -B scripts/probes/probe_mca_rotated_cubics.py`. All calculations use exact integers. Only one auxiliary modulus is needed because a necessary system of equations is used. This is a written proof with a finite computation. It leaves open pooled path vectors, generator-dependent field coincidences **between** different target families, multiple different polynomial pairs for one mask, and constructions with variable support outside the two poles.
