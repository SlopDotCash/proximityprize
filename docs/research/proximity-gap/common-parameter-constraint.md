# Unequal parameter fields cost at least 187 intrinsic degrees

At the half-rate BLS predecessor, put

$$
 n=2^{30},\quad D=2^{29}-1,\quad A=549453955,\quad
 e=n-A=524287869,\quad g=A-D=12583044,
$$
$$
 B=\lfloor p_{\mathrm{BLS}}/2^{128}\rfloor
  =154095187621958656428822154526901524485.
$$

Let more than B distinct messages over the BLS scalar field, of degree at
most D, agree with one received word on A marked sites each, on any
injective n-site grid. Translate
by the first message. Write U for the span of the translated messages and V
for the span of their monic complementary locators. Work over an algebraic
closure k. For E=U,V, its **ratio field** is the subfield of k(X) generated
by all ratios of nonzero members of E. Write these fields as k(t), k(u).
Let d and c be the respective degrees of the base-point-free birational
series on these parameter lines, as in [secant-rank.md](secant-rank.md).

**Every marking satisfies the following necessary condition.**

$$
                    k(t)=k(u)\quad\text{or}\quad d+c\ge187.       \tag{1}
$$

More precisely, if the ratio fields differ and d+c≤186, the population is at most

$$
 136878467698691643927535622654594554800 < B.                     \tag{2}
$$

If r=dim U and s=dim V−1, the existing secant theorem gives r+s≥133.
At r+s=133, (1) says that unequal fields require

$$
                  (d-(r-1))+(c-s)\ge55.                         \tag{3}
$$

This is a new constraint on the *pair* of series. It does not bound their
degrees from above, exclude the common-field case, raise the unrestricted
dimension floor to 134, or prove safety at the predecessor. Equal ratio
fields mean that the two parameters differ by a fractional linear map;
they do not mean that the received word has a proved bounded-center form.

The geometric argument below is a written proof. Lean checks the
rational-pencil independence lemma and the complete numerical comparison,
but not their assembly into (1). The scalar argument also applies after
packing any positive finite interleaving width with transcendental
coefficients. Its degrees and fields are those of the packed spaces.

## 1. A linear key equation and the diagonal filtration

We use the filtration from [locator-product-rank.md](locator-product-rank.md),
with its hypothesis made explicit. For the grid vanisher Z and an interpolant
Y of the translated received word, define H(L)=YL mod Z. Since D+e<n,

$$
                 H(L_i)=f_iL_i.
$$

This is a linear map on V. Some linear functional on V is one on every L_i
(the leading coefficient), and the f_i are distinct. Consequently

$$
             M\le\sum_{j\ge0}\dim W_j(U,V),                    \tag{4}
$$

where W_j consists of tensors symmetric in j message variables and
vanishing when any message variable equals the locator variable.
One can use rational functions throughout: multiplying each factor space
by a fixed nonzero rational function preserves its dimension and these
diagonal conditions.

For completeness, filter functions on the labels by the span of
λ(L_i)Q(f_i), with deg Q≤j. For a vector of coefficients annihilating the
previous level, the tensor Σ_i z_i L_i(T)∏_h f_i(X_h) vanishes on each
diagonal, by replacing f_i(T)L_i(T) with H(L_i)(T). Its kernel is precisely
the annihilator of the new level. Polynomial separators and the functional
λ(L_i)=1 show that the filtration eventually contains every function on
the finite label set. This proves (4) without dividing by factorials.

Normalize the two series as

$$
 U\subset C_U(X)k[t]_{\le d},\qquad
 V\subset C_V(X)k[u]_{\le c}.
$$

Here C_U,C_V are nonzero rational functions. Under this normalization the
locator functional is still one on every label. Neither normalized locator
monicity nor preservation of its original roots is required in (4).

The ratio fields are nonconstant in the over-budget case. If dim U=1,
(4) gives M≤dim V≤e+1<B. If dim V=1, all original monic locators are
equal, and interpolation on A>D sites makes all messages equal.

## 2. The curve joining the two parameters

Let P(T,Z) be the irreducible relation between t and u. Put

$$
 a=\deg_T P=[k(t,u):k(u)],\qquad
 b=\deg_Z P=[k(t,u):k(t)].
$$

Both numbers are positive. The kernel of k[T,Z]→k(X) is the principal
prime ideal (P). This follows either by Gauss's lemma from the minimal
polynomial over k(Z), or from unique factorization and the height-one
kernel. No separability assumption is needed.

After removing the fixed factors C_U,C_V, a tensor in W_j is a polynomial
in T_1,…,T_j,Z, of degree at most d in each T_h and at most c in Z.
Its h-th diagonal vanishing says that P(T_h,Z) divides it. These j
irreducibles are pairwise nonassociate: each depends on its own T_h.
Thus their product divides it. Dividing leaves a polynomial symmetric in
the T_h, with degree at most d−a in each and at most c−jb in Z. Hence,
when d≥a,

$$
 \dim W_j\le {d-a+j\choose j}(c-jb+1)_+.                        \tag{5}
$$

For j=0 use c+1; when d<a every positive-order W_j is zero. The symmetric
dimension in (5) counts nondecreasing j-tuples from {0,…,d−a}.
Orbit sums of monomials give a basis in every characteristic, including
when the characteristic divides j!.

If b≥2, increasing the ambient degrees and decreasing a,b in (5) gives
the unconditional envelope

$$
 M\le C(d,c):=
 \sum_{j=0}^{\lfloor c/2\rfloor}
             {d+j-1\choose j}(c-2j+1).                         \tag{6}
$$

This covers incomparable fields, as well as the case where k(t) is a
proper subfield of k(u).

## 3. Descent when the locator field is a proper subfield

The remaining unequal-field case is b=1 and a≥2. Then u is a rational
function of t of degree a. A fractional linear change of u can arrange

$$
 u=A_0(t)/B_0(t),\quad (A_0,B_0)=1,\quad
 \deg A_0=a>\deg B_0.
$$

The change absorbs a fixed factor into C_V and preserves its series degree c.
Put q=⌊d/a⌋. The a(q+1) polynomials

$$
 t^h A_0(t)^\ell B_0(t)^{q-\ell},\qquad
       0\le h<a,\quad0\le\ell\le q,                            \tag{7}
$$

form a basis of k[t]_{≤a(q+1)−1}. Their degrees are within that bound.
To prove independence, group a relation by ℓ as
Σ_ℓ R_ℓ A_0^ℓ B_0^{q−ℓ}=0 with deg R_ℓ<a. Reducing modulo A_0 and
using coprimality gives A_0|R_0, so R_0=0. Cancel A_0 and repeat.
The dimension then proves spanning. This argument, unlike an argument
using distinct leading degrees, works when B_0 is nonconstant.

Since d≤a(q+1)−1, each normalized message p_i(t) has the unique expansion

$$
 \frac{p_i(t)}{B_0(t)^q}
       =\sum_{h=0}^{a-1}t^h p_{ih}(u),\qquad\deg p_{ih}\le q.     \tag{8}
$$

The powers 1,t,…,t^{a−1} are a k(u)-basis of k(t), by the degree of
the rational map. Normalize the original linear map H by dividing its
input and output fixed factors. On each normalized locator P_i(u) its
value is p_i(t)P_i(u)/B_0(t)^q. Taking the h-th k(u)-coordinate is
k-linear, and gives a map H_h with

$$
                     H_h(P_i)=p_{ih}(u)P_i(u).
$$

These products are polynomials of degree at most q+c. Choose a generic
linear combination of the coordinate maps over a transcendental extension.
The resulting messages are distinct: (8) is unique, so each nonzero
message difference has a nonzero coordinate. All normalized locators and
their common affine functional are preserved. We can therefore apply (4)
to the full polynomial spaces of degrees q and c on the *same* u-line.

For that line a=b=1 in (5). Summing gives the ordinary binomial bound

$$
 M\le {q+c+1\choose q+1}
      \le {\lfloor d/2\rfloor+c+1\choose\lfloor d/2\rfloor+1}
      =:E(d,c).                                                 \tag{9}
$$

Thus a proper extension on either side saves degrees. Merely putting
a=2,b=1 in (5) would save only one message degree and would miss (9).

## 4. Exact production comparison

Both C(d,c) and E(d,c) are nondecreasing in c. Check d+c=186,
1≤d≤186; this covers every positive d and nonnegative c with smaller sum.

| Envelope | Maximum | Attaining (d,c) |
|---|---:|---:|
| C | 117107133475547295360224921604486452440 | (82,104) |
| E | 136878467698691643927535622654594554800 | (102,84) |

The larger value is below B by
17216719923267012501286531872306969685. Equations (6) and (9)
prove (1)–(2). Since d≥r−1 and c≥s, (3) follows at r+s=133.

The cutoff 186 is sharp for these *two envelopes*: at total degree 187,
C(83,104)=189214352407014919546887478375468943400 and
E(102,85)=220615883232008884918498591807993576560 both exceed B.
These are failed upper-bound tests, not lists or unsafe instances.

The BLS budget is the polynomial-budget sponsor value, not either named
linear-budget benchmark P1 or P2. The same necessary condition holds for
an overflow above any larger budget, including floor(p/2^128) throughout
the BLS-to-256-bit regime. No numerical cutoff for P1, P2, MCA, or the
other three rates is claimed here.

## 5. Verification and remaining work

[CommonParameterPencil.lean](../../../ArkLib/Research/ProximityGap/Frontier/CommonParameterPencil.lean)
proves the general block-independence statement used in (7), over every
field. [CommonParameterBudget.lean](../../../ArkLib/Research/ProximityGap/Frontier/CommonParameterBudget.lean)
proves the two maxima, monotonicity in c, the complete triangle comparison,
and the exact failed comparisons at degree 187. Their printed axioms are
only propext, Classical.choice, Quot.sound. The latter file's overflow
implication explicitly takes either numerical envelope as a hypothesis;
it does not formalize the geometric application.

The [exact verifier](../../../scripts/probes/probe_common_parameter.py)
checks 17,578 degree pairs. It independently recomputes C as the coefficient
of z^c in (1−z)^(−2)(1−z²)^(−d). Its optional matrix checks reconstruct
the basis (7) and solve for the highest-degree numerator for 60 rational
pencils over the rationals. These are implementation controls.

```
python3 -B scripts/probes/probe_common_parameter.py --pencils
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/CommonParameterPencil.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/CommonParameterBudget.lean
```

[Common-agreement descent](common-agreement-quotient.md) treats the
low-degree common-parameter case. The high-degree case remains open.
The rational-curve divisibility, tensor filtration and descent above
are written arguments.
