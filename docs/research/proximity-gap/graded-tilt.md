# Using the graded degree of the deleted product

For $n=2^{30}$ and any injective grid over a prime field of order
$p\ge P_{\rm BLS}$, the following agreement counts suffice to keep the
list within $\lfloor p/2^{128}\rfloor$ at every positive interleaving
width. The entries are computer-assisted written bounds. The exact
first failing error counts remain open.

| Rate | Agreements $A$ | Safe errors | First failure at least | Gain over [clipped terminal](clipped-terminal.md) |
|---|---:|---:|---:|---:|
| $1/2$ | 723,894,786 | 349,847,038 | **349,847,039** | 9,639 |
| $1/4$ | 475,526,093 | 598,215,731 | **598,215,732** | 368 |

We use the same primary and auxiliary supports, including their clipping
inequalities. The initial ranks and moments therefore stay the same.
What changes is which monomials can occur **after division**. If the
product has large graded degree, the quotient has fewer monomials.
If its graded degree is small, a coefficient controlling contact has
few roots. At half rate one further product can survive, so the
terminal charge must be checked again.

## The quotient test

Let $t$ be the total jet degree of a monomial and $x$ its degree in
$Y_1,\ldots,Y_4$. Use the same $\alpha t+\beta x\le C$ as for the
initial support. Let $G$ be the current product, with degrees $(d,w,q)$
in total, derivative weight and last variable. Write $\mu$ for the
maximum of $\alpha t+\beta x$ over its monomials. This is additive on
nonzero products since their highest homogeneous parts multiply in a
domain.

In the [quotient comparison](clipped-rank.md#quotients) we can use
any certified lower bound $\mu_0\le\mu$ in the loss. First use the
actual $\mu$ for both sources at step $i$. The intermediate ranks
cancel on that same support. The remaining width differences are
nonnegative, so it is safe to enlarge the support to

$$
t\le v-id,\quad h\le W-iw,\quad r_4\le c-iq,\quad
\alpha t+\beta x\le C-i\mu_0,
$$

where $h$ is monomial weight and $r_4$ the exponent of $Y_4$.
If $C-i\mu_0<0$ the layer is empty. Otherwise we also truncate $t$
at $\lfloor(C-i\mu_0)/\alpha\rfloor$ for the positive slopes here.

To make the degree convention explicit, put $D=k-1$ and take
$\Delta_*(G)+w\ge Dd+e$. The ordinary choice is $e=0$.
The inequality $h\le W-iw$ gives
$h-i\Delta_*(G)\le W-i(Dd+e)$. Thus for allowance $\eta$ we
sum the same upper bounds
$$
(u+\eta)_+-u_+,\qquad u=mA+W-i(Dd+e+\eta)-Dt.
$$
The expression is nondecreasing in $u$. The tests below replace
$\mu_0=\alpha d$ only in the specified large-degree branches.

## Half rate

For $(d,w,q)=(11,7,1)$ write $G=S Y_4-P$. The tilt is $3t+2x$.
Here $q=1$ means that only one irreducible factor remains.

* **If $\mu\ge37$**, use the isolated support with $\mu_0=37$,
  improving the former $33$. Keep the ordinary allowance $A-D+4$.
* **If $\mu\le36$ and $S$ involves $Y_3$**, use the linear support
  and its existing mixed test at $(9,7,1)$. The argument below
  explains why it now covers degree eleven.
* **If $\mu\le36$ and $S$ omits $Y_3$**, stop and charge the
  surviving factor on its direct chart.

Indeed, in the second case $C_*=G_{Y_4Y_3}$ is a nonzero polynomial
in $X,Y_0$, since the two slots use all seven units of weight.
A term $Y_0^jY_3Y_4$ has graded degree $3j+10$, so $j\le8$.
The [mixed local inequality](shared-contact.md#1-a-mixed-derivative-extends-the-hit-frequency-argument)
holds without a bound on $d$. Its frequency argument only uses $d\le10$
to bound $\deg_{Y_0}C_*$ by eight. In particular, for contact $g_a$
at $(a,y_a)$ the maximal-weight block gives
$(Y_0-y_a)^{g_a}\mid C_*(a,Y_0)$. At $g_a\ge9$ this specialization
vanishes identically, including at missed sites. At most eight
trajectories satisfy $C_*(X,f)=0$ identically. The degree bound on the
others is still $\Delta_*(G)-2D+7$. Hence the same frequency allowance
$\Gamma+7$ and $n^2$ exception budget apply. Increasing $d$ from nine
to eleven only shrinks the loss at fixed allowance.

The distinction between the last two cases matters for poles.
When $S$ depends on $Y_3$, differentiating $P/S$ can raise the pole
order by more than one. We rely on the mixed deletion in that case.
For the surviving case, regularity means $S(X,j_4f)$ is not identically
zero. It is therefore invertible at a transcendental Taylor centre,
even if it vanishes at some grid points. Since $S$ omits $Y_3$, the
[direct recurrence](coupled-incidence.md#5-the-charts-used-for-final-factors)
has denominator at most $S^{h+1}$ at offset $h$. This gives the direct
multiplier $V_3(10,4)=3136/9$.

For the 70 original cells keep the previous charge formulas evaluated
at the new $A$. For the extra cell we use a single copy of the primary
outside bound, since $39^3=59319\le54(39-3)^2=69984$ in the
[cofactor estimate](codimension-two-jets.md#the-second-equation-on-each-factor).
The verifier also compares against the pinned cost directly. Every
earlier product had last degree at least two, so only the higher
support could have been used. With $B=kn/A$ the extra cell therefore
costs at most
$$
 C_{\rm off}/2+44n^2+
 J(68,36;5392,2896)B^3+(3136/9)B^4,
$$
where $C_{\rm off}$ denotes the doubled outside bound. The deletion
multiplier is $28101801650/3$. The isolated support cannot have been
charged earlier since a deletion at last degree one leaves no factor.

## Quarter rate

For $(w,q)=(8,2)$ the nonzero coefficient $B_*=[Y_4^2]G$ belongs
to $F[X,Y_0]$. With the tilt $t+4x$, a term $Y_0^jY_4^2$ costs
$j+10$. Thus $\mu\le19$ implies $\deg_{Y_0}B_*\le9$.
The [frequency proof](filtered-incidence.md#high-contact-on-the-quadratic-product)
then applies at all total degrees, since contact at least ten forces
$B_*(a,Y_0)=0$ identically and there are at most nine exceptional
polynomial roots. Through degree eleven the original frequency proof
applies regardless of $\mu$.

For $d\ge12$ and $\mu\ge20$, use the higher support with
$\mu_0=20$ at $(12,8,2)$. Use the successive
[shared-contact alternatives](shared-contact.md#multiple-thresholds-for-one-product)
at thresholds
$$
200,1600,12000,100000,500000,2000000,6000000,14000000.
$$
Each failed threshold $u$ uses the preceding allowance and the lower
bound $D-4+4(A-u)+5(D-4-u)_+$ on $\Delta_*$. In its branch $Dd+e$
is the maximum of $Dd$ and that fixed lower bound plus eight. This
is nondecreasing in $d$ even when $e$ decreases. With the tilt bound
fixed at 20, the degree-twelve test therefore covers all larger degrees.
The other cuts and terminal charges are unchanged in form.

## Reproduction

Run the [verifier](../../../scripts/probes/fourth_order_lists/graded_tilt.py)
from the repository root with assertions enabled.

```sh
python3 -B scripts/probes/fourth_order_lists/graded_tilt.py
```

It compares 48 small clipped losses with direct enumeration, then
regenerates both primary margins, every auxiliary rank and loss, and all
terminal costs. It emits one JSON record per rate.

| Rate | Cuts | Cells | Maximizer | Complete ceiling |
|---|---:|---:|---|---:|
| $1/2$ | 9 | 71 | $(11,7,1)$ | 152296575480446685133365214274494438660 |
| $1/4$ | 25 | 115 | $(19,7,1)$ | 152836214624803469361739257537988344308 |

Both ceilings are below $154095187621958656428822154526901524485$.
The half-rate isolated margin is $668948212782332386541295833$.
The first quarter-rate threshold at $(12,8,2)$ has margin
$1569960927899255964118137$. Repeating these two tests at $A-1$
gives $-756869124555740308757960673$ and
$-1267858084952550015959370$ respectively. These are failures of
the particular certificates. They do not prove that a list exceeds
the budget at one more error.
