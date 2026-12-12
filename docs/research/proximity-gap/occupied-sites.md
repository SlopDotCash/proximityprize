# Occupied sites and factors of a separant

At the four agreement counts below, a fixed differential equation of
order four has at most **5, 5, 6 or 7** distinct regular solutions
with unused contact allowance at most ten if any separant factor
passes the zero-defect test below. If a factor of order at least two has
a scalar leading coefficient in its last derivative, the caps improve
to **2, 3, 5 or 7**. Other terms of that
factor can have arbitrary ordinate degree.

These are conditional population bounds at one equation. The proof
works at arbitrary derivative order. It needs neither a proper
[Hankel cut](trajectory-obstruction.md)
nor an assumption that the equation divides every interpolation
output. Equations with large unused allowance or other separant
factors can evade the tests. No new first-failure bound follows here.

## The common allowance

Work over a field $F$ on $n$ distinct sites $a$ with fixed received
values $y_a$. Packing the components as coefficients of an
indeterminate over the original field preserves joint hits. Set
$D=k-1$, take $D<A\le n$ and write $\delta=A-D$. For a polynomial
$H(X,Y_0,\ldots,Y_s)$ of order $1\le s\le D$ use weighted degree
$\Delta$ with weights $1,D,D-1,\ldots,D-s$. Write
$S=H_{Y_s}$ for the separant and $j_sf=(f,f^{[1]},\ldots,f^{[s]})$
for the Hasse jet. A regular solution has degree at most $D$ and
satisfies $H(X,j_sf)=0$, $S(X,j_sf)\ne0$ as polynomial identities.

At each site take the order in $T$ after the forward substitution
$$
 X=a+T,\qquad Y_0=y_a+TU_0,\qquad
 Y_i=U_{i-1}+TU_i\quad(1\le i\le s)
$$
with independent variables $U_i$. Write $g_a$ for the order of $H$.
For each counted solution choose $A$ hits $E_f$ such that
$$
 t_f=\Delta(H)+\delta+s-\sum_{a\in E_f}g_a\le u .
$$
This is the [locator allowance](indicial-list.md#the-locator-and-the-variation-operator).
Forward orders add under multiplication. At a hit the specialized
polynomial has at least the forward order, by substituting the jets
of $(f-y_a)/(X-a)$ for the $U_i$.

For any factorization $S=\prod_i W_i$, including multiplicities,
write $h_{ia}$ for the order of $W_i$ and $B_i=\Delta(W_i)$.
Every $W_i(X,j_sf)$ is nonzero, so the following identity splits the
allowance into nonnegative terms.
$$
 t_f=\Delta(H)-D+s-\Delta(S)
   +\sum_{a\in E_f}\left(1+\sum_i h_{ia}-g_a\right)
   +\sum_i\left(B_i-\sum_{a\in E_f}h_{ia}\right).              \tag{1}
$$
Indeed differentiating in $U_s$ gives $T$ times the forward
separant. This proves nonnegativity in the middle sum. Weighted
degree bounds the degrees after specializing and adds on products.

Thus **every divisor** $W$ of $S$, with $B=\Delta(W)$ and forward
orders $h_a$, satisfies
$$
                \sum_{a\in E_f}h_a\ge B+\beta-u                 \tag{2}
$$
with $\beta=0$. The same inequality holds with $\beta=\delta+s$
for $W=H$. It holds with this bonus also on the sublist solving a
fixed irreducible factor of $H$. Regularity forces exactly one
vanishing factor of multiplicity one, since otherwise the product
rule gives $S(X,j_sf)=0$. The other factors have total selected
contact at most their combined weighted degree.

## The occupied-site inequality

Suppose $M\ge2$ distinct solutions obey (2) for the same $W$. Put
$m_a=\#\{f:a\in E_f\}$ and $p_a=m_a/M$. Two polynomials agree at
most $D$ times. Hence
$$
 \sum_a p_a=A,\qquad
 \sum_a m_a(m_a-1)\le M(M-1)D,\qquad
 \sum_a p_a^2\le D+\delta/M .
$$

Let $\ell\ge1$, $0\le L\le\ell$, $r\ge1$. Here $L$ and $r$ may
be rational. Suppose there is a nonzero scalar coefficient $C(X)$
of degree at most $B-\ell D+w$, with orders $c_a$ satisfying
$$
           h_a\le c_a+\ell,\qquad h_a\le (1+1/r)c_a+L.         \tag{3}
$$
We call $L$ the defect. If $\sum_a ((r+1)p_a-r)_+\le D-G$,
then necessarily
$$
             \boxed{(\ell-L)G+\beta\le L\delta+w+u.}           \tag{4}
$$
In fact, for a hit frequency $p$ the smaller of the two affine
upper bounds for $ph-c$ from (3) is maximized at $c=0$ or at
$c=r(\ell-L)$. Thus
$$
            ph-c\le Lp+(\ell-L)((r+1)p-r)_+ .
$$
Average (2) and sum this inequality over **all** sites. The charge
$\sum_a c_a$ is at most $\deg C$, even though some of the charged
sites can be missed by many words. This proves (4).

### Three choices of gap

For every $r\ge1$ the positive part is bounded by $(2p-1)_+$.
Cauchy–Schwarz applied to
$\sum_a (2p_a-1)_+=A-n/2+\sum_a |p_a-1/2|$ gives
$$
 G=\frac n2-\delta-\sqrt{\frac{n^2}{4}-n\delta(1-1/M)} .
$$
A negative radicand already excludes $M$ words.

For the integer improvement put $x_a=|2m_a-M|$ and
$N=nM^2-4M\delta(M-1)$. Then $\sum_a x_a^2\le N$.
Choose the largest $b\ge0$ of the parity of $M$ with $nb^2\le N$.
If none exists the population is impossible. Since
$(x_a-b)(x_a-b-2)\ge0$, we can take
$$
 G_*=\frac n2-\delta-\frac{N+nb(b+2)}{4M(b+1)}.               \tag{5}
$$
This bounds the mean absolute deviation by interpolating between
the two adjacent squared values, at least as sharply as taking the
square root of the mean square.

For $r\ge2$ and $M\ge3$ there is another bound. For integers $0\le m\le M$
$$
 ((r+1)m/M-r)_+\le (3m/M-2)_+
        \le\frac{(m-1)(m-2)}{(M-1)(M-2)} .
$$
The right side is nonnegative on the integers. Its last increment
is $2/(M-1)\le3/M$ and all earlier increments are smaller, so it
lies above the line ending at one. Sum over the sites, use the
bound on $\sum m_a(m_a-1)$ and take
$$
             G_{**}=\frac{2(M\delta-(n-D))}{(M-1)(M-2)}.       \tag{6}
$$
More generally use consecutive roots $j,j+1$ in place of $1,2$
and normalize the quadratic to equal one at $M$. The same argument
works for integers $0\le j\le M-2$ with $2M\le(r+1)(M-j)$.
It gives
$$
 G_j=\frac{j(2M\delta-(j+1)(n-D))}{(M-j)(M-j-1)} .
$$
For example, for large populations one may move the roots closer to
the most common site counts. A continuous alternative uses
$((r+1)p-r)_+\le (p-b)^2/(1-b)^2$ when
$0\le b\le(r-1)/(r+1)$, by comparing slopes at one. This gives
$G=D-(D+\delta/M-2bA+nb^2)/(1-b)^2$.

There is no monotonicity requirement. Excluding one population $M$
also excludes every larger population by restriction to a sublist.

## Finding a coefficient

### Any maximal pair of degrees

Give a jet monomial total degree $\ell$ and derivative weight
$w=\sum i e_i$ for slot exponents $e_i$. Choose any pair
$(\ell,w)$ maximal in the coordinatewise order among the monomials
of $W$, with $\ell\ge1$ and $w>0$. Let $C$ be any nonzero scalar
coefficient there. Among all monomials of total degree at least
$\ell$, let $b$ be the highest positive slot and $q$ its largest
exponent. For $b\ge2$ set
$$
 j=\max\left(\left\lceil w/b\right\rceil,
             \left\lceil(w-q)/(b-1)\right\rceil\right).
$$
For $b=1$ set $j=w$. Then (3) holds with $r=1$, $L=\ell-j$.

Indeed translate the ordinate by $y_a$ and keep the homogeneous
piece of degree $\ell$ in the translated jets. Lower degrees cannot
contribute. The higher degrees have weight strictly below $w$ by
maximality, so the chosen coefficient is unchanged and the piece
has weight $w$. The forward substitution now preserves homogeneous
degrees separately. The specified output monomial of weight $w$
can arise only by leaving all slots in place, with coefficient
$T^\ell C(a+T)$. Thus $h_a\le\ell+c_a$. Applying the
[top-weight contact bound](top-jet-contact.md#statement) to this
piece at translated ordinate zero gives $h_a\le\ell-j+2c_a$.
The degree bound follows from the original monomial. For $w=0$
the first inequality still holds at a maximal pair, which will
suffice at the end of a chain below.

This tests both the highest homogeneous part and the terms of
highest derivative weight, as well as any intermediate maximal
pairs. For example $b=4,\ell=4,w=13,q=1$ gives zero defect.

### Leading coefficients in successive derivative slots

For a polynomial of order $b\ge1$ and degree $q$ in $Y_b$ let
$h$ be its forward order and $d$ the forward order of its leading
coefficient in that slot. The coefficient can involve all lower jets.
Then
$$
          d\ge h-\min(q,\lfloor h/(b+1)\rfloor).               \tag{7}
$$
Use the free coordinates $Y_1,\ldots,Y_b,U_b$ instead of the $U_i$.
The change is invertible over $F[T]$ and
$$
 Y_0=y_a+\sum_{i=1}^b(-1)^{i-1}T^iY_i+(-1)^b T^{b+1}U_b .
$$
In these coordinates the coefficient of $T^i$ has $U_b$-degree
at most $\lfloor i/(b+1)\rfloor$. Returning to the forward chart
costs one power of $T$ for every further $U_b$. Thus the coefficient
of $U_b^q$ has order at least
$i+\max(0,q-\lfloor i/(b+1)\rfloor)$ minimized over $i\ge h$,
attained at $i=h$. This coefficient is $T^q$ times the forward
leading coefficient, giving (7).

In particular $h\le d+q$ and $h\le(1+1/b)d$. If the coefficient
is scalar, take $\ell=q$, $L=0$, $r=b$, $w=bq$. This covers every
affine factor involving a positive slot, regardless of the degrees
in $X$.

More generally, repeat the leading-coefficient operation any positive
number of times in successively lower last slots $b_i$, with degrees
$q_i$. In the remaining polynomial choose a maximal pair $(m,w_0)$
and scalar coefficient $C$, taking $(0,0)$ for a scalar. Put
$$
 \theta=\prod_i(1+1/b_i),\qquad
 \ell=m+\sum_i q_i,\qquad w=w_0+\sum_i b_i q_i .
$$
The selected coefficient belongs to an actual monomial of $W$.
The first maximal-pair bound and (7) give
$$
              h_a\le c_a+\ell,\qquad h_a\le\theta(c_a+m).
$$
If $\theta m\le\ell$ and $\theta\le2$, take $L=\theta m$ and
$r=1/(\theta-1)$. For example a chain ending at a scalar through
slots $(4,3)$, $(4,2)$ or $(3,2)$ has zero defect. No degree cap on
the terms discarded in each leading-coefficient step is needed.
For $\theta>2$ and $\theta m\le\ell$ the same lines yield (3) with
$r=1$ and $L=\ell-(\ell-\theta m)/(\theta-1)$ by taking their
convex combination with slope two.

## Restrictions without a good coefficient

At every selected site except at most $u$ of them, (1) gives
$\operatorname{ord}_a S=g_a-1$ in the forward chart. The leading
coefficient at $T^{g_a}$ of the forward $H$ therefore depends on
$U_s$. By the same coordinate change as in (7), if $g_a<s+1$ the
leading coefficient is independent of $U_s$, since returning to
forward coordinates at order zero sends $Y_i$ to $U_{i-1}$ for
$i\ge1$. Hence every counted word requires
$$
                         \Delta(S)\ge s(A-u).
$$
This holds also for equations nonlinear in $Y_s$.

* A divisor involving only $X$ and positive slots can be divided by
  its scalar content. The primitive divisor has order zero at every
  site, since its coefficients cannot all vanish there and the
  positive slots remain independent modulo $T$. If nonconstant,
  its weighted degree is at least $D-s$. Thus $u<D-s$ excludes it
  even for one word.
* For a bivariate divisor $W(X,Y_0)$ of ordinate degree $m$ with
  $W_{Y_0}\ne0$, at most $m-1$ polynomial words annihilate this
  derivative identically, by counting roots over $F(X)$. For every
  other counted word, at least $D-u$ selected sites must have a
  lowest homogeneous term of $W$ at $(a,y_a)$ that involves
  $Y_0-y_a$. Indeed forward order equals ordinary multiplicity
  there. Differentiation lowers this order by at most one and does
  not lower it if the lowest part is independent of the ordinate.
  The derivative along the word has degree at most $B-D$. Apply
  (2) and subtract. The argument works for every such divisor,
  with the actual deficits shared as in (1).

For example $Y_0-R(X)$ can have contact one at every site matching
$R$ while its leading coefficient pays nothing. Its maximal pair
has weight zero and allows full defect. The tests do not exclude
this residual case in general.

## Population tests at production length

Take $n=2^{30}$, $s=4$, $u=10$ and $D=k-1$. The agreement counts
are those of [half rate](reduced-half.md), [quarter rate](weighted-quarter.md),
[eighth rate](final-eighth.md) and [sixteenth rate](graph-sixteenth.md).
The hypotheses on the equation and allowance are additional.

| Rate | $A$ | $\delta$ | Cap at $L=0$ | Cap also assuming $r\ge2$ | $\lfloor G_*(1024)\rfloor$ | Excluded $L/\ell$ below |
|---|---:|---:|---:|---:|---:|---:|
| $1/2$ | 723,288,418 | 186,417,507 | 5 | 2 | 53,365,314 | 22.25% |
| $1/4$ | 474,369,421 | 205,933,966 | 5 | 3 | 71,464,155 | 25.76% |
| $1/8$ | 310,710,570 | 176,492,843 | 6 | 5 | 45,882,249 | 20.63% |
| $1/16$ | 204,309,249 | 137,200,386 | 7 | 7 | 24,095,914 | 14.93% |

For a divisor of $S$ we have $w\le4\ell$. Thus at zero defect it
suffices to find $G>14$, using (5) for the first cap and (6) for
the second. The last column rounds down
$(G_*(1024)-14)/(\delta+G_*(1024))$, a sufficient strict exclusion
threshold for 1,024 words. The margins also cover larger allowances
and higher orders whenever $s+u/\ell<G$ at zero defect. For $H$
itself or a common vanishing factor, even $M=2$ at zero defect is
impossible if $\delta+s>w+u$, since $G_*(2)=0$.

Run the [exact verifier](../../../scripts/probes/fourth_order_lists/occupied_sites.py)
with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/occupied_sites.py
~~~

It checks the four profiles by integer and rational arithmetic,
tests the site inequalities at finite parameters and checks the
composition of leading coefficients through order six. The
[Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/OccupiedSites.lean)
checks the site and aggregate bounds for $r=1$ with integer inputs
and the parity estimate in (5). It takes the contact inequalities
and the pairwise moment bound as inputs. The forward substitution
and the general rational bounds are written proofs.
