# How many local functions does a bad family need?

For any nonjoint family above the 128-bit budget, choose **one actual witness**
for every distinct bad label. A construction that lets each coordinate switch
between two affine functions of the label must fail at the quarter, eighth and
sixteenth rates. It still fails if a bounded number of coordinates is exempted.
At the eighth rate, over half the coordinates must be exempted.

The basic counting theorem, the operational witness selection and the
interleaved Reed–Solomon instance are in
[AffineSiteChoices.lean](../../../ArkLib/Research/ProximityGap/Frontier/AffineSiteChoices.lean).
The weighted version, higher degrees and agreement-sensitive estimates below
are written results with an [exact rational replay](../../../scripts/probes/probe_affine_site_choices.py).
These are necessary conditions on a construction. They give no unconditional
improvement to a first-failure interval.

## The affine count

Let $C$ be a linear code over $F$ with alphabet an $F$-vector space $V$.
Different words agree on at most $K$ of $n$ sites. For interleaved RS
on an arbitrary injective grid this holds with $K=k-1$ for $k>0$, by
projecting to any differing row. The width can be arbitrary.

Take $L>0$ distinct labels $z$ for the received pair $u,v$. For each, choose
a codeword $w_z$ agreeing with $u+zv$ on a support on which at least one
of $u,v$ does not extend to a codeword. This is the witness-local condition
in the operational event. Additional joint supports are permitted.

Let $t_i$ be the least number of affine functions $a+zb$ in $V$ whose
graphs together contain all $(z,w_z(i))$ at site $i$. Each site chooses
its own functions and can reassign the labels independently. Then

$$
  \sum_i t_i^{-2}\ \le\ K+\frac{n(n+1)}{L}.                    \tag{1}
$$

To see this, sample three labels $x,y,z$ independently with replacement.
If the fractions assigned to the local functions at site $i$ are $p_j$,
the probability they choose the same function is $\sum_j p_j^3\ge t_i^{-2}$.
For $x\ne y$, interpolate the two codewords to a unique affine trajectory
$P+XQ$ in $C$. At every site counted by the triple, $w_z(i)=P(i)+zQ(i)$.
This charges at most $K$ sites unless $w_z=P+zQ$.

For this last exception, each such $z$ has a site in its chosen support
where $P(i)\ne u(i)$ or $Q(i)\ne v(i)$. Otherwise $P,Q$ would extend both
rows on that support. Since two different affine functions agree at most
once, this site certifies only one label on this fixed trajectory. Hence
at most $n$ labels are exceptional. Pay $n$ sites each time, and also when
$x=y$, to get (1). This step would be invalid for arbitrary witnesses
chosen on unrelated joint supports.

For $L>t^2 n(n+1)$ integrality gives the Lean conclusion

$$
  |\{i:t_i\le t\}|\le t^2K.
$$

At $n=2^{30}$ and any field at least as large as the BLS scalar field,
an over-budget family has $L\ge154095187621958656428822154526901524486$.

| Rate | Local choices allowed | Sites where more choices are necessary |
| --- | ---: | ---: |
| $1/2$ | 1 | 536,870,913 |
| $1/4$ | 2 | 4 |
| $1/8$ | 2 | 536,870,916 |
| $1/16$ | 2 | 805,306,372 |
| $1/16$ | 4 | 16 |

## Increasing the degree of each local function

For degree at most $b\ge0$ let $t_i(b)$ be the corresponding cover number.
The same argument with $b+2$ labels gives

$$
  \sum_i t_i(b)^{-(b+1)}
  \le K+\frac{n}{L}\left(\binom{b+1}{2}+\max(1,b)n\right).
$$

Pay for a repeat among the first $b+1$ labels by a union bound. Otherwise
they determine one polynomial in the label, with coefficients in the code
by linear interpolation. At each label explained globally, some site of
the chosen support must have a **nonzero polynomial** difference from
$u(i)+Xv(i)$. Indeed, if every difference vanished identically there,
the constant and linear coefficients (taking a missing coefficient to be
zero) would extend both rows. At that site project to a nonzero scalar
coefficient by a linear functional. The resulting polynomial has at most
$\max(1,b)$ roots. Summing over sites proves the claim. In particular at
rate $1/16$ even two **cubics** per site require at least 16 exceptions.

## Charging the actual agreements

Write $p$ for the fraction matching the received value at a given site.
Across all sites $\sum p\ge A$ when each chosen word has at least $A$
agreements. For MCA use $d=3$, and put $U=K+n(n+1)/L$. For an ordinary
list of $L$ distinct words use $d=2$ and $U=K+(n-K)/L$. In the list case
local choices are constant values and the collision upper bound follows
by sampling two words. In both cases $U$ bounds the sum of the local
collision probabilities, regardless of the local assignments.

Select sites covered by at most $t$ choices. At an unselected site pay
at least $p^d$ by grouping all matches together and treating the remaining
labels singly. At a selected site with $t>1$ and $p\ge1/t$, pay at least

$$
 f_t(p)=p^d+(1-p)^d/(t-1)^{d-1}.
$$

Indeed, for MCA assume $L>t^2$. If none of the at most $t$ affine functions
equals the received function, they account for at most $t$ matches, fewer
than $L/t$. Thus we can group all matches into one class, leaving at most
$t-1$ classes. For lists the received symbol must likewise be present.
When $p<1/t$ use the constant lower bound $t^{1-d}$ instead. These pieces
form a convex function with horizontal tangent at $1/t$. For $t=1$ the
selected site always pays one.

Choose $0\le s<1$, $D=d s^{d-1}$ and $H=(d-1)s^d$. At every site the
tangent $Dp-H$ is valid. On a selected site add the extra amount

$$
 G=x^d+(t-1)y^d-Dx+H,
 \qquad x+(t-1)y=1,\quad x^{d-1}-y^{d-1}=s^{d-1},
 \quad 0\le y\le x.
$$

This is the tangent at $x$ to the selected-site bound. For $t=1$ just
use $x=1,y=0$ and omit the second equation, since $p\le1$. Whenever
$G>0$, at most $\lfloor(U-DA+nH)/G\rfloor$ sites can be selected.
For $d=3$ and $t>1$ one can choose rational parameters by taking
$(s,x,y)=(1-u^2,1+u^2,2u)/(1+u^2+2(t-1)u)$ for $0<u\le1$.

The following error counts are test points from the
[MCA](full-prize-review.md) and [list](grand-list-experiments.md) bounds.
The conclusions are conditional on an over-budget family existing there.
The replay uses the minimum $L$ above in both upper bounds.

| Rate | MCA agreements | $t$ | Sites needing more than $t$ affine functions | List agreements | Sites needing more than two symbols |
| --- | ---: | ---: | ---: | ---: | ---: |
| $1/2$ | 729,192,938 | 1 | 573,284,179 | 722,348,999 | 414,696,391 |
| $1/4$ | 485,638,819 | 2 | 4 | 474,079,599 | 751,528,647 |
| $1/8$ | 321,973,999 | 2 | 538,956,516 | 310,672,118 | 911,461,635 |
| $1/16$ | 213,711,672 | 2 | 808,490,913 | 204,297,452 | 990,928,838 |

At the last list point, even **sixteen** symbols per site require
411,237,934 exceptions. The argument allows arbitrary dependencies between
all local assignments. To evade the test a construction must use diverse
local values on many sites or concentrate its gain at fewer agreements.

Run `python3 -BO scripts/probes/probe_affine_site_choices.py` to print the
rational parameters and bounds. The parameter search chooses a certificate.
Each reported bound follows by direct substitution, without requiring an
optimal search. The script also checks 9,300 small occupancy and tangent cases.
