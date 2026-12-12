# Two ends of the Taylor band

The order-three equation in the [cross-order argument](cross-order-lists.md)
can be obtained with fewer agreements. The new step is to keep track of
**both ends** of the first coordinate in the weighted evaluation problem.
Near one end the lattice has little room between three ordered coordinates.
Near the other it has little remaining total weight. A single polynomial
can remove the middle planes and leave only these two small sets. Their
populations can be bounded by triangular counts and summed at multiplicity
above $10^5$ without constructing the matrices.

The [integer verifier](../../../scripts/probes/fourth_order_lists/band_rank.py)
computes these estimates and the earlier order-four costs. The argument here
is a written rank bound. The gains alone do not determine the first failure.

## Local problem

Use the [tilted support](hilbert-slices.md#an-additional-inequality-on-the-derivative-exponents)
with third-order parameters $m,W,v,c,B$. At jet degree $t$ and block $y$, write
$$
 b=1+\min(W,\lfloor(B+t)/3\rfloor),\quad
 M=m+y-t,\quad z=b-M.
$$
Use the same split as in that reference. Consider only the improved row
interval with $1\le y,M<b$. The [Taylor rank identity](taylor-hilbert-lists.md#converting-the-matrix)
gives an upper bound $C'(t,M)-C'(t,y)+H$, where $H$ is the dimension of the
span of $x^i q^j u^r$, $i+2j+3r<y$, on
$$
 P=\{t\ge x\ge q\ge u\ge0,\ u\le c,\quad
     M\le S=x+q+u<b,\quad 3S-x\le B\}
$$
in integer coordinates. The earlier bound for $H$ starts at $C_c(t,y)$,
the count with $i+j+r\le t$ and $r\le c$. It discounts three disjoint
sets contained in the union
$$
 r\ge z,\qquad 3i+2j+r>3t-M,\qquad j+2r\ge z+c.                 \tag{1}
$$
The old discount can be smaller than the size of this union. All new
discounts below are justified in addition to the old one.

## The tilt cuts two corners

Write $(a)_d$ for the falling factorial. The field characteristic is
greater than $2W+v+1$ as in the earlier calculation. Each of the
following products has unique highest weighted monomial
$\pm x^i q^j u^r$ for weights $1,2,3$.
$$
 (t-x)_i q^j (S-M)_r,\qquad
 (x-j-r)_i(q-r)_j(u)_r.
$$
If the first product is nonzero, then $x\le t-i$ and $S\ge M+r$.
If the second is nonzero, then successively $u\ge r$, $q\ge j+r$,
$x\ge i+j+r$. Thus $3S-x\le B$ permits the simultaneous reductions
$$
 i+3r\le B+t-3M,\qquad 2i+5j+8r\le B.                        \tag{2}
$$
An omitted monomial is replaced by monomials of strictly smaller weight.
Together with the earlier reductions, this produces a spanning set
closed under decreasing any exponent.

For $t<W$ use the first inequality of (2). Let $Y$ be the last block
of a subinterval, and evaluate $M,z$ there. Put
$$
 E_y=y-B-t+3(m+y-t)-1,\quad U=3(Y-1)-3t+M,
$$
$$
 r_0=\max(0,\lceil U/8\rceil,\lfloor(Y-t)/2\rfloor),\quad
 r_1=\min\left(z-1,c,\left\lfloor
       \frac{z+c-1-\lfloor(E_Y-1)/2\rfloor}{2}\right\rfloor\right).
$$
For every $y$ in the subinterval and $r_0\le r\le r_1$, take
$$
 i=B+t-3(m+y-t)+1-3r+a,\qquad a,j\ge0,\quad a+2j<E_y .
$$
These indices violate the first inequality in (2). They have $i\ge0$
since $B+t\ge3(b-1)$ and $r\le z-1$. They have weight below $y$,
and $i+j+r\le Y-1-2r\le t$. The first and third violations in (1)
are excluded by $r_1$. The second is excluded by
$3i+2j+r\le3(Y-1)-8r\le3t-M$. Thus the extra discount is
$$
 \max(0,r_1-r_0+1)\sum_y g(E_y-1),
 \qquad g(d)=\#\{a,j\ge0:a+2j\le d\}.
$$
Here $g(d)=\lfloor(d+2)^2/4\rfloor$ for $d\ge0$, and zero otherwise.
The verifier takes subintervals of at most 256 blocks. Within each,
$E_y$ has slope four, so one strided prefix gives the sum.

For $t\ge W$ let $Y$ denote the end of the whole improved interval.
Use further savings only if $U\le0$. When also $Y\le3z$ and
$2(Y-1)<3(z+c)$, none of (1) is possible by the weight bound. The
second inequality of (2) then gives an additional discount
$C_c(t,y)-C'(t,y)$ for every block in the interval, using the
tilt-loss prefix already computed for the source.

## Removing the middle planes

Continue with $t\ge W$, $U\le0$, now evaluating $M$ at the individual
block $y$. Put
$$
 a=\lfloor M/3\rfloor,\qquad d=y+a-b,\qquad s=y-4d.
$$
Use this step only for $d>0$. Set $l=\lfloor(3d+2)/4\rfloor$ and
$h=3d-l$. All points of $P$ have $a\le x<b$. Leave the first $l$
and last $h$ planes, and multiply by the polynomial
$$
                 \prod_{a+l\le e<b-h}(x-e).
$$
The number of factors is $b-a-3d=s$. Replace each retained monomial
with $i\ge s$ by this product times $x^{i-s}q^ju^r$. This is a unit
triangular change on the retained spanning set. The changed terms can
contribute rank at most the total population of the planes left over.

* At $x=a+e$ we have $2(x-q)+(q-u)\le3x-M\le3e$. The two nonnegative
  differences determine $q,u$, giving at most $g(3e)$ points.
* At $x=b-1-e$ we have $(q-u)+2u\le e$, giving at most $g(e)$ points.

Let $F(w)$ count nonnegative triples of weight $i+2j+3r<w$. Exactly
$F(4d)$ monomials have $i\ge s$ before the cuts. They are all available
if, at the last block $Y$ with parameters $d_*,z_*$, we check
$$
 4d_*\le Y,\qquad 4d_*\le3\min(z_*,c+1),\qquad
 2(4d_*-1)<3(z_*+c).
$$
Indeed $s$ decreases with $y$, and the tail has $2j+3r<4d$.
This gives $r<z$, $r\le c$ and $j+2r<z+c$ since
$3(j+2r)\le2(2j+3r)$. The middle violation in (1) is excluded by
$U\le0$. When taking the tilt discount as well, check
$6(Y-1)+2(4d_*-1)\le3B$. This works because the tilt weight is
$2(i+2j+3r)+j+2r$. Thus the high-$i$ terms occur in the chosen
spanning set, even after the other reductions.

Consequently the additional discount for this block is
$$
 \max\left(0,F(4d)-\sum_{e=0}^{l-1}g(3e)-\sum_{e=0}^{h-1}g(e)\right).
$$
The function of $d$ can be tabulated once. Since increasing $y$ by
three increases $d$ by four, three strided prefix differences suffice
per layer. The choice of widths is motivated by the leading volumes.
The two populations grow like $9l^3/12$ and $h^3/12$, respectively.
Balancing their derivatives suggests $h=3l$ at fixed $h+l$. For
$h+l=3d$ the combined leading cost is $81d^3/64$, below the leading
count $64d^3/36$ of the removed terms. The verifier uses integer counts
throughout.

## From local ranks to lists

Use the order-three profiles in [the cross-order proof](cross-order-lists.md)
and subtract the three additional discounts from its local rank bound.
Let $R$ denote the resulting rank bound and let $S_0,S_1$ be the number of
jet monomials and sum of their jet degrees. With $D=k-1$, choose
$$
 L_3=1+\left\lfloor\frac{nR+D S_1}{S_0}\right\rfloor,\qquad
 A=\lceil L_3/m\rceil.
$$
If $Dv\ge L_3$, remove the top layer and repeat. The verifier permits
this removal only at $v\ge W+m$, where the rank is zero and the layer
size is constant because total weight dominates jet degree in the three
derivative variables. This guarantees positive source widths and strict
surplus $L_3S_0-DS_1-nR>0$. For the unchanged order-four parameters
$m_4,L_4$, decrease the required multiplicity $l_4$ until
$L_4+(l_4-1)(A-D)\le m_4 A$. Recheck the complete list charge with
this value and the new $v$ and $A$.

For $n=2^{30}$, $p\ge P_{\rm BLS}$ prime, all injective grids and
positive widths, the resulting safe error counts for list budget
$\lfloor p/2^{128}\rfloor$ are as follows. Each first failure is at
least one more than the safe count.

| Rate | Safe errors | Extra over cross-order | $A$ | $v$ | $l_4$ | $L_3$ |
|---|---:|---:|---:|---:|---:|---:|
| 1/2 | 348,363,499 | 49,300 | 725378325 | 182639 | 47 | 98709482405219 |
| 1/4 | 595,369,709 | 194,126 | 478372115 | 393631 | 64 | 105735545150681 |
| 1/8 | 757,967,437 | 243,620 | 315774387 | 479951 | 89 | 64417974910824 |
| 1/16 | 864,207,329 | 238,403 | 209534495 | 562952 | 87 | 37779069277407 |

| Rate | $R$ | Source surplus | Ceiling of list charge |
|---|---:|---:|---:|
| 1/2 | 75109585305877583356835 | 664246335670046085 | 149204033348931881673973953571547946538 |
| 1/4 | 1884846486845476574924709 | 14107652091389527038 | 136054003105712760432866238776879362632 |
| 1/8 | 2091576006034388984982837 | 49441681608990377793 | 95656958903211406673289457329022749957 |
| 1/16 | 1783878828745412812643942 | 78267599584166423542 | 102118610179076294554650044920058160816 |

The verifier checks the previous four source and rank figures before
applying the discounts, recomputes the unchanged order-four ranks and
checks the new cross-order charge. Running it with `--small` compares
the improved intervals against independent elimination of 129 origin
blocks in characteristic 65537. The [rank obstruction](band-rank-barrier.md)
gives a separate limit on what exact ranks in this framework can prove.
