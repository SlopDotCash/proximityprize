# A union of 7,000 pole centers at BLS

The first overflow is **524,287,870 errors** even when one arbitrary received word collects messages from **7,000 distinct rational centers** of the simple size-130 model. The pole, translation, multiplier, reference and path target can vary. There is no limit on the number of size-130 presentations giving the same rational function. The result also admits size 129 as specified below. This is a written proof with an [exact arithmetic verifier](../../../scripts/probes/probe_multiple_pole_centres.py). The number 7,000 is sufficient for this result. The unrestricted first failure remains open.

## Scope

Use the [arbitrary-center models](arbitrary-pole-centres.md) over the BLS scalar field, with the same conventions for packed interleavings. Put $h=2^{22}$, $n=256h$, $k=128h$ and
$$
 B=154095187621958656428822154526901524485.
$$
Allow any $a\in\mu_{256}$ and normalize each presentation by $Y=X^h/a$. With $D(Y)=Y(Y-1)$ the rational center and its messages are
$$
 C=F+H R(Y)/D(Y),\qquad f_T=C-H L_T(Y)/D(Y).
$$
Rotating the grid by an $h$th root of $a$ gives the earlier normalization. For size 130 allow ordinary simple supports of any one constant target per presentation, and the extension allowing $-1$ for references of target seven. For size 129 use ordinary simple supports of one constant target. In all cases $D\mid R-L_T$, $\deg F<k$, $H\ne0$ and $\deg H<(131-|T|)h$.

A center may carry any number of size-129 presentations with $H=U+X^h V$, $\deg U,\deg V<h$, where $V=0$ or $U,V$ are linearly independent. If a size-129 presentation has $V\ne0$ and $U,V$ dependent, allow that presentation alone at its rational center. This last convention permits an arbitrary single presentation of any of the three models per distinct center. No disjointness of message sets or hit sets is assumed.

We prove that the union contains at most $B$ distinct messages with at least $131h+131=549453955$ hits. At $131h+130$ the [one-center construction](pole-palette.md#exact-counting) already exceeds $B$.

## Why equal rational centers can be grouped

Discard empty presentations. Replace $R$ by any member's monic locator, adjusting $F$ to that member, without changing $C$ or the messages. If a target-seven reference allowing $-1$ is already given, keep it. In each case with more than one presentation permitted at this center, $H$ is nonzero modulo $X^h-a$. Since $R(1)\ne0$, at least one point of that fiber is a genuine pole. The only possible other pole locations are zero and infinity, so equality of rational functions determines $a$.

Work now in the common coordinate $Y$ and write $H=U+YV$ with a rescaled $V$. In the Laurent expansion of $C$ at infinity, the terms of degree at least $k$ are $Y^{128}W$, where $W=H$ at size 130 and $W=V$ at size 129. Thus $W$ is fixed. Reducing $D C$ modulo $Y$ and $Y-1$ fixes the two polynomials of degree below $h$
$$
 U R(0),\qquad (U+V)R(1).
$$
For size 130 take $V=0$, $U=H$. The types can be distinguished. At size 129 with $V=0$, $W=0$. At size 129 with independent $U,V$, the first residue and $W$ are independent. At size 130 the first residue is a nonzero multiple of $W$.

At size 130 both joint values $R(0),R(1)$ and $H$ are therefore fixed. At size 129 with independent $U,V$, the first residue determines the direction of $U$, and the coefficient of $V$ in the second determines $R(1)$. Hence $U$ and $R(0)$ are fixed as well. When $W=0$ the residues determine $R(1)/R(0)$.

In all these cases the constant target is unique among the ordinary references. Indeed $R(0)$ is a root of unity in $\mu_{256}$, so ratios of pole values between references lie in that group. A difference of constant path targets $t-t'$ then gives the vector $(t-t')\mathbf1$ in the [profile kernel](quotient-escape.md#residuals-and-profile-rigidity). The path matrix $P$ has $PP^\top$ row sum $1+2+\cdots+64=127$. Since $0\le t,t'\le14$, the squared metric length $64(t-t')^2/127$ is below 135. The exclusion forces equality. In the $W=0$ case the [path identity](pole-palette.md#the-locator-constraints) fixes $R(1)^2/R(0)$, so the ratio already found determines both joint values and then $U$. The identity holds also at odd size, since $(1-z)^2/(-z)=(1-z)(1-z^{-1})$.

We may thus count all messages from this center inside one presentation using the common $H$ and joint values, taking the larger target-seven model if present. The dependent size-129 exception above avoids inferring uniqueness from proportional residues.

## Separation measured on the received word

For a center $C$ let $t_y$ count disagreements with the received word over each ordinary $y$ in its normalized coordinate. Include disagreements where $H$ vanishes. Write $d=\sum_y t_y$. If $C,C'$ are distinct, then
$$
 d+d'\ge120h+1.                                               \tag{1}
$$
At least $252h$ sites are ordinary for both. At least $252h-d-d'$ of these are common agreements. The nonzero polynomial
$$
 X^h(X^h-a)(X^h-a')(C-C')
$$
has degree at most $132h-1$ by the bounds on the multipliers and references, even when $a=a'$. Root counting gives (1).

We use the [ordinary value and pole counts](arbitrary-pole-centres.md#from-changed-symbols-to-population-bounds)
$$
 U_0=107\cdot10^{29},\qquad U_5=3\cdot10^{30},\qquad
 P_0=64h\cdot10206486516250019296066673 .
$$
For ordinary supports put $w_T=\sum_{y\in T}t_y$. Write $a_T,p_T,e_T$ for the hits with nonzero multiplier over the opposite, over the pole, and on changed ordinary sites respectively. Every qualifying member satisfies
$$
 132+w_T\le a_T+p_T+e_T,\qquad
 \sum p_T\le P_0,\qquad \sum e_T\le dU_0.                      \tag{2}
$$
Indeed at most $|T|h-w_T$ unchanged support sites and at most $(131-|T|)h-1$ multiplier zeros are available. Counting disagreements at zeros is valid because those sites are misses. For [supports containing the opposite root](arbitrary-pole-centres.md#including-the-opposite-root) remove that root, obtaining 129 ordinary roots of target five. Use these for $w_T$. Then (2) holds with an extra $h$ on the left and $U_5$ in place of $U_0$.

## A center with many disagreements

Suppose $d\ge mh$ for an integer $m>0$. Normalize $x_y=mt_y/d$, so $0\le x_y\le1$ and $\sum x_y=m$. Split off supports with $\sum_{y\in T}x_y<\lambda$, where $\lambda>1$. On the rest $w_T\ge\lambda d/m$. Since $a_T\le h$, (2) bounds the remaining ordinary and additional opposite populations respectively by
$$
 R=\frac{mhU_0+P_0}{(\lambda-1)h},\qquad
 S=\frac{mhU_5+P_0}{\lambda h}.
$$
For example the first charge is at most $(dU_0+P_0)/(\lambda d/m-h)$, decreasing in $d$.

For fixed path target sum $z^{|T|}w^{-\sum_{y\in T}x_y}$ over **all** ordinary supports of that target, with $z\ge1$, $w>1$. This is convex in the vector $x$, so its maximum on the cube slice occurs at a binary vector. Indeed two fractional entries can be moved in opposite directions to endpoints, preserving the sum without decreasing the maximum. Integrality of $m$ precludes a single fractional entry. Thus it suffices to mark $m$ roots.

Let $Z_j(i,t)$ bound the sum on a tree of $j$ levels with $i$ marked roots and path target $t$. Start with $Z_0(0,0)=1$ and zero at invalid indices. For a root node with $r=0,1,2$ marks let
$$
 (c_0,c_1,c_2)=\left(1,\ z(2-r+r/w),\ z^2 w^{-r}\right).
$$
These count selection of zero, one and two roots in the inverse pair. Use the recurrence
$$
 Z_j(i,t)=\max_{u+v+r=i}\sum_{b=0}^2 c_b Z_{j-1}(u,t-b)Z_{j-1}(v,t-b).
$$
The child placements may be optimized separately for each occupancy, giving an upper bound. Set $L=w^\lambda\max_t Z_7(m,t)/z^{129}$. The discarded populations are at most $L$ at size 129 and $L/z$ at size 130. Accordingly a whole presentation costs at most
$$
 Q_m=\max\{L+R,\ (1+1/z)L+R+S\}.                              \tag{3}
$$
The second entry covers size 130 including the possible extra opposite family. The verifier scales each node by $(qw)^2$ for $z=p/q$, so all table entries are integers after scaling.

| $m$ | $z$ | $w$ | $\lambda$ | $\lfloor Q_m\rfloor$ |
|---:|---:|---:|---:|---:|
| 119 | 5/2 | 8 | 55/3 | 95838934920231348989979174212212 |
| 75 | 7/4 | 16 | 7/2 | 430076720516513658199426888630819 |
| 60 | 13/8 | 16 | 5/4 | 6575035637415452867700220325955158 |
| 45 | 11/8 | 16 | 5/4 | 36238464067009637611066935960075552976 |

## A center with few disagreements

Use the earlier bounds on the sum of the largest $J=\lceil h/132\rceil$ opposite labels. For size 130 and target seven write $T$ for this bound and $T_1$ for the single-label bound. Use $T'$ for every other ordinary case. The [histogram and Fourier calculation](arbitrary-pole-centres.md#from-changed-symbols-to-population-bounds) gives
$$
 T=153417495687291830702750301731284298590,\quad
 T_1=54779658828376362611629642186336355,\quad
 T'=132526434114440420700228186687331885170 .
$$
Write $T_*$ for the [single-forbidden-root bound](arbitrary-pole-centres.md#heavy-fibers) $(J\tau+\text{maximum doubled excess})/512+JC\epsilon$ there. Put $I(b,U)=(bU+P_0)/132$. For $d\le b$ the ordinary cases other than size 130 and target seven cost at most $T'+I(b,U_0)$ by (2), charging each opposite label the fraction $\min(1,a_T/132)$.

In the target-seven case, the same argument gives $T+I(b,U_0)$ for the ordinary part. For $d\ge l>0$ improve this by averaging the choice of a forbidden root. For each ordinary $y$ the number avoiding it is at most $T_*+I(b,U_0)$. Thus for ordinary population $M$,
$$
 d(M-T_*-I(b,U_0))\le\sum_T w_T\le hT_1+bU_0+P_0 .
$$
The first inequality sums the number containing each $y$ with weights $t_y$. The second sums (2), since each opposite site hits at most $T_1$ messages. For $l\le d\le b$ put
$$
 K(l,b)=
 \begin{cases}
 T & l=0,\\
 T_*+(hT_1+bU_0+P_0)/l & l>0 .
 \end{cases}
$$
The center costs at most
$$
 N(l,b)=I(b,U_0)+\max\{T',I(b,U_5)+K(l,b)\}.
$$
Here $I(b,U_5)$ pays for the additional opposite family by canceling the extra $h$ against $a_T\le h$.

## Combining the centers

Take a center with smallest $d$. By (1) the remaining centers obey the lower bounds in the table, using minimality also in the last row. Add their bounds even if this counts messages more than once.

| Smallest $d$ | Union upper bound | Floor of bound |
|---|---|---:|
| $0\le d<10000$ | $N(0,10000)+6999Q_{119}$ | 154089351783447956390472677311843650845 |
| $10000\le d<h$ | $N(10000,h)+6999Q_{119}$ | 145845158829290285544827658336018072534 |
| $h\le d<45h$ | $N(h,45h)+6999Q_{75}$ | 150836238928175364547188246302498179338 |
| $d\ge45h$ | $Q_{45}+6999Q_{60}$ | 82257138493280392232100778021435706636 |

Every bound is below $B$. Run the arithmetic with the stated one-center inputs, or add the label replay using the previous verifier's dependencies.

    python3 -B scripts/probes/probe_multiple_pole_centres.py
    uv run --with python-flint --with fpylll --with cysignals python -B scripts/probes/probe_multiple_pole_centres.py --replay
