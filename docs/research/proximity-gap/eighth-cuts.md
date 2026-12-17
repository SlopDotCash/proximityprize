# Differential cuts at eighth rate

At $n=2^{30}$, $k=2^{27}$, on any injective grid over a prime field
$p\ge P_{\rm BLS}$ and at every positive interleaving width, at most
$\lfloor p/2^{128}\rfloor$ words have **310,788,615 agreements** or more
with any given centre. The first failure is at least **762,953,210**.
This improves [the previous bound](eighth-ladder.md) by 18,701 errors.
It is a computer-assisted written result. The exact threshold is open.

The difficulty is concentrated in one cubic. At $(d,w,q)=(29,17,3)$
the [successive derivative graph](separant-ladder.md) costs
$22809157/48$ before multiplication by the fourth power of the Taylor
cut level. Even at level $k$ this estimate exceeds the entire budget.
An auxiliary large enough to exclude the cubic is expensive on
unrelated factors. We use it only when the product is already very
small, then exploit the drop in both last degree and weight.

## Interpolation

As in [the primary cylinder calculation](primary-cylinder.md),
use scalar packing, $A=310788615$, $D=k-1$, $\gamma=A-D+4$ and
$\ell=26$. The caps are local order, derivative weight, total jet
degree and last degree.

| Support | $m$ | $W$ | $v$ | $c$ |
|---|---:|---:|---:|---:|
| Primary | 2352 | 2822 | 5412 | 447 |
| Small | 10500 | 12600 | 24360 | 1932 |
| Middle | 60000 | 72180 | 139200 | 11100 |
| Cubic | 57800000 | 69586808 | 134096000 | 10811432 |

For the primary support let $Z,P,U$ count jets, total moment and
weight moment, and let $\rho$ be the local rank bound. The strict
cutoff $L=\lfloor(DP+n\rho-U)/(Z-1)\rfloor+1=726427460095$
exceeds $Dv$ and $mA-L-25\gamma=133090085$. This gives multiplicity
26. The initial squarefree product of all common last-slot factors
of minimum multiplicity at least 26 has caps $(208,108,17)$.

On each auxiliary use $mAZ-DP+U-n\rho$ plus the
[negative width correction](joint-quarter.md#a-correction-for-negative-coefficient-widths).
Apply the ordinary [quotient loss](hit-miss-contact.md) with
allowance $\gamma$. A successful test at a triple permits deletion
when all three degrees of the remaining product dominate that
triple. Choose one missed factor, remove it and restart.

1. At last degree $q$ each row of `CAPS` in the
   [verifier](../../../scripts/probes/fourth_order_lists/eighth_cuts.py)
   gives total degree limits starting at weight $4q$. The small
   test excludes one above each limit, the first omitted weight
   and $q\ge5$, using $w\le4d$. Its 49 tests have minimum margin
   $11146526752250090002952636$ at $(44,14,3)$. The remaining caps
   are $(69,20,4)$.
2. The middle support excludes $(10,20,3)$, $(24,18,3)$ and
   $(36,16,3)$ and everything dominating any of them. The smallest
   margin is $2405480520145851177142900772080$ at the second triple.
3. Now only $(29,17,3),(30,17,3),(31,17,3)$ dominate $(29,17,3)$.
   Apply the cubic test there. After this deletion the product has
   last degree at most two and weight at most thirteen. Thus the
   cubic auxiliary can be needed at most once.

## Summing the large support

The last quotient comparison has 3,603,810 steps. We give details
of the accelerated calculation to make its two strict signs reproducible.

For positive slots let $F(h)$ count monomials of weight below $h$,
$P_0(h)=\sum_{i<h}F(i)$, and $X_0(h)$ be the sum of the numbers of
factors of those monomials. All three vanish at nonpositive arguments.
Their ordinary generating functions are
$$
 F(z)=\frac z{1-z}\prod_{i=1}^4\frac1{1-z^i},\quad
 P_0(z)=\frac{zF(z)}{1-z},\quad
 X_0(z)=F(z)\sum_{i=1}^4\frac{z^i}{1-z^i}.
$$
They are proper rational functions with poles at twelfth roots of
unity of order at most six. On each residue the coefficients are
polynomials of degree at most five. Six consecutive values on the
residue determine each by Newton differences. For progressions,
truncate to positive arguments, split by residue, then sum the
Newton basis using
$$
 \sum_{i=0}^{b-1}\binom{i}{r}=\binom b{r+1},\qquad
 i\binom i r=r\binom i r+(r+1)\binom i{r+1}.
$$

For total degree $t$, use the [Gaussian numerator](telescoping-quotient.md).
For each subset of $\{1,2,3,4\}$ of size $b$ and sum $e$ take
$(-1)^bF(h-e-bt)$. Subtract the same sum at
$(t-c-1,h-4(c+1))$ when $t>c$. Call the result $J(t,h)$ and
use $J_0$ for the corresponding sum with $P_0$. At $h=W+1$,
summing $J,tJ,WJ-J_0$ gives $Z,P,U$. Since $v\ge m+W$, the
[base rank](monge-planes.md) is
$$
 \sum_{0\le t<m}(m-t)J(t,W+1)
 +\sum_{m\le t<m+W}
 \left[J_0(t,m+W+1-t)-J_0(t,W+1)+J_0(t,t-m+1)\right].
$$
Add the [positive bands](brion-bands.md) unchanged. This gives
$Z=4184656405337636101694284931364280385$ and
$\rho=27064627795867849159378028198933012460839351$.

For each $1\le j\le\lfloor c/3\rfloor$ put
$$
 h=W+1-17j,\quad r=c+1-3j,\quad L_j=mA+W-j(29D+\gamma).
$$
Endpoint checks on these affine functions give $r>0$, $h>4r$,
$D(h-1)\le L_j\le L_j+\gamma\le D(v-29j)$. Thus the prefix
through degree $t$ in this range has size $(t+1)Z_j-X_j$, where
$$
 Z_j=F(h)-F(h-4r),\qquad X_j=X_0(h)-X_0(h-4r)-rF(h-4r).
$$
Indeed every positive monomial fits, and the zero slot fills
all remaining degrees. Integrating the indicator of each positive
width gives the loss as the integral of the prefix at
$t=\lfloor(L_j+u)/D\rfloor$ for $0\le u\le\gamma$. It is between
$U_j-\gamma Z_j$ and $U_j$, with
$$
 U_j=\gamma\left[\left(1+\frac{L_j+\gamma/2}{D}\right)Z_j-X_j\right].
$$
Both bounds are polynomials of degree at most five on each residue
of $j$ modulo twelve. The sum gives a lower bound on the surplus
minus loss of
$2640819571129565831989029627173389432296244325672435/19173961$.
At $A-1$ the **upper** bound is
$-1773535174345937949089532156188267705655162790426122/19173961$.
This failure pertains to the specified test alone.

## Total population

Use the [sixteenth-rate accounting](sixteenth-cuts.md#the-charts-and-their-costs)
with the new supports. Write $B=kn/A$, $K_2=4B^2+2B+1$,
$L_3=k+80$, $L_4=k+260$, $C=4L_3^3+K_2$ and
$$
 P_1(x,y)=
 [V_3(x,y+1)+\Phi(x,y+1;x,y;x,y)]C+V_2(x,y+1)K_2 .
$$
For an auxiliary $a$ let $s'=\max(s,t+1)$ and put
$J_a(s,t)=4L_3^3\Phi(s',t+1;s',t;v_a,W_a)$ if $t\ge4$,
zero otherwise. For a terminal triple $(d,w,q)$ charge
$$
\begin{aligned}
 &V_4(5412,2822)K_2+P_1(416-2d,217-2w)+P_1(208,108)\\
 &+J_{\rm small}(208-d,108-w)+J_{\rm middle}(69-d,20-w)\\
 &+\mathbf1_{\{q\le2,\ d\le31,\ w\le13\}} J_{\rm cubic}(31-d,17-w)
 +L_4^4T(d,w,q).
\end{aligned}
$$
Here $T$ maximizes the sum over all factor partitions as in that
calculation, using the linear chart or the cheaper of the ladder
and the total-degree cylinder. The first line covers solutions
outside the initial product and on its singular locus. The compressed
caps there use the terminal product as a lower bound on the degrees
removed before compression. The 149,648 cofactor tests include both
degree endpoints for each residual weight. In the other lines the
degrees of factors deleted at each stage sum to at most its
starting caps minus the terminal degrees. The indicator follows
from the strict drop after the cubic deletion.

The [differential cut theorem](differential-cuts.md) applies since
$6A\ge n$, $10(A-k)\ge n$, $k>10^4$, and the initial caps are at
most $134096000<k-2600$, including the raw primary cofactor
equations bounded by twice the primary caps. The characteristic
exceeds $k+1300$ and each starting cycle degree times its
corresponding $L_s^s$, since every such charge is below $10^{44}$.

| Maximizer by last degree | Ceiling |
|---|---:|
| $(0,0,0)$ | 25982777722128107298586249350499097533 |
| $(33,17,1)$ | 82905075809750311313930176341360539881 |
| $(10,20,2)$ | 153515703166830311720406659816843456217 |
| $(35,16,3)$ | 151864661765889584836102951247110224174 |
| $(27,17,4)$ | 147307359100880531001710925401331780835 |

The largest of 1,623 cases is below the minimum sponsor budget by
579484455128344708415494710058068268. Run
`python3 -B scripts/probes/fourth_order_lists/eighth_cuts.py` with
assertions enabled for the direct controls, moment sums, quotient
comparisons and enumeration. These numerical checks and the global
geometry remain outside Lean.
