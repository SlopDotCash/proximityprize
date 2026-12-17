# Mixed contact and simultaneous derivative bounds

The [all-band count](monge-planes.md) reduces the number of
interpolation conditions. The next obstruction is that the initial
degree bound and the worst contact bound can each be pessimistic
for the same polynomial. A word that comes close to exhausting its
contact allowance has to spend many zeros of the first derivative.
If the second derivative is available, some of those zeros have much
higher multiplicity. The resulting degree cost is shared by every
word for the current product. This is why one can improve a uniform
list estimate using a single word as a witness.

The calculation uses the scalar packing, primary theorem, quotient
chain, degree estimates and exceptional sets of
[coupled incidence](coupled-incidence.md). All boards and their
ranks come from [the preceding calculation](monge-planes.md#5-consequences-for-lists).
The notation $P_{\rm BLS}$ denotes the same prime as there. We use
the ordinary primary charge at all four rates. The conclusion is a
computer-assisted written bound.

## 1. A mixed derivative extends the hit-frequency argument

Write $D=k-1$, $\delta=A-D$, and let $\Delta=\Delta_*(G)$ for the nonempty squarefree product of remaining factors. At a received site $(a,y)$, write $g$ for its contact under the usual forward substitution
$$
 X=a+T,\qquad Y_0=y+TU_0,\qquad
 Y_i=U_{i-1}+TU_i,\quad 1\le i\le4.
$$

Suppose $G$ has last degree one and derivative weight seven, and that its coefficient of $Y_4$ involves $Y_3$. Then
$$
 C=G_{Y_4Y_3}\ne0
$$
belongs to $F[X,Y_0]$, since the two derivatives consume all seven units of derivative weight.

**Mixed-contact lemma.** At every site,
$$
 \boxed{\quad
 g_a(C)\ \ge\ g_a(G)-1-\mathbf1_{\{g_a(G)\ge9\}} .
 \quad} \tag{1}
$$

Here $F$ is the coefficient field after packing. Contact of $C$ is ordinary bivariate multiplicity.

To prove this, use the backward coordinates
$$
 Y_0=y+TY_1-T^2Y_2+T^3Y_3-T^4Y_4+T^5 Z
$$
and write the transformed equation as $P(T,Y_1,\ldots,Y_4,Z)$. The forward substitution gives $Z=U_4$ and the change from
$(U_0,\ldots,U_4)$ to $(Y_1,\ldots,Y_4,Z)$ is invertible over $F[T]$.
The coefficient of $T^r$ has $Z$-degree at most $\lfloor r/5\rfloor$.

Linearity in the original $Y_4$ gives the operator identity
$$
                 (\partial_Z+T\partial_{Y_4})^2P=0.
$$
If $g\le8$, the coefficient of $T^{g+1}$ in $\partial_Z^2P$ is zero, because $g+1<10$. The coefficient at $T^{g-1}$ of $P$ is also zero. Consequently
$$
            \partial_{Y_4}\partial_Z [T^g]P=0.
$$
In the forward coordinates this means that the leading form of $G$ has zero mixed partial in $U_4,U_3$. Indeed $Z=U_4$ and the constant terms of the other backward coordinates are $U_0,\ldots,U_3$.

On the other hand,
$$
 \partial_{U_3}\partial_{U_4}G_{\mathrm{forward}}
       =T^2 C_{\mathrm{forward}},
$$
because $G_{Y_4Y_4}=0$. Its order is at least $g+1$ for $g\le8$, and at least $g$ otherwise. This proves (1).

The threshold nine is sharp for this local argument. At the origin put
$$
 H_i=\sum_{j=0}^i(-T)^jY_j,\qquad G=H_4H_3+T^9 .
$$
Then $G$ is linear in $Y_4$, of derivative weight seven, and its forward substitution is $T^9(1-U_4U_3)$. But $C=-T^7$ has order seven. A uniform one-order loss would be false.

### Paying for missed sites

Now assume $d=\deg_YG\le10$. The [invariant-block argument](filtered-incidence.md#high-contact-on-the-quadratic-product) applies to **every** coefficient of maximal derivative weight, including $C$. Thus
$$
                (Y_0-y_a)^{g_a}\mid C(a,Y_0).
$$
Since $\deg_{Y_0}C\le d-2\le8$, the polynomial $C(a,Y_0)$ is identically zero whenever $g_a\ge9$.

Set $\mathcal H=\{a:g_a\ge9\}$. Except for at most eight words on which $C(X,f)$ vanishes identically, its degree is at most $\Delta-2D+7$. Equation (1) gives, for any chosen set $E$ of $A$ hits,
$$
 \sum_{a\in E}g_a
 \le \Delta-2D+7+A+
          |E\cap\mathcal H|-|\mathcal H\setminus E|.
$$
This is exactly the shared hit/miss inequality needed for the existing frequency proof, now for a **linear** last-slot factor.

As in that proof, select $n^2$ purported exceptions, discard the roots of $C$, and let $p_a$ denote the hit frequencies. The pairwise polynomial degree bound gives
$$
 \sum p_a=A,\qquad \sum p_a^2\le D+1/n.
$$
Hence
$$
 \sum_{a\in\mathcal H}(2p_a-1)
 \le A-\frac n2+\sqrt{\frac{n^2}{4}-n\delta+1}.
$$
Writing
$$
 \Gamma=2\delta-\frac n2+
                 \left\lfloor\frac{\sqrt{n^2-4n\delta+4}}2\right\rfloor ,
$$
fewer than $n^2$ words can violate
$$
 \boxed{\quad\sum_{a\in E}g_a\le\Delta+\Gamma+7.\quad} \tag{2}
$$

This removes the expensive moving-pole case at $(d,w,q)=(9,7,1),(10,7,1)$. If the coefficient of $Y_4$ omits $Y_3$, the cheaper existing $V_3(d-1,w-3)$ chart applies instead. At half rate the verifier uses only that chart for the two surviving cells. The mixed test at degree nine covers both degrees by monotonicity in the total degree at fixed weight and allowance.

At degree eleven the ordinary quotient test resumes.

## 2. A second derivative forces a larger actual degree

The quadratic argument below applies also above degree eleven, where the earlier frequency argument can fail.

Let $q=2$, $w\in\{8,9\}$, and set
$$
 S=G_{Y_4},\qquad C=G_{Y_4Y_4}.
$$
At a chosen hit, the backward chart and its $Z$-degree bound give
$$
 \operatorname{ord}_a S(X,j_4f)
       \ge g_a-\mathbf1_{\{g_a\ge5\}},
 \qquad
 \operatorname{ord}_a C(X,j_4f)
       \ge g_a-1-\mathbf1_{\{g_a\ge10\}}.                 \tag{3}
$$
Indeed $\partial_{U_4} G_{\rm forward}=T S_{\rm forward}$ and
$\partial^2_{U_4} G_{\rm forward}=T^2 C_{\rm forward}$. The change
of variables at $T=0$ sends $Z$ to $U_4$ and each $Y_i$ to $U_{i-1}$.
A hit specializes the free variables to power series without
decreasing the order. For the first inequality the leading $U_4$-dependence requires contact at least five. For the second, a quadratic $U_4$ term in the leading form requires contact at least ten.

For a regular word solving just one remaining factor, $S(X,j_4f)\ne0$. Reserve the words where $C(X,j_4f)=0$ identically, as justified below. For every other such word write
$$
 s=\sum_{a\in E}g_a,\qquad
 b=|\{a\in E:g_a\ge5\}|,\qquad
 h=|\{a\in E:g_a\ge10\}|.
$$
The two degree bounds in (3) imply
$$
 s\le\Delta-D+4+b,\qquad
 s\le\Delta-2D+8+A+h.                                   \tag{4}
$$
There is also a lower bound on the degree spent by the first derivative. Each of the $b$ sites costs at least four zeros of $S$, and each of the $h$ sites costs at least five **additional** zeros. Thus
$$
                  \Delta-D+4\ge4b+5h.                  \tag{5}
$$

Put $\gamma=A-D+4$ and fix an integer $0<u<\gamma$. If some word has
$$
                       s>\Delta+\gamma-u,
$$
then (4) forces $b>A-u$ and $h>D-4-u$. Substituting into (5) gives the following alternative for the whole product
$$
 \boxed{
 \begin{array}{ll}
 \text{Either}&s\le\Delta+\gamma-u
       \quad\text{for every retained word},\\[2mm]
 \text{or}&\displaystyle
 \Delta\ge D-4+4(A-u)+5(D-4-u)_+ .
 \end{array}}                                           \tag{6}
$$

The second branch is useful because $\Delta$ belongs to the same equation for the entire list. A single excessive-contact word forces its increase everywhere in the quotient chain.

### Exceptional trajectories of $C$

When $w=8$, $C$ involves only $X,Y_0$ and has at most $d-2$ polynomial roots over $F(X)$.

When $w=9$, it has derivative weight at most one, so it is of the form
$$
                    C=B_1(X,Y_0)Y_1+B_0(X,Y_0).
$$
If $B_1=0$, the same root bound applies. Otherwise reserve the at most $d-2$ roots of $B_1(X,f)$. On the remaining solutions the first-order rational differential equation determines the Taylor trajectory from the one free parameter $c_0$ at a transcendental centre. The ordinary separant recurrence bounds the cleared degree of every affine condition on the first $k$ coefficients by $2kd$. Indeed, Taylor coefficient $j\ge1$ has denominator $B_1^{2j-1}$ and numerator degree at most $(2j-1)d$ in the free parameter. Start with $-B_0/B_1$, then differentiate as a rational trajectory by $\partial_X-(B_0/B_1)\partial_{Y_0}$, dividing by $j+1$. Each step increases the denominator exponent by two and the numerator degree bound by at most $2d$. The parameter is retained, so the pinned incidence bound in dimension one gives at most $2dkn/A$ words there.

For every profile here, $d\le\lfloor v_4/l\rfloor\le150$, and
$$
                         d+2dkn/A<n^2 .
$$
Thus an additional $n^2$ exceptional allowance per deletion safely covers both cases. The verifier pays this allowance even on rates where it is unnecessary.

## 3. Incorporating the alternative in the telescoping test

For a lower bound $x$ on the actual $\Delta$, define
$$
 \mathcal L_x(d,w,q;\eta)
 =\sum_{i\ge1}\sum_{\alpha\text{ in reduced caps}}
       \big[(L_{i,\alpha}+\eta)_+-(L_{i,\alpha})_+\big],
$$
where
$$
 L_{i,\alpha}=mA+W-iw-i(x+\eta)-D|\alpha|.
$$
This is the upper bound on the width loss from [equation (17)](coupled-incidence.md#3-quotient-cancellation-with-the-improved-rank) with the improved lower bound on $\Delta$. The width difference is nondecreasing in $L_{i,\alpha}$, so using a lower bound on $\Delta$ is conservative.

With $x_0=Dd-w$, the ordinary loss is $\mathcal L_{x_0}(d,w,q;\gamma)$. For (6), it suffices to check both
$$
 \begin{aligned}
 \Sigma&>\mathcal L_{x_0}(d,w,q;\gamma-u),\\
 \Sigma&>\mathcal L_{\max(x_0,D-4+4(A-u)+5(D-4-u)_+)}
                         (d,w,q;\gamma).
 \end{aligned}                                         \tag{7}
$$
No monotonicity in $\gamma$ is assumed. Each branch has its own fixed contact allowance and is checked separately.

### Multiple thresholds for one product

Let $0=u_0<u_1<\cdots<u_s<\gamma$ and let $P_j$ assert that all retained words and their chosen hit sets satisfy the contact bound with allowance $\gamma-u_j$. Regularity guarantees $P_0$. If $P_s$ holds, use the ordinary lower bound $x_0$ with allowance $\gamma-u_s$. Otherwise take the first failed $P_j$. Its witness gives the degree bound from (6), and $P_{j-1}$ still holds for **every** word. Thus the only other required tests are
$$
\Sigma>\mathcal L_{\max(x_0,D-4+4(A-u_j)+5(D-4-u_j)_+)}
(d,w,q;\gamma-u_{j-1})\qquad(1\le j\le s).
$$
These are alternatives for one quotient chain. The same exceptional set works for every threshold. One takes the maximum loss and pays for the exceptional set once. At fixed weight and last degree the tests still cover all greater total degrees because both lower bounds on the actual degree are nondecreasing and the caps only shrink. The final higher-weight test always uses the ordinary bound, covering also last degrees at least three once weight reaches twelve.

## 4. Combined rank certificates

At length $n=2^{30}$ on any injective grid over a prime field with $p\ge P_{\rm BLS}$, the list size at each agreement threshold below is at most $\lfloor p/2^{128}\rfloor$ at every positive interleaving width, subject to the inherited inputs specified above.

| Rate | Agreements | First failure at least | Gain vs combined ranks alone | Primary parameter $l$ | Auxiliary degree |
|---|---:|---:|---:|---:|---:|
| 1/2 | 724305591 | 349436234 | 72917 | 39 | 10187 |
| 1/4 | 475899917 | 597841908 | 31586 | 44 | 14182 |
| 1/8 | 313154632 | 760587193 | 137281 | 60 | 18665 |
| 1/16 | 207135816 | 866606009 | 62028 | 62 | 24692 |

The primary degree caps are 3110, 4097, 6569 and 8642. The verifier regenerates the ranks, recomputes both primary moments and all three truncated auxiliary moments, and checks the entire residual boundary. In weight order beginning at four for linear and eight for quadratic, the surviving total degrees are as follows. A zero means the weight is eliminated by the inherited frequency test through degree eleven and a separate test from degree twelve onward.

| Rate | Linear caps | Quadratic caps |
|---|---|---|
| 1/2 | 21,18,15,10,2 | empty |
| 1/4 | 27,25,22,19,14,9 | 0,4 |
| 1/8 | 35,33,30,27,24,19,14,6 | 0,5,3 |
| 1/16 | 42,40,37,34,30,25,19,11 | 22,13,9 |

Half rate uses the mixed test starting at degree nine in weight seven, so degrees nine and ten there require only the direct chart. Quarter rate uses ordinary loss from degree twelve in quadratic weight eight. Eighth rate uses the five positive thresholds 10000, 70000, 450000, 3000000, 6500000 at that boundary. In quadratic weight nine the thresholds at quarter, eighth and sixteenth rate are respectively 15000000, 15000000 and 7000000. No quadratic derivative refinement is used in weights ten or greater.

Each charge below includes $(1+\lfloor W_4/l\rfloor)n^2$ beyond the original coupled exceptions. It covers the mixed or second derivative exceptions at every deletion and is strictly smaller than the BLS budget 154095187621958656428822154526901524485.

| Rate | Minimum quotient surplus | Complete charge ceiling |
|---|---:|---:|
| 1/2 | 819285110106791393879851 | 141764385202812595305644362632819914953 |
| 1/4 | 18321121883553024014 | 148063094309251226075103696326999877149 |
| 1/8 | 304115134566713138896 | 119210717997881405206757574600041652926 |
| 1/16 | 207791270960240687701 | 147351285417173731911717652025811458808 |

Run from the repository root with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/shared_contact.py
    python3 -B scripts/probes/fourth_order_lists/test_shared_contact.py
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SharedContact.lean

The [verifier](../../../scripts/probes/fourth_order_lists/shared_contact.py)
recomputes the ranks, all boundary losses and all residual charges.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/SharedContact.lean)
proves the degree alternative from (4) and (5), the monotonicity of
the width loss, and the four final numerical checks on the supplied
inputs. The derivative estimates, geometric and rank arguments,
and searches over the cases remain external.

The figures bound first failure from below. They leave the exact first failure open.
