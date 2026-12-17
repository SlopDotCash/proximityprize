# A primary cylinder and three cuts after deletion

At $n=2^{30}$ and $k=2^{26}$, on every injective grid over a prime
field of size $p\ge P_{\rm BLS}$, at every positive interleaving width,
at least **204,625,256** agreements with any one word give list size
at most $\lfloor p/2^{128}\rfloor$. The first failure is therefore at
least **869,116,569**. This improves the
[earlier isolated count](isolated-low.md) by 143,464 errors. It is a
computer-assisted written result. The exact crossing remains open.

Two different uses of the Taylor expansion make the improvement
possible. At a primary intersection, retaining a single extra
coefficient reduces the degree cost on the largest components.
After a deletion, the auxiliary equation already provides one of
the four required sections. The other three can be taken from
the first four Taylor coefficients beyond the message degree.
For words where this fails, division of the primary equation
preserves a large multiplicity.

## The primary count away from the exceptional product

Use the [scalar packing and degrees](coupled-incidence.md) with
$A=204625256$, $D=k-1$, $B=kn/A$, $K_i=\sum_{j=0}^i(2B)^j$.
Let $(x,y)$ be simultaneous caps on jet degree and derivative weight
of the reduced primary family, $\ell$ its required multiplicity,
$V=\lfloor2x/\ell\rfloor$, $T=\lfloor2y/\ell\rfloor$.
As in [the primary decomposition](graded-primary.md#the-three-exceptional-sets)
the first two charges for the small components and the leading
coefficient are $V_4(x,y)K_2$ and $V_3(V,T)K_3$. The latter also
covers factors omitting $Y_4$. For $E\ge G\ge1$ use
$$
 \Phi(E,G;i,j;a,b)=\frac{G^2}{24}
 \left[G(ib+aj)+(3E-25G/12)jb\right].
$$
For the cases tested below the sum including proper intersections
is bounded by
$$
 O_\ell(x,y)=V_4(x,y)K_2+V_3(V,T)K_3
             +\Phi(V,T+1;V,T;V,T)(4B^3+K_2).              \tag{1}
$$

For a factor $H$ of actual pair $(i,j)$ involving $Y_4$ and a coprime
second equation bounded by $(a,b)$, take $G=j+1$, $E=\max(i,G)$.
The three-dimensional intersection has filtered degree at most
$\Phi(E,G;i,j;a,b)$. Use the two actual pairs first and then enlarge
the second by nonnegativity of the mixed coefficients.

On each component meeting the leading-coefficient open set, choose
the first generically nonzero positive last partial of $H$. Its
predecessor $H_0$ vanishes there. Such a partial exists because the
last-variable degree is below the characteristic and the leading
coefficient is a unit on this open set. At an actual jet the
equation $H_0=0$ is an identity in the transcendental centre.
Adjoin $c_5$ with its own cap one per level. The cylinder has degree
four times the base degree, since the Hilbert function is multiplied
by $l+1$ at level $l$. With
$\mathcal P=\partial_X+\sum_{i=0}^3(i+1)Y_{i+1}\partial_{Y_i}$
the section
$$
                \mathcal P H_0+5(H_0)_{Y_4}c_5=0
$$
has level one and is a graph on the regular open set. The
[retained coefficient recurrence](coupled-incidence.md#5-the-charts-used-for-final-factors)
fits these caps, which dominate $(\max(1,i-1),j-3)$ on the original
slots. This gives $4B^3$ times the base degree by pinned incidence.
On the complement, cutting the base by $(H_0)_{Y_4}$ costs one
level. The [ordinary recurrence and stratification](graded-primary.md#the-cost-of-solving-a-regular-equation)
give the remaining $K_2$ term on components of dimension at most two.

To sum over factors, check
$$
 T\Phi(\max(i,j+1),j+1;i,j;a,b)
       \le j\Phi(V,T+1;V,T;V,T).                            \tag{2}
$$
Their weights sum to at most $T$. For $(a,b)=(V,T)$ increase $E,i$
to $V$ and divide by $j$. Each term is increasing on $4\le j\le T$.
For the factor $(j+1)^2(3V-25(j+1)/12)$ this uses
$24V\ge25(T+1)$. This also covers a separant as second equation.

For [the cofactor case](codimension-two-jets.md#the-second-equation-on-each-factor)
let $r$ be the least factor multiplicity in the reduced family.
Then $\lceil\ell/2\rceil\le r<\ell$, $ri\le x$, $rj\le y$. Use
$$
 h=\max(2,\ell-r),\quad
 a=i-1+2(x-ri)/h,\qquad b=j-4+2(y-rj)/h .
$$
This allows the separant times the cofactor or its compression.
For fixed $r,j,y,x$ the left side of (2) is convex piecewise
affine in $i$, because $b\ge0$ is constant. Test $i=0,x/r$ on
the enlarged interval. At either endpoint the difference between
the sides is convex piecewise affine in $x$ for the residual caps
$x=v_4-\ell d$, since $V=\lfloor2v_4/\ell\rfloor-2d$ on that
progression. The two extremes of $d$ suffice. The verifier clears
denominators and checks every admissible $r,j$ at each weight used.

## The two supports

Use $(m_4,W_4,v_4,c_4,\ell)=(1962,2813,5943,414,20)$ and
$(m,W,v,c)=(10805,15441,33166,2135)$. The support caps are on
weight, total degree and last degree in that order. The
[local rank calculation](compressed-contact.md) gives these counts.

| Quantity | Primary | Auxiliary |
|---|---:|---:|
| Jet count $Z$ | 506988366862941 | 2531107617127702172 |
| Total moment $P$ | 1797870228847664049 | 49978389169144035708774 |
| Weight moment $U$ | 1123351805557599674 | 30750226740500236262072 |
| Rank $R$ | 75963640644040231 | 2051934153526218794439 |

Use the strict **discounted** cutoff $\Delta_*<L$ on the primary
equations, with
$$
 L=1+\left\lfloor\frac{DP_4+nR_4-U_4}{Z_4-1}\right\rfloor
  =398861940503>Dv_4 .
$$
The source has dimension $LZ_4-DP_4+U_4$ and exceeds $nR_4+L$.
Thus the kernel contains two independent members over the rational
function field, since projection to one nonzero jet coefficient of
a rank-one family would inject it into the polynomials of degree
below $L$. With $\gamma=A-D+4$ the contact margin
$m_4A-L-(\ell-1)\gamma$ equals 226. The
[mixed partial argument](contact-division.md) with $P=1$ gives
multiplicity $\ell$. Reducing $A$ by one gives margin $-1717$ for
this cutoff and multiplicity.

For the auxiliary begin with the signed surplus $mAZ-DP+U-nR$.
Let $u=\lfloor(mA+W)/D\rfloor+1=32947$. For $u\le t\le v$,
each signed width at total degree $t$ is at most $mA+W-Dt<0$.
The number $C$ of jet monomials per layer is constant since
$u>W$, using the free slot $Y_0$. Replacing those widths by zero
recovers at least
$$
 C\sum_{t=u}^v(Dt-mA-W)=154654362953163141993918840.
$$
Use the resulting lower surplus 39132211863567563721546425974
in the [ordinary quotient comparison](coupled-incidence.md#3-quotient-cancellation-with-the-improved-rank)
with allowance $\gamma$. The loss retains the positive parts of
both widths. The following total-degree caps start at weight $4q$
in row $q$.

| $q$ | Successive caps |
|---|---|
| 1 | 106,104,102,100,98,95,93,91,88,86,83,80,77,74,70,67,62,58,53,47,40,33,24,16 |
| 2 | 96,94,92,90,87,84,82,79,76,73,69,65,61,57,51,45,39,31,23,14 |
| 3 | 85,83,80,77,74,71,68,64,60,55,50,44,37,29,21,12 |
| 4 | 72,68,65,61,56,52,46,40,33,26,18,9 |
| 5 | 50,45,39,33,26,19,11 |
| 6 | 15,7 |

Check the first excluded degree at each weight, the next weight
in each row and $(7,28,7)$. Monotonicity of ordinary loss covers
all larger triples. The 88 checks have minimum margin
3574132800931695956370 at $(85,13,2)$.

## Covering all exceptional words

Take the squarefree product of **all** common last-slot factors of
minimum multiplicity at least $\ell$ before the auxiliary deletions.
Its caps $(d_0,w_0,q_0)$ are $(297,140,20)$. Write $r_0$ for its
actual weight and $(d,w,q)$ for the terminal triple, including
$(0,0,0)$ for the empty product. We keep the following costs together.

* Away from the initial product divide out all its factors to their
  actual minimum exponents as in [conditional accounting](conditional-eighth.md).
  When $r_0\le45$ use (1) at $x=v_4-\ell d$, $y=W_4-\ell w$.
  When $r_0>45$ use the same $x$ and $y=W_4-46\ell$. The
  surviving weight is always at most 27.
* Cover the [singular points of the initial product](conditional-eighth.md#singular-points-on-the-exceptional-product)
  including all intersections of different factors, even if they
  are deleted later. With $b=45$ in the first case or $b=w_0$ in
  the second, charge $\Phi(d_0-1,b-4;d_0,b;d_0-1,b-4)K_3$.
  This is harmless overcounting for an empty product.
* A remaining word solves a unique initial factor $H$ regularly.
  Choose $A$ hits. When $\sigma_E(H)\le\Delta_*(H)+4$, divide
  a primary member by $H^e$ for its minimum exponent $e\le v_4$.
  Equation (3) of [contact division](contact-division.md) has
  margin at least 137492851. Its coprime cofactor therefore
  has multiplicity at least 19 on the regular hypersurface. By
  [multiplicity during incidence](tangent-caps.md#3-keeping-the-multiplicity-during-incidence)
  and the [two deletion estimates](separant-caps.md#4-charging-deletions-on-a-cylinder)
  the charge for this entire class is $B^3J_*(d_0,w_0;v_4,W_4)/19$.
  The cofactor can depend on $H$.
* Otherwise [all four Taylor rows](saturated-contact.md) are
  independent on the regular chart. On a deleted factor the
  auxiliary cuts properly, giving dimension three. The common
  zero of the four tail numerators is isolated locally at each
  target by independence. On any positive-dimensional component
  through it, some numerator therefore cuts properly. Keep only
  components meeting targets and repeat down to points.
  The same argument holds on the retained graph since it is
  locally isomorphic to the regular base. The four numerators
  fit level $k+4$ in each filtration used for $J_*$ by the
  prefix bounds through $c_{k+3}$. Thus charge
  $(k+4)^3J_*(d_0-d,w_0-w;v,W)$ for all such deletions.
* For the remaining factors use the [four-section count](isolated-low.md)
  with the maximum over all partitions of the terminal triple.
  Write this as $(k+4)^4 T_{\rm sum}(d,w,q)$, zero for the empty
  product.

The [verifier](../../../scripts/probes/fourth_order_lists/primary_cylinder.py)
regenerates both ranks and checks 206,148 cofactor inequalities.
It covers 4,432 terminal triples in each weight range. Both maxima
are at $(44,23,3)$. The sums, rounded up once, are

| Initial weight | List ceiling |
|---|---:|
| At most 45 | 152949097423254270033543307810926526862 |
| At least 46 | 132785296760517596244968292801572347499 |

The minimum sponsor budget is 154095187621958656428822154526901524485.
Run `python3 -B scripts/probes/fourth_order_lists/primary_cylinder.py`
with assertions enabled. This checks the arithmetic of the written
proof. The geometric steps remain outside Lean.
