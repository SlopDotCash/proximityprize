# Stopping three quotient comparisons at half rate

For $n=2^{30}$, $k=2^{29}$, any injective grid over a prime field
$p\ge P_{\rm BLS}$ and any positive interleaving width, at most
$\lfloor p/2^{128}\rfloor$ messages have **723,237,755 agreements**
or more with a fixed received word. Thus **350,504,069 errors** are
safe and first failure is at least **350,504,070**. This gains 7,482
errors over [weighted contact](stronger-linear-half.md). The result
is a written proof with [exact arithmetic checks](../../../scripts/probes/fourth_order_lists/stopped_half.py).
The exact crossing remains open.

The three new comparisons keep the last local rank when the quotient
chain still has many jet monomials. A second change narrows the
range of parameter exponents to test on the weight-eight linear
factor. It uses the two local multiplicities of a coefficient
simultaneously.

## Shared parameters and width count

Use the [previous supports, packing and primary argument](stronger-linear-half.md#parameters-and-common-comparison),
including all caps and primary multiplicity 33. Write
$$
 A=723237755,\quad D=k-1,\quad \gamma=A-D+4=186366848,\quad
 s=A/n,\quad \eta_F=132713758 .
$$
The primary strict cutoff is $1787665893392>Dv$ and the two-equation
margin is $19404405698815908091884$. The initial exceptional product
has total and weight caps $(100,55)$.

At local order $m$ use caps $(W,v,c,C)$ on derivative weight $b$,
total jet degree $t$, last exponent $r$ and grade $3t+2x$, where $x$
counts positive-slot factors. Denote the number of jets by $Z$, the
sums of $t,b$ by $P,U$ and the enlarged triangular rank at order $m$
by $R(m)$. The signed initial surplus is
$$
                    S=mAZ-DP+U-nR(m),\qquad T=mZ .
$$
Let $G$ be the remaining squarefree product, with degrees $(d,w,q,\mu)$
in total degree, weight, last degree and grade. Its discounted degree
$\Delta$ uses weights $1,D,D-1,\ldots,D-4$. Write $g_a$ for its
forward order and choose $A$ hits $I_f$ on each regular solution.
Then $\sum_{a\in I_f}g_a\le\Delta+\gamma$ by the separant. Regularity
here includes nonvanishing on the other factors.

For a lower bound $(d',w',q',\mu')$ on the degrees, cutoff $L$,
contact allowance $\eta$ and $\Delta+w\ge d'D+e'$, use the
[width count](height-half.md#interpolation-and-quotient-counts)
$$
 \begin{aligned}
 b+iw'&\le W,& t+id'&\le v,& r+iq'&\le c,\\
 3t+2x+i\mu'&\le C,&
 t+i(d'+\sigma)&\le (L+W+\eta-1)/D .
 \end{aligned}
$$
Count jets and positive steps $i$, charging $\eta$ each.
Here $D\sigma\le\eta+e'$. Unless specified use
$\sigma=\lfloor 6(\eta+e')/D\rfloor/6$, $e'=0$, $\eta=\gamma$,
$\mu'=3d'$ and $L=mA$. The full count bounds the loss to the end of
the chain. For $\mathcal L_J$ count only $i\le J$.

For variance threshold $V$ the weighted full comparison uses the
[positive-tuple multiplicity bound](stronger-linear-half.md#two-preimages-per-positive-tuple).
Let $J_0$ be twice the number of positive-slot tuples satisfying
the weight and last caps, and $l$ the nearest integer to $Z/J_0$.
Use $L=(m-1)A+\lfloor nlV\rfloor$ and replace $S$ by
$$
                   S+(L-mA)Z-J_0(n/8+nl^2V/2).
$$
This works if every distribution on the chosen words gives site
probabilities $p_a=\Pr(a\in I_f)$ with $\sum(p_a-s)^2\ge nV$.
All normalized margins below are floors after division by $T$,
or already normalized in the site inequality.

## Three stopped comparisons

Use the following rows at fixed $w,q$ for all degrees **at least**
the displayed $d$. Here $e=\Delta+w-dD\ge0$ uses the displayed degree.
The extra slope $\sigma_E$ applies only to the large-excess test.

| $(d,w,q)$ | Support | $\mu_+$ | $J$ | $E$ | $\sigma_E$ | $V$ | $K$ |
|---|---|---:|---:|---:|---:|---:|---:|
| $(17,8,1)$ | Linear | 55 | 204800 | 140000000 | $3/5$ | $1/20000$ | 126000000 |
| $(15,8,2)$ | Adaptive | 49 | 15360 | 140000000 | $3/5$ | $1/20000$ | 55000000 |
| $(11,9,1)$ | Linear | 44 | 179200 | 505000000 | $9/7$ | $13/100000$ | 85000000 |

First use the full comparison if $e\ge E$, with $e'=E$ and
$\sigma=\sigma_E$, or if $\mu>\mu_+$, with $\mu'=\mu_++1$.
Since $E<D$, a larger actual degree would already give $e\ge D$.
It remains to handle the exact displayed degrees, $3d\le\mu\le\mu_+$
and $0\le e<E$. If every distribution on the whole chosen list
has variance at least $V$, use the weighted full comparison.
Otherwise fix one distribution with variance at most $V$.

For this last case put
$$
 B=dD-w+\gamma,\quad H=B/A,\quad
 (W_1,v_1,c_1)=(W-Jw,v-Jd,c-Jq).
$$
Use [the stopped quotient inequality](stopped-quotient.md#the-signed-inequality)
through step $J-1$. If no step works,
$$
                      S\le\mathcal L_J+S_J-R_J .
$$
Here $S_J$ is the remaining global dimension and $R_J$ the sum of
the enlarged local ranks. The following two estimates use **opposite**
ends of the grade range.

* For $S_J$, sum $(mA-J(B+e)+W_1-Dt)_+$ over jets under
  $(W_1,v_1,c_1,C-3dJ)$. Call this upper bound $F(e)$. We have
  enlarged the grade cap and replaced $b$ by its upper bound $W_1$.
  At each endpoint the verifier caps $t$ additionally by
  $\lfloor(mA-J(B+e)+W_1)/D\rfloor$ and uses the count and first
  moment on this smaller support.
* For $R_J$, sum the exact enlarged rank $r(g_a)$ at order
  $(m-Jg_a)_+$ on $(W_1,v_1,c_1,C-\mu_+J)$. This is a lower bound
  by subspace inclusion. The [triangular equality](triangular-contact.md#formula)
  applies since the grade cap is a bound on $x$ at fixed $t$ and
  translation in the ordinate preserves the support. The local
  quotients allow all coefficient powers. No assertion about the
  global space attaining this local rank is needed. As an extra
  check the verifier computes the rank at $5v_1+1$, above every
  triangular order, and verifies that their sum is the total
  degree moment for each of the three terminal supports.

Take $\lambda=n(F(0)-F(E))/(TE)>0$. Convexity gives
$S_J\le F(0)-T\lambda e/n$. For $d=11$ put $h=9$ and otherwise
$h=H$. Test the following at every nonnegative integral $g$ and
$0\le p\le1$,
$$
 \frac{nr(g)+S-\mathcal L_J-F(0)}{T}
 +\lambda\big(p(g-h)+s(h-H)\big)+K((p-s)^2-V)>0 .                \tag{1}
$$
The shift at degree eleven puts the vertex at $p=s$ for contact
nine. It costs nothing on summation because $\sum p_a=A$.
Indeed the average of the linear term is at most $\lambda e/n$
by $\sum p_a g_a\le B+e$, and that of the last term is nonpositive.
Thus (1) gives $S-\mathcal L_J-S_J+R_J>0$, a contradiction.
The verifier tests the clipped vertex $s-\lambda(g-h)/(2K)$
through $g=\lceil m/J\rceil$. The rank then stays zero and the
remaining terms are pointwise nondecreasing in $g$.

The distribution test uses **all** regular words of this product,
including those assigned zero probability. The hit inequality on
each still holds, so in each alternative one auxiliary vanishes
on the whole list and misses at least one factor. In particular
for a split $(15,8,2)$ product, delete the factors missed by that
auxiliary and repeat on the remainder. There is no inference from
two comparisons on different sublists missing potentially different
factors.

| $(d,w,q)$ | Large excess | Higher grade | Weighted | Minimum of (1) | Contact at minimum |
|---|---:|---:|---:|---:|---:|
| $(17,8,1)$ | 4482 | 2391 | 5487 | 34069 | 13 |
| $(15,8,2)$ | 1640 | 2286 | 4621 | 19306 | 11 |
| $(11,9,1)$ | 2407 | 4095 | 2210 | 8040 | 9 |

## The retained linear factor of weight eight

For $(16,8,1)$ refine [the previous population argument](stronger-linear-half.md#a-smaller-charge-at-1681).
Set $e=\Delta+8-16D$ and $U=5500000$. Call a word tight if some
$A$ hits have contact sum at least $\Delta+\gamma-U$.
Use the [length bands, factor groups and strict discriminant inequality](linear-hit-moment.md#a-local-estimate-sensitive-to-length).
We spell out the changes to the local estimate and the moment test.

Choose a shortest positive-slot monomial of weight eight, length $r$,
with nonzero coefficient $B(X,Y_0)$. Discard its polynomial roots
when testing tight words, at most $16-r\le13$. Factor $B$ into
content and primitive groups of equal multiplicity $\lambda_i$.
For a marked site write $h$ for content order and $a_i,a_i+b_i$
for the minima of $u+j,2u+j$ on translated terms
$T^u(Y_0-y_a)^j$ in the group of ordinate degree $d_i$.
Here $0\le b_i\le\min(a_i,d_i-a_i)$. Subtract the summed
$\lambda_i a_i$ for degree-one groups from $g_a$ and take positive
part, denoted $g'$. Over the other groups put
$$
 m_0=\sum\lambda_i d_i,\qquad x=\sum\lambda_i a_i,\qquad
 y=\sum\lambda_i b_i .
$$
With the same nonincreasing length bands $L_r$ extended by zero,
$$
 g'\le\min\left\{
 x+h+r-L_r(h+x),\
 x+y+2h+r-\min_{h\le u\le h+y}(u+L_r(u)),\
 m_0+r+h-L_r(h)\right\}.                                        \tag{2}
$$
For the first term use the least parameter exponent on the ordinary
minimizing face in each group. Primitivity gives exponent zero there
for degree-one groups, and the other exponents total at most $x$
with multiplicities. For the second term, a minimizing exponent
satisfies $2u+j=a_i+b_i$ and $u+j\ge a_i$, so $u\le b_i$.
In particular degree-one groups again cost no parameter exponent.
The least parameter terms on these faces multiply without cancellation
and give total exponent in $[h,h+y]$ after including the content.
Apply the band bound $g_a\le u+j+r-L_r(u)$ to this product term.
The third term uses exponent $h$ and the specialized fibre
multiplicities as before. All three ceilings are nonnegative.

### Choosing an excess threshold by grade

The grade satisfies $\mu\ge g_0=\max(48,3(r+m_0)+2r)$ since the
coefficient has ordinate degree at least $m_0$. For the three
ranges below take $E$ according to $g_0$, even if the actual grade
is larger. At $e\ge E$ use the full Linear comparison with the
displayed lower grade and extra slope.

| $g_0$ | Lower grade | $E$ | $\sigma$ | Margin |
|---|---:|---:|---:|---:|
| Below 56 | 48 | 755000000 | $5/3$ | 4254 |
| 56 | 56 | 590000000 | $10/7$ | 6421 |
| At least 57 | 57 | 455000000 | $37/31$ | 0 after flooring |

In the last row the unnormalized margin is
$8379424045785515190318605440629084629$.
At $A-1$ it is $-649363424919510981839301270124845671$ with the
same parameters. The extra slope is valid at both counts. This
adjacent failure concerns only the fixed schedule.

For $e<E$ every distribution on the remaining tight words satisfies
$\sum p_a^2>0.454n$. Here is the certificate. In the
[moment proof](linear-hit-moment.md#the-moment-certificate) use
$M=10^8$, the new $U$ and the upper bound $(16-r-m_0)D+E$ on
the remaining height budget. The local test uses (2) with the
same strict charges
$$
 C_{ij}=a_i a_j+b_i b_j-\mathbf1_{i=j}a_i
 +\mathbf1_{\{i=j,\ h=0,\ g'>m_0-\lambda_i(d_i-a_i-b_i)\}}.
$$
For each partition check
$$
 c+sp_a+qp_a^2+\sum_{i\le j}u_{ij}C_{ij}
 +p_a\sum v_i a_i+(M+w)h-Mp_a g'\ge0
$$
where $s$ in this display is the linear multiplier. Test all allowed
integer minima and $0\le h\le r$. At $h\ge r$ the ceiling is $x+h+r$
and each further content order costs at least $M(1-p_a)+w\ge0$.
Test the largest allowed $g'$ and every indicator threshold below it,
since the expression decreases between jumps. Check each quadratic at
both endpoints and at an interior minimum if present. Use the original
multipliers with the three previous replacements and two additional
rows. With group multiplicities in increasing order the two rows
below give $10(c,s,q,w)$ and $10(u_{ij})$ in upper triangular
row order. The $v_i$ are zero.

| $r$ | $(\lambda_i,d_i)$ | First four | Pair entries |
|---:|---|---|---|
| 8 | $(1,4)$ | $(50072996071,-145660714286,116785714286,5000)$ | $(162500000)$ |
| 4 | $(1,4),(2,4)$ | $(50074175101,-146207417582,118672161172,5000)$ | $(83333333,66666667,270833333)$ |

Summing under the contrary moment bound and charging each group
excess at most $(M+w)\lambda_i$ as in that proof, the contradiction
margin is
$$
 \begin{aligned}
 &M((r+m_0-1)D+A-U-4)-sA-cn-0.454qn-w((16-r-m_0)D+E)\\
 &\qquad{}-\sum_{i\le j}u_{ij}d_i(d_j-\mathbf1_{i=j})D-\sum_i v_i d_iD .
 \end{aligned}
$$
Its minimum divided by $M$ floors to 2810994 over all 233 patterns.
The verifier rechecks the local inequalities for every row.

For tight words after exclusions use Small with variance threshold
$0.454-(A/n)^2$, giving cutoff $46297316007397$ and margin 6372.
For the complement use Ordinary with allowance $\gamma-U$, margin
21017. Both take lower grade 48 and extra slope $1/3$. Since this is
a single irreducible last-linear factor, both comparisons cut it
properly. Apply the [proper high-contact charge](linear-hit-moment.md#population-from-a-proper-high-contact-cut)
to each subpopulation having some hit sum above $\Delta+4$. With
$\mathcal B$ as in the [previous bound](stronger-linear-half.md#a-smaller-charge-at-1681)
this costs at most
$$
 \max\{\mathcal B(\mathrm{Linear}),\
       \mathcal B(\mathrm{Ordinary})+\mathcal B(\mathrm{Small})+13\}
 =601901635468271523908032247173255026 .
$$
The low-contact words use Light with allowance four, margin 2244625.
Their charge $851620185749485963706933465874432$ is already included
in aggregate Light.

## Remaining comparisons

Keep the [previous deletion schedule](stronger-linear-half.md#remaining-comparisons)
with the following details.

* Light at weights at least twelve, the degree-four alternative at
  weights ten and eleven, and the allowance-four test have minimum
  Light margin 1699. Middle retains the frequency comparison, the
  weight-nine second derivative and weight-ten and eleven first
  derivative alternatives with gap 16000000, and the degree-forty
  test. The minimum Middle margin is 7605.
* For last degree one retain total degree caps $(28,26,23,20,16,10,3)$
  at weights four through ten. The first four ordinary Linear tests
  have minimum margin 185. Use the stopped rows above for weight
  eight and nine above the retained caps. Linear at degree twelve,
  weight nine also passes directly. At weights ten and eleven the
  degree-five and degree-four large-excess tests give margin 6160.
* At degree ten, weight nine use the
  [leading coefficient argument](height-half.md#leading-coefficient-height)
  when the degree-ten part reaches weight eight or nine. Then
  $\mu\ge36$. For $e=\Delta+9-10D\ge965000000$ take extra slope
  $15/7$ and lower grade 36, margin 251. For smaller $e$ use 2560
  early steps, $j=0$, early slope 12 and grade 48, tail slope
  $10+1/3$ and grade 36. The rank secant to $m+12\cdot2560$ and
  $T_-\le2l\rho$ give the same endpoint test, margin 3264.
  Otherwise the [isolated charge](graded-cells.md) applies because
  $2t+b\le27$ throughout.
* At weight eight and last degree two, keep the frequency test for
  ordinate degree at most nine in the quadratic coefficient and
  apply the stopped Adaptive row for $d\ge15$. Through degree
  fourteen, if the product splits then its two weight-four factors
  have degrees at most thirteen. Count each by the previous Light
  and isolated charges. Their intersection was counted in the
  initial singular term.
* For the remaining irreducible quadratic use
  [the covariance argument](stronger-linear-half.md#variance-for-the-quadratic-population)
  with gap $9000000$ and the stronger variance threshold $1/2000$.
  At the present $A$ the two coefficients are
  $(a_0,b_0)=(376023005,678778521)/4294967296$.
  The verifier checks the 249 local inequalities and
  $a_0^2>225/(16\cdot2000)$, $2a_0b_0>105/(4\cdot2000)$.
  Thus the same variance conclusion holds by comparing coefficients
  for nonnegative vertical degree. Use Adaptive with lower degree 12
  and grade 40. The complement with allowance $\gamma-9000000$
  has margin 13918. The weighted tight comparison has margin 24016.

## Population and verification

All stopped auxiliaries lie within the initial caps of their
respective stages. Keep [the same aggregate accounting](stronger-linear-half.md#population-and-verification),
including the $56n^2$ reserve and the separate cofactor calculation
for retained $(10,9)$. The verifier recomputes the primary rank and
both sets of cofactor inequalities, with 4772 and 3968 checks.
It uses $kn/A$ at the new agreement count. The outside caps remain
$(201,111)$, or $(181,93)$ on the residual $(2987,1546)$ branch.
The smallest branch includes the two Adaptive charges and the
larger of the single and split weight-four bounds.

| Terminal branch | Rounded ceiling |
|---|---:|
| Empty, through weight four or split quadratic | 34786510015001371910489427196290696579 |
| Weight five through seven | 152081779910991549818672055716803524387 |
| Other weight at least eight | 151054220302516747673329154939564269822 |
| Retained $(10,9)$ | 153456709893937986471108136411093492591 |

The maximum leaves $638477728020669957714018115808031894$ below
the minimum BLS budget. Run from the repository root with assertions
enabled.

    python3 -B scripts/probes/fourth_order_lists/stopped_half.py
