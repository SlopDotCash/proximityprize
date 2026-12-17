# A population has to pay for the products it can interpolate

At the first [local failure](mca-hole-threshold.md) the
quotient problem has almost as many independent conditions
as there are labels. A natural objection is that the prize
asks for vastly more labels. Can the extra ones all hide
inside those same conditions?

Here is a way to test that possibility. Instead of counting
zero patterns one by one, take products of evaluations at
**129 different quotient points**. There are two reasons for
this number. A product can see a label only if all its points
are nominal hits. Labels sharing these hits have their messages
on a single affine line. In the other direction the products
recover a full symmetric power of the polynomial space on
each label. After choosing 128 factors, the unused evaluations
still span the dual space.

There is a second effect. The same nominal mask might occur
many times, making bounds for individual products weaker.
But then two labels with this mask span both directions,
and we can select the two so that their missing sites mostly
coincide. The cost of choosing a basis should be measured
by the union of the missing physical sites.

## 1. A large-population theorem

Use the [fiber notation](mca-fiber-defects.md#1-a-common-coordinate-space-for-all-the-fibers).
Let $d=2^{22}$, $k=128d$, $n=256d$, with 256 complete
unramified fibers of a rational map of degree $d$.
The full physical masks $S_i$ are genuine, the labels $t_i$
distinct, and $T_i$ is the nominal mask comprising the fibers
over $I_i$. Put
$$
   e=\max_i|T_i\setminus S_i|,\quad
   H=\bigcup_i(T_i\setminus S_i),\quad B=\bigcup_i(S_i\setminus T_i),
   \qquad h=|H|,\quad b=|B|.
$$
Suppose $b\le d-2$ and the total excess satisfies
$$
    W=\sum_i(|S_i|-k)\ge W_*=
       154095187621958656428822154526901524486\cdot16779667.
$$
Both cases below force the entire polynomial test of
[hole isolation](mca-hole-threshold.md#2-keep-the-entire-physical-polynomial)
to vanish. With double coverage and a unique compatible pair
modulo global pairs and scaling they imply the indicated
aggregate bounds.

| Minimum nominal fiber count $s$ | Sufficient cap on $e$ | Aggregate bound |
|---:|---:|---:|
| 132 | 21,383 | $1\le h\le1+62b$ |
| 133 | 22,177 | $1\le h\le1+49b$ |

The weight, double coverage and uniqueness conditions hold at
the [unrestricted maximum of total excess](mca-excess-rigidity.md)
assuming the prize population is attainable at either target
agreement on the BLS grid. With those scores the 132 minimum
is automatic from $b\le d-2$. The 133 minimum is automatic
if $b\le2450$. The approximation by fibers with the stated
loss and extra-site budgets remains a hypothesis. Neither
numerical cap in this table is claimed to be sharp.

## 2. What costs a physical site

On the quotient grid $\mathcal Y$ put $R_j=K[Y]_{\le j}$,
$E_i=Z_{\mathcal Y\setminus I_i}$ and
$$
         A_i=E_i R_{|I_i|-129},\qquad
         U_i=\{(p,t_i p):p\in A_i\}\subset R_{127}^2 .
$$
Each $p=a_i E_i$ in this block has the attached polynomial
$Q^{127}p(\phi) f_i$, where $\phi=P/Q$ and $f_i$ is the
physical message. We want every relation in the $U_i$
to give zero sum of attached polynomials.

Suppose we can span all the $U_i$ by a selection such that
the union of its holes **together with those of any one
more label** has size at most $d$. Then we are done. Every
relation in this enlarged selection has output polynomial
of degree below $255d$ supported on at most $d$ grid sites,
hence zero. Thus the attached polynomial is a well-defined
linear function on the selected span, and each further block
agrees with it. This explains the extra one in our counts.

We use different selection rules according as a nominal
mask occurs fewer than 64 times or at least 64 times.
Call these families sparse and repeated, respectively.
At least one has weight at least $W_*/2$.

## 3. Counting beneficiaries of one product

Fix any 129 quotient points. Any three labels containing
them in their nominal masks share at least $129d-3e\ge k$
physical hits. Thus all such messages have the form
$P_0+t_iP_1$ for a fixed polynomial pair of degree below $k$.
Indeed two labels determine that pair and interpolation on
the common hits determines each further message. If there
are fewer than three labels the counts below are immediate.

If two labels select a fiber, the received pair agrees with
the polynomial pair on at least $d-2e$ sites in it. Every
label of the group hits there. If any label does not select
this fiber those sites all count toward $b$. Since
$2(d-2e)>b$, at most one fiber can be selected by two
labels and omitted by another.

Consequently there are common fibers, at most one such
exceptional fiber, and fibers selected by at most one label.
The last kind can contribute at most 127 labels with a
private fiber. The other labels have at most two different
nominal masks. For sparse labels the whole group therefore
has size at most
$$
                        \rho_1=127+2\cdot63=253 .
$$

For the repeated family use genuineness. Each label needs
one hit where the received pair differs from its polynomial
pair. These assigned sites are distinct. At most $b$
assignments lie outside the corresponding nominal masks.
At most $e+1$ assignments are in the common fibers together,
since any one label must miss all those assigned to others.
At most $e+1$ more assignments are made by nominal beneficiaries
on the exceptional fiber, by the same argument. This bounds
the group size by
$$
                      b+2(e+1)+127\le4240000=\rho_2 .
$$

## 4. Squarefree products of evaluations

For each 129-subset $D\subseteq\mathcal Y$ take the
homogeneous polynomial
$$
                            F_D(p)=\prod_{y\in D}p(y)
$$
on $R_{127}$. Work with formal polynomials.

Suppose a selected span $U\subset R_{127}^2$ has dimension
$w$ and every label in the family under consideration adds
at most $j$ dimensions. The moving scalar section
$$
                       L_t=\{p:(p,tp)\in U\}
$$
has generic dimension $q\le w/2$. Two sections for distinct
generic parameters give subspaces with zero intersection
in the pair space. At a label $i$ we have
$$
                 \dim(L_{t_i}\cap A_i)\ge |I_i|-128-j.          \tag{1}
$$

### The cost of moving the section

We give the polynomial basis argument to account for
exceptional parameters. Choose coordinates in $U$ with
its two projections denoted by $C,D$. The pencil $D-tC$
has generic rank $w-q$. Take that many independent rows.
The polynomial kernel has a basis $v_1,\ldots,v_q$
with independent leading vectors. Indeed over the PID $K[t]$
it is free. A basis minimizing the sum of degrees has
independent leading coefficients, since a dependence would
let one lower the degree of one of the highest-degree
members by subtracting polynomial multiples of the others.

Its maximal minors have no common root. Otherwise a nonzero
constant combination of basis vectors vanishes at a point,
and division by its linear factor would give a polynomial
kernel vector whose basis coefficients have a pole. This
argument can be made over the algebraic closure. The wedge
of the basis is therefore primitive. It is proportional over
$K(t)$ to the complementary minors of the selected rows, by
ordinary kernel elimination. The latter have degree at most
$w-q$. Primitivity and independence of leading vectors give
$\sum\deg v_\nu\le w-q$.

Put $P_\nu=Cv_\nu$. None is zero, since the two projections
jointly determine the vector. The identity $Dv_\nu=tCv_\nu$
saves one degree in each, so
$$
                   \sum_\nu\deg_t P_\nu\le w-2q.
$$
Outside the zeros of one nonzero rank minor, the specialized
basis spans the entire kernel. This excludes at most
$w-q\le256$ labels. In case $q=0$ the nonexceptional
sections are zero, so (1) already prevents this case for
the values of $j$ used below and the required weight.

Restrict the products to $p=\sum x_\nu P_\nu(t)$.
For each monomial $x^\alpha$ of degree 129 the coefficient
has degree in $t$ at most $\sum\alpha_\nu\deg_t P_\nu$.
Thus their span has dimension at most
$$
             V(w,q)=\binom{q+128}{129}
                    +(w-2q)\binom{q+128}{128}.                 \tag{2}
$$
Here $\sum_{|\alpha|=129}\alpha_\nu=\binom{q+128}{128}$
by summing over the possible positive powers of $x_\nu$.

### The dimension visible at a label

On $L_{t_i}\cap A_i$ these products span the full space of
homogeneous polynomials of degree 129. Start with a product
of any 129 linear forms. Expand the first as a combination
of evaluations on $I_i$, then the second using the remaining
points in each term, and continue. Even after 128 points
have been used, there are $|I_i|-128$ remaining. Their
evaluations determine polynomials of degree at most
$|I_i|-129$ and the factor $E_i$ is nonzero there. Thus
each expansion uses a spanning set of the dual. Products
of the original linear forms include all monomials.

Choose a basis of the moving product space from the products
themselves. At a nonexceptional label it still spans all the
restrictions, of dimension at least $\binom{|I_i|-j}{129}$
by (1). But each chosen basis product is nonzero on at most
$\rho_1$ label spaces, since its 129 sites must lie in the
mask. We have proved
$$
            \sum_{i\ {\rm ordinary}}\binom{|I_i|-j}{129}
                         \le \rho_1 V(w,q).                      \tag{3}
$$

For the repeated family we will instead select **scalar**
spaces $A_i$ and measure scalar rank $w$. The same argument
with a fixed scalar space gives (3) with right hand side
$\rho_2\binom{w+128}{129}$ and no exceptional parameters.
All labels of the family are counted, including repetitions.

## 5. How many dimensions the population forces

In the family of weight at least $W_*/2$, add blocks while
each new block increases the rank by at least $s-128$.
Then lower the threshold one at a time through two, exhausting
all choices at each threshold. Write $w_j$ for the rank
when every remaining increase is at most $j$.

At such a stop, put $m=|I_i|\ge s$. Since $1\le j\le s-129$,
$$
      \binom{m-j}{129}(s-127)d
            \ge \binom{s-j}{129}(|S_i|-k).
$$
Indeed $|S_i|-k\le(m-127)d$, and increasing $m$ by one
multiplies the binomial by $(m+1-j)/(m-128-j)$, at least
$(m-126)/(m-127)$. Thus even excluding 256 labels the
left side of (3) is at least
$$
             \binom{s-j}{129}
                 \frac{W_*/2-256k}{(s-127)d}.                    \tag{4}
$$

Compare this with (3), maximizing (2) over the possible
$q$. The resulting rank floors are as follows. A dash
means the selection starts at the next column.

| Minimum $s$ | Blocks used | $w_4$ | $w_3$ | $w_2$ | $w_1$ |
|---:|---|---:|---:|---:|---:|
| 132 | sparse pairs of polynomials $U_i$ | — | 70 | 77 | 83 |
| 132 | repeated scalar $A_i$ | — | 30 | 33 | 35 |
| 133 | sparse pairs of polynomials $U_i$ | 70 | 77 | 82 | 88 |
| 133 | repeated scalar $A_i$ | 30 | 33 | 35 | 38 |

For example at $s=133,j=1,w=87$ the maximum in (2)
occurs at $q=43$. Multiplication by 253 gives less than
$0.934$ times (4), excluding every rank up through 87.
The [integer replay](../../../scripts/probes/probe_mca_quotient_products.py)
checks every comparison. The right hand sides are monotone
in $w$ after maximizing because the old range of $q$ remains
available.

Let $p$ be the number of blocks selected by the last stop.
An increase by $u$ at threshold $j+1$ saves $u-1\ge
ju/(j+1)$ compared with paying one block per dimension.
Hence $w_1-p$ is at least the ceiling of
$$
        \frac12 w_1+\frac16w_2+\frac1{12}w_3+\frac1{20}w_4,
$$
using $w_4=0$ when that stage is absent. This is obtained
by collecting terms in the successive rank increments.
The positive coefficients allow using all the rank floors
even when some stage overshoots.

### Sparse family

The savings are at least 61 for $s=132$ and 68 for
$s=133$. Complete the span of **all** labels using at
most $256-w_1$ further blocks. Including one additional
label for the test in Section 2 costs at most
$(257-(w_1-p))e$, at most $196e$ or $189e$ respectively.

### Repeated family

Every selected scalar block is a nominal mask shared by
at least 64 labels. Choose any two of them. Their distinct
challenges supply both directions over the entire block.
The union of their missing sites has size at most $64e/63$.
Indeed all $l\ge64$ messages for this mask are affine in
the challenge by Section 3. A nominal site where the received
pair differs from that affine explanation is missed by at
least $l-1$ of the labels. Counting the at most $le$ losses
gives the claim. This estimate works for any two without
having to find a favorable pair.

The scalar savings $w_1-p$ are at least 26 and 30 respectively.
In the pair space the selected blocks now span $2w_1$
dimensions. Including the final test label, the union of
holes we need is of size at most
$$
                  \left(\frac{64}{63}p+257-2w_1\right)e .
$$
Using $p\le w_1-26$ or $p\le w_1-30$ leaves a decreasing
function of $w_1$. At the tabulated minima the budgets are
$(196+9/63)e$ and $(189+8/63)e$.

Finally
$$
              (196+9/63)\cdot21383\le d,\qquad
              (189+8/63)\cdot22177\le d .
$$
This completes the spanning argument. By
[separation of individual holes](mca-hole-threshold.md#4-separating-the-holes-without-a-size-hypothesis)
the extra sites now control the aggregate count. The proof
there applies unchanged for $s=132$ because the parity
checks still use precisely the multipliers of degree at
most $|I_i|-129$, and $132d-e\ge k$. The determinant bound
for the quotient rank becomes $4r\le248$ instead of
$5r\le246$. This proves both assertions in Section 1.

## 6. With arbitrarily many extra sites

There is also a conclusion without the extra-site, double
coverage, uniqueness or weight hypotheses. Suppose the
number of genuine labels is at least
$L_*=11626764440437983931573923101766351606$. For each row
below the individual loss cap guarantees that the polynomial
test vanishes and that **all holes together occupy fewer
than $d$ sites**.

| Minimum nominal size | Rank floors in order of selection | Maximum labels including the test | Individual loss cap |
|---:|---|---:|---:|
| 129 | none | 257 | 16,320 |
| 130 | 51 | 231 | 18,157 |
| 131 | 51, 57 | 220 | 19,065 |
| 132 | 51, 57, 61 | 212 | 19,784 |
| 133 | 51, 57, 61, 66 | 206 | 20,360 |

Use the moving sections on all labels. Those sharing 129
nominal fibers still lie on one affine line. Any two have
at least $k$ common hits where the line's two polynomials
jointly explain the received pair. The remaining $n-k$ sites
must provide a different assignment to each genuine label.
Thus the incidence bound is $\rho=2^{29}$ without controlling
the locations of the extras. Replace (4) by
$(L_*-256)\binom{s-j}{129}$. As $s-j$ runs through
129 to 132 the rank floors are 51, 57, 61, 66. The same
savings calculation, omitting the absent initial stages,
gives the tabulated bounds. At $s=129$ an arbitrary spanning
set of at most 256 blocks suffices.

Finally in **both** the weighted and the unrestricted-extra
versions, zero polynomial test means every relation of the
spanning blocks holds also for the attached polynomials.
At a site where none of the spanning labels has a nominal
loss their attached values equal their locator pairs applied
to the received pair, with the common factor $Q^{127}$.
The identity therefore holds for every label by spanning.
Use the constant multiplier on that label to rule out a hole
there. Hence the global hole set lies in the union for the
spanning selection alone, which has size strictly below $d$
by the room left for the additional test label.

With unrestricted extras there may be nonzero nominal
compatible pairs modulo global codewords. Their contributions
must be retained in the coordinate expansion. The argument
has not shown the stronger $1+49b$ or $1+62b$ bounds without
the hypotheses in Section 1.

## 7. Verification and scope

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaQuotientProducts.lean)
checks squarefree spanning from the unused-evaluation
property, the incidence sum, the repeated-mask price, the
rank table comparisons, the savings and the final budgets.
The [replay](../../../scripts/probes/probe_mca_quotient_products.py)
independently enumerates the section dimensions and tests
small formal binary products. The pencil basis, geometric
class counts and assembly of the selection remain written
proofs. The passage from arbitrary extremizers to a suitable
nominal partition remains open.
