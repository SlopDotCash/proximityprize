# Hermite rank on a list of polynomial trajectories

For order four, the primary comparison for multiplicity $\ell$ on
the listed jets can use $\frac56(\ell-1)(A-D+4)$ in place of
$(\ell-1)(A-D+4)$. A determinant argument bounds the rank, and
a complementary minor identity gives **two independent equations
below the usual projection cutoff**. They vanish with the required
multiplicity on the actual list and have order at least $m$ in the free chart at
every site. Division by a solved factor can lower the guaranteed
multiplicity.
The numerical gains below concern primary interpolation only.

## The matrix and the local ranks

Over a field $F$ take $n$ distinct sites with received values $y_a$
and a nonempty finite list of distinct polynomials $f$ of degree at
most $D$. Mark exactly $A$ hits per polynomial, with $D<A\le n$.
For positive interleaving width one may first
[pack the rows](list-power-classes.md#setting-and-bounds) over an
indeterminate, taking that rational function field as $F$.
Use $K=F(X)$ and the Hasse jet $j_sf=(f,f^{[1]},\ldots,f^{[s]})$
for $0\le s\le D$.

Let $\mathcal M$ be a nonempty finite down-set of monomials
$Y^\beta$ in $Y_0,\ldots,Y_s$, closed under taking divisors. Write
$$
 w_\beta=\sum_i i\beta_i,\quad c_\beta=D|\beta|-w_\beta,\quad
 Z=|\mathcal M|,\quad P=\sum_\beta|\beta|,\quad U=\sum_\beta w_\beta.
$$
The discounted degree of $Q=\sum q_\beta(X)Y^\beta$ is
$\Delta_*(Q)=\max_\beta(\deg q_\beta+c_\beta)$.
Fix $h=\ell-1\ge0$ and $m\ge1$. Assume characteristic zero or
characteristic larger than $s,h$ and the largest total jet degree.
Form the matrix over $F[X]$
$$
 E_{(f,\alpha),\beta}=(\partial_Y^\alpha Y^\beta)(j_sf),
 \qquad |\alpha|\le h,\quad \beta\in\mathcal M .
$$
Its rank $r$ over $K$ is the dimension of the image on the listed
jets with multiplicity $\ell$. Ordinary jet partials detect this
multiplicity since the necessary factorials are units.

At site $a$ use the chart
$$
 X=a+T,\qquad Y_0=y_a+TU_0,\qquad
 Y_i=U_{i-1}+TU_i\quad(1\le i\le s).
$$
Over $B_m=F[T]/(T^m)$ let $R(m)$ bound the $F$-dimension of the
$B_m$-span of the substituted monomials in $B_m[U_0,\ldots,U_s]$.
Translation in $Y_0$ preserves the support span, so one bound works
for all sites. This is the enlarged image with arbitrary coefficient
powers used by [triangular contact](triangular-contact.md).

Put
$$
 \gamma=A-D+s,\qquad
 L=mA-\frac{s+1}{s+2}h\gamma,\qquad C=DP-U+nR(m).
$$
Let $\mathcal C\subset F[X]^Z$ consist of coefficient columns whose
polynomial after chart substitution is divisible by $T^m$ at every
site with all $U_i$ free. Write $b(\lambda)$ for the maximum number
of $K$-independent elements of $\mathcal C\cap\ker E$ with
$\Delta_*<\lambda$. We will prove
$$
 rL\le C,\qquad
 b(\lambda)
 \ \ge Z-\lfloor C/\lambda\rfloor\qquad(0<\lambda\le L).          \tag{1}
$$
Independence means over $K$ and the equations have coefficients in
$F[X]$. In particular if $Z>1$ and $(Z-1)L>C$, there are two
independent equations with
$\Delta_*<1+\lfloor C/(Z-1)\rfloor$. Indeed choose $\lambda$ strictly
above $C/(Z-1)$ and at most both $L$ and $1+\lfloor C/(Z-1)\rfloor$.

## Greedy rows

As in the [signed minor argument](mca-signed-minor.md), order the
rows by increasing $|\alpha|$, decreasing $w_\alpha$, then lexicographic
order on $\alpha$ and a fixed order on words. Keep a row when it is
independent of its predecessors over $K$. Use these **same** $r$ rows
for every column minor and every site. Denote their matrix by $B$.

The selected multiindices for each word form a down-set. If a row
of order below $h$ depends on earlier rows, apply that identity of
linear functionals to $\partial_{Y_i}Q$ for every $Q$ in the
support span. This stays in the span. All earlier rows remain
earlier after incrementing the same index, proving dependence
of the successor.

In $s+1$ variables the density of a down-set in the homogeneous
layer of degree $t$ is nonincreasing in $t$. Delete a uniformly
random occurrence from a uniform monomial of degree $t>0$.
Each degree-$(t-1)$ monomial $\nu$ has equal probability since
$\sum_i(\nu_i+1)=t+s$. Deletion preserves membership. Hence
conditioning the uniform simplex on the down-set weights its layers
by a decreasing function and cannot increase mean degree. This
follows also by pairing layers in the covariance with degree.
Adding a slack coordinate gives the full simplex mean by symmetry.
Thus the sum $H$ of all selected derivative orders satisfies
$$
                     H\le \frac{s+1}{s+2}hr.                      \tag{2}
$$

## Local orders of every maximal minor

For $r$ columns $I$ with $M_I=\det B_I\ne0$, the degree of the
entry at $(f,\alpha),\beta$ is at most $c_\beta-D|\alpha|+w_\alpha$
by the jet degree bounds. Hence
$$
              \deg M_I\le\sum_{\beta\in I}c_\beta-(D-s)H.        \tag{3}
$$

At a site $a$ let $r_a,H_a$ be the count and order sum of selected
rows whose words mark $a$. In those rows only, replace the evaluation
of $\partial_Y^\alpha$ by that of $\partial_U^\alpha$ after chart
substitution. Evaluate at the Hasse jet of $(f-y_a)/(X-a)$ with
$X=a+T$. This is integral and recovers $j_sf$ by the product rule.
For $i<s$ the chain rule gives
$\partial_{U_i}=T\partial_{Y_i}+\partial_{Y_{i+1}}$, and at the last
slot $\partial_{U_s}=T\partial_{Y_s}$. Thus the transformed row is
$T^{|\alpha|}$ times its original plus terms of the same order and
strictly higher derivative weight. These precede it, and any skipped
row among them is in the span of earlier selected rows. Consequently
over $F((T))$ the operation is lower triangular with determinant
$T^{H_a}$, even if some earlier rows are unmarked. Its output is
integral by the direct chart construction.

Write $R_a$ for the $F$-dimension of the image of all columns on
the transformed marked rows with coefficients in $B_m$. Applying
the indicated derivatives and evaluations jointly is $B_m$-linear
on the chart image. Hence
$$
                         R_a\le\min(R(m),mr_a).
$$
On columns $I$ the full transformed image modulo $T^m$ has
dimension at most $R_a+m(r-r_a)$. For a square matrix over $F[[T]]$
with invariant factor orders $d_i$, this dimension is
$\sum_i(m-d_i)_+\ge mr-\sum_i d_i$. It follows that
$$
               \operatorname{ord}_a M_I+H_a\ge mr_a-R_a.
$$
Take the monic gcd $g$ of all maximal minors of $B$. The right
side and $H_a$ are independent of $I$, so the same bound holds
for $g$. Each selected row marks $A$ sites, giving
$$
                    \deg g\ge mAr-AH-\sum_aR_a.                  \tag{4}
$$
Combining (3) and (4) with $c_\beta\ge0$ and (2) proves the rank
bound. For this rank bound one can replace $nR(m)$ in $C$ by
$\sum_a R_a$.

## Recovering small polynomial coefficients

Cramer's rule alone can spend the degree of an entire maximal
minor. With total degree cap $v$ it gives the crude bound
$(Z+1)Dv$ for equations on the trajectories, without ensuring free
contact. Instead impose free contact from the start and keep track
of the degree it forces in the image of the matrix.

The $F[X]$-module $\mathcal C$ contains
$\prod_a(X-a)^mF[X]^Z$. It has full rank and its codimension over
$F$ is at most $nR(m)$ by the joint map to the local images.
Take a basis $V$ of $\mathcal C\cap\ker B$ and lift a basis of
$B\mathcal C$ to columns $W$ in $\mathcal C$. These modules are
free over the PID $F[X]$, of ranks $Z-r$ and $r$, respectively.
Thus $P_0=[V\ W]$ is a basis of $\mathcal C$. Smith reduction over
$F[X]$ gives
$$
                  \deg\det P_0=\dim_F(F[X]^Z/\mathcal C)\le nR(m).
$$
The kernel of $B$ equals that of $E$ by the fixed row selection.

At every site apply the same triangular transformation to $BW$ as
in (4). All $r_a$ transformed marked rows are now zero modulo
$T^m$ because jet partials in $U$ preserve divisibility by $T^m$
and the evaluation trajectories are integral. The other rows are
integral too. Therefore
$\operatorname{ord}_a\det(BW)+H_a\ge mr_a$ and
$$
                       \deg\det(BW)\ge mAr-AH.                   \tag{5}
$$
This is the compensation for imposing free contact in the source.

For each basis column $j$ of $V$ with discounted degree $\delta_j$, take the
vector of coefficients of $X^{\delta_j-c_\beta}$ in its entries
(zero for negative index). Arrange that these vectors are independent.
Indeed in any dependence choose a participating column of largest
$\delta_j$ and cancel its leading vector by adding multiples of the
others shifted by $X^{\delta_j-\delta_i}$. This unimodular operation
decreases the sum of the nonnegative degrees. At termination a
nonzero leading minor gives equality in
$$
 \sum_j\delta_j=\max_J\left(\deg\det V_J+\sum_{\beta\in J}c_\beta\right),
$$
where $J$ runs over sets of $Z-r$ rows and zero minors are ignored.

For the same fixed rows of $B$ the complementary minors satisfy
$$
             \det V_J\,\det(BW)=\pm\det P_0\,M_{J^c}.
$$
Indeed $BP_0=[0\ BW]$ so $B$ is $BW$ times the last $r$ rows of
$P_0^{-1}$ over $K$. Apply the complementary minor identity for an
inverse. Equivalently stack the rows of $P_0$ indexed by $J$ above
$BP_0$. The block triangular determinant gives the left side.
Factoring out $P_0$ on the right gives the right side.
Combining with (3) and (5),
$$
 \sum_j\delta_j
 \le DP-U-(D-s)H+\deg\det P_0-\deg\det(BW)
 \le DP-U+nR(m)-mAr+\gamma H
 \le C-rL .
$$
For $0<\lambda\le L$, at most $\lfloor C/\lambda\rfloor-r$ basis
columns can have $\delta_j\ge\lambda$. This proves (1), with the
full-rank case already following from $rL\le C$.

If one needs only trajectory equations, take $\mathcal C=F[X]^Z$.
Then $\det(BW)$ generates the maximal minor ideal of $B$, since
$P_0$ is unimodular. Using (4) in place of (5) gives the
$\sum_aR_a$ refinement also for the small equations in this version.
That refinement alone does not impose free contact.

## Four primary comparisons

Set $n=2^{30}$ and $D=n/q-1$ for rate $1/q$. In order four use
caps $W,v,c$ on derivative weight, total degree $t$ and degree in
$Y_4$, with the listed extra cut on $t$ and positive-slot degree $x$.
These down-sets come from [half](simultaneous-half.md),
[quarter](twenty-nine-quarter.md), [eighth](refined-eighth.md)
and [sixteenth](dual-sixteenth.md) primary schedules.

| $q$ | $m$ | $W$ | $v$ | $c$ | Extra cut | $1+\lfloor C/(Z-1)\rfloor$ |
|---:|---:|---:|---:|---:|---|---:|
| 2 | 2480 | 1843 | 3317 | 401 | $3t+2x\le11681$ | 1787284083594 |
| 4 | 2360 | 2310 | 4143 | 425 | $t+4x\le11422$ | 1113110609726 |
| 8 | 2420 | 2905 | 5568 | 460 | none | 747414889598 |
| 16 | 1962 | 2813 | 5943 | 414 | none | 398861940503 |

For fixed multiplicity compare the least integral $A$ passing
$(Z-1)(mA-f(\ell-1)\gamma)>C$ for $f=1$ and $f=5/6$.
The first is the [mixed partial](contact-division.md) comparison.

| $q$ | $\ell$ | Full penalty | Hermite | Difference |
|---:|---:|---:|---:|---:|
| 2 | 33 | 723081787 | 722676981 | 404806 |
| 4 | 29 | 474097092 | 473686355 | 410737 |
| 8 | 26 | 310672003 | 310365553 | 306450 |
| 16 | 15 | 204272288 | 204108189 | 164099 |

At fixed $A$, the next table gives the largest passing multiplicities
in the same comparisons and the guaranteed independent equations at
the higher multiplicity with $\Delta_*<L$, using $\lambda=L$ in (1).
The smaller projection cutoff in the first table guarantees two.

| $q$ | $A$ | Full penalty | Hermite | Equations below $L$ |
|---:|---:|---:|---:|---:|
| 2 | 723197989 | 34 | 41 | 1024408964 |
| 4 | 474144200 | 29 | 35 | 5851381308 |
| 8 | 310672580 | 26 | 31 | 984977683 |
| 16 | 204297571 | 15 | 18 | 33538022267 |

Run the [exact comparison](../../../scripts/probes/fourth_order_lists/hermite_trajectory_rank.py)
with assertions enabled. It recomputes the enlarged ranks and
moments, checks both sides of each crossing and uses rational cutoffs.

    python3 -B scripts/probes/fourth_order_lists/hermite_trajectory_rank.py

## Primitive factors and the cost of division

Removing coefficient content preserves multiplicity over $K$ but may
lose free contact. Keep the original equations for contact division.
For irreducible jet factors over $K$ choose primitive representatives
in $F[X,Y]$. Gauss's lemma makes the divisions polynomial, and
discounted degree adds under multiplication. Thus each such factor
of either small equation has $\Delta_*+4<p$ for sponsor primes,
since the tabulated cutoffs are below $2^{50}$ and $p\ge P_{\rm BLS}$.
A factor involving the last slot has nonzero last partial by the
jet degree bound. This alone does not make every solution regular.
The squarefree product of common last-slot factors of minimum exponent
at least $\ell$ has caps $\lfloor v/\ell\rfloor,\lfloor W/\ell\rfloor,
\lfloor c/\ell\rfloor$ by additivity. For example the half-rate
caps at 41 are $(80,44,9)$. Away from the vanishing of that product,
removing the common powers preserves multiplicity on the list.

On a solved factor $H$, removing $H^e$ can consume the entire
known multiplicity at the jet. However, the free contact in (1)
allows a separate [contact division](contact-division.md#how-many-derivatives-survive-division)
estimate. On a regular solution with $\sigma_E(H)\le\Delta_*(H)+4$
over the selected hits, choose a primary equation attaining the
minimum exponent $e$. Its quotient by $H^e$ is coprime to $H$.
For $L_0=1+\lfloor C/(Z-1)\rfloor$ the guaranteed cofactor
multiplicity is at least
$$
 1+\left\lfloor\frac{mA-L_0-4v}{\gamma}\right\rfloor,
$$
when positive. Indeed $e\le v$, so for derivative lengths $j$ below
this bound $4e+j\gamma\le mA-L_0$. This uses the small height in
addition to the characteristic condition. The production rows give
the following uniform lower bounds.

| $q$ | At fixed $A$ in the last table | At minimum Hermite $A$ for the original $\ell$ |
|---:|---:|---:|
| 2 | 34 | 27 |
| 4 | 29 | 24 |
| 8 | 26 | 21 |
| 16 | 15 | 12 |

Thus a larger initial multiplicity need not carry through to the
cofactor. This proof does not establish that all factors have
regular solutions or meet the displayed contact hypothesis. The
[primary cylinder accounting](primary-cylinder.md#covering-all-exceptional-words),
other exceptional strata, auxiliary proper cuts and final population
estimates still require verification for any changed schedule.
These written comparisons imply no new first-failure integer by
themselves.

## Retain the derivative weights in the minor

One can improve the count in (1) by retaining the full weight of
each selected derivative in (3). Here is a weighted version of
the down-set calculation. In one word's down-set let $t_i$ be
the sum of the exponents of index $i$ and $S$ the sum of
$h-|\alpha|$. Then $t_i\le S$ for every $i$. In fact, for each
$\beta$ with $\beta_i>0$ send mass
$\beta_i(h-|\beta|+1)$ to $\alpha=\beta-e_i$. This is an
injection into the down-set and the incoming mass is
$(\alpha_i+1)(h-|\alpha|)$. Summing and cancelling the common
sum $\sum\alpha_i(h-|\alpha|)$ proves the assertion.

Sum over all words, reusing the letters $t_i,S$. Write $g=A-D$.
In (3) the exact degree saving is $\sum_i(D-i)t_i$, so the
net derivative cost after (5) is $H_*=\sum_i(g+i)t_i$.
For any $b\ge0$ with
$$
                   \sum_{i=0}^s(g+i-b)_+\le b,
$$
we have
$$
 H_*\le b\sum_i t_i+\sum_i(g+i-b)_+ S
      \le b\left(\sum_i t_i+S\right)=bhr.
$$
When $s=4$ and $g\ge10$, take $b=5(g+2)/6$. All five summands
before truncation are nonnegative, and the sum is exactly $b$.
Thus we can replace $L$ in (1) by $L'=mA-5h(g+2)/6$.
At the fixed agreement counts and higher multiplicities in the
preceding table, the corresponding bounds are as follows.

| $q$ | $6L'$ | Independent equations below $L'$ |
|---:|---:|---:|
| 2 | 10723920660320 | 1024410860 |
| 4 | 6678911385010 | 5851389339 |
| 8 | 4484497633350 | 985013304 |
| 16 | 2393329965462 | 33538058277 |

[HermiteDownset.lean](../../../ArkLib/Research/ProximityGap/Frontier/HermiteDownset.lean)
proves the coordinate and aggregate inequalities including the
weighted specialization. [HermiteComplement.lean](../../../ArkLib/Research/ProximityGap/Frontier/HermiteComplement.lean)
proves the complementary determinant identity over a commutative
ring with the selected coordinates ordered first.
[HermiteBudget.lean](../../../ArkLib/Research/ProximityGap/Frontier/HermiteBudget.lean)
checks the degree accounting and these four counts assuming
the basis size, determinant degree estimate and derivative bound.
The construction of the module bases, local valuations and input
rank calculations remain written steps.
