# Signed comparison by counting polynomial coefficients

This gives a second proof of the summed comparison used in
[shared price](mca-shared-price.md#2-the-signed-comparisons),
[nested discriminants](mca-nested-discriminants.md#2-a-determinant-on-the-quotient)
and [two marked orders](mca-two-mark-bounds.md#2-a-single-signed-comparison).
The only interpolation that must be onto takes place in the space of
row outputs. We can make that interpolation free by increasing a
degree cutoff. Every extra degree then adds exactly as many unknowns
modulo the multiples as it adds output coefficients. The cutoff
disappears from the inequality.

## 1. Count the kernel before taking any local images

Work over the constant field F. Let the outer monomial space over
$F(X)$ have N columns, the inner one K columns and put $M=N-K$.
Let f be primitive over $F[X]$, and suppose each witness lies on f.
Use ordinary nonnegative additive gradings on monomials, with each
inner cap obtained by subtracting the **actual maximum** on f from
the corresponding outer cap. A nonzero product has maximum equal
to the sum of maxima for each grading because the product of its
two leading forms is nonzero. Thus the multiples of f in the outer
space are exactly f times the inner space.

Suppose that all sections vanishing on the assigned witnesses are
multiples. The evaluation matrix has rank M over $F(X)$. Keep M
independent rows, preserving the kernel. If there are fewer than M
rows to start with, the supposition is already impossible.

The degree weight on a jet monomial of total jet degree t is $Dt$.
The witness jets have degrees at most D, and the scalar label is
constant. Put $\delta=\Delta(f)$, the maximum of X degree plus jet
weight. Give each site y a nonnegative integer cutoff $q_y$. Use
an integer H at least the largest outer weight, the largest inner
weight including $\delta$, and $\sum_y q_y$. This H is auxiliary
and does not change the cap on scalar plus jet degree.

* Take polynomial coefficients of degrees $<H-Dt$ in the outer space V.
* Give the inner space U ceilings $H-\delta-Dt'$ with the same strict
  convention, allowing the zero space at ceiling zero.
* Use $W=(F[X]_{<H})^M$ as output. Evaluation defines $E:V\to W$.

The kernel in V is $fU$. Indeed clear denominators by Gauss's lemma
for primitive f, then use additivity of $\Delta$ on products to bound
the polynomial multiplier. The reverse inclusion follows from the
same weight rule and vanishing of f on the chosen rows. For
$J=\sum t$ and $J'=\sum t'$ this gives

    dim V = NH − DJ,         dim U = KH − Kδ − DJ′,
    codim_W E(V) = MH − dim V + dim U = D(J−J′) − Kδ.           (1)

For the upper bound it suffices that the kernel be contained in the
image of a linear map out of U. In particular, this calculation also
works with arbitrary column weights if their two sums replace
$DJ$ and $K\delta+DJ'$.

## 2. Project only the row outputs

At site y keep the first $q_y$ Taylor coefficients in each of the
$m_y$ rows marked there. The map from W to this collection T is
surjective. For one row, prescribe zeros at all unmarked sites.
At the critical degree $\sum_y q_y$, zero Taylor data forces that
many roots counted with multiplicity, hence the zero polynomial.
Surjectivity follows from equal dimensions, and increasing H
preserves surjectivity. Interpolate the rows independently.
Consequently

    dim T = Σ m_y q_y,       codim_T πE(V) ≤ codim_W E(V).       (2)

Even if a row is marked everywhere this argument needs no independence
among the specialized rows at any one site. For a smaller H the maximum
of the row sums over their own marks suffices, by applying the same
argument on each row's subset.

Here is where the inner rank enters with the favorable sign. At one
site allow unrestricted polynomial coefficients. Write A for the free
chart truncated at $q_y$, $A'$ for the inner chart truncated at
$\max(0,q_y-g_y)$, and B for the marked evaluation jets at that site.
Write L for multiplication by f. The only local conditions needed are

    ker A ⊆ ker B,       ker(AL) ⊆ ker A′,       BL = 0.          (3)

The marked substitution proves the first inclusion. The chart order
of a product is the sum of the orders, so the second follows from
$g_y=\nu_y(f)$. The last identity holds since the witnesses lie on f.
The map B descends to the image of A, where it kills the image of AL.
The second inclusion ensures that this killed space has dimension
at least $\operatorname{rank} A'$. The marked image of V is contained
in that of B. It therefore costs at most $R(q_y)-R'(q_y-g_y)$,
where the two ranks are computed with unrestricted coefficients.
There is no need to lift every inner jet to a multiplier of bounded
degree. Sum these upper bounds for the dimension of the joint image
and apply (1) and (2) to obtain

    Σ_y (m_y q_y − R(q_y) + R′(q_y−g_y)) ≤ D(J−J′) − Kδ.          (4)

A strict reverse inequality proves that a section outside the multiples
vanishes on all the assigned witnesses. This recovers exactly the sum
required for the terminal comparison. It makes no assertion about
the order of a particular minor.

## 3. Two checks on the hypotheses

Over $F(X)$ let the outer space be spanned by $1,Y$ and take $f=XY$
with a witness at $Y=0$. Then Y has a pole in its multiplier $1/X$.
With $D>0$ the predicted codimension using $\delta=D+1$ would be
$-1$, whereas the true codimension is zero. This is why the argument
uses primitivity before restricting the coefficient degrees.

In the space spanned by $1,Y^2$ the polynomial $Y^2-1$ is a multiple
of $Y+1$, yet neither individual term of its quotient gives a product
in the space. An arbitrary mask cannot be treated as a list of additive
caps. One must establish the kernel bound separately for such a mask.

## 4. Reciprocal coordinates

There is also a written variant recovering the
[reciprocal saving](mca-separant-discriminant.md#4-comparing-complementary-determinants).
Use caps closed under lowering a jet index. Change the divided jet
of order j on $X^a$ to $\binom{D-a}{j}X^{a-j}$. This has Laurent
degree at most $D-2j$ for $0\le a\le D$. The binomial identity

    binom(D−a,j) = Σ_{i=0}^j (−1)^i binom(D−i,j−i) binom(a,i)

makes the change triangular. Both directions use constants times
$X^{i-j}$ for $i\le j$, with diagonal entries signs. In the changed
coordinates use weight $Dt-2I$, where I is the derivative index.
Let $\delta_\infty$ be the new maximum of Laurent degree plus this
weight on f. It is at least $\delta-2w$ if the index of f is at most w,
since neither triangular change increases the maximum calculated with
$Dt$ alone.

Require the original coefficients to be polynomial and the changed
weighted degree to be strictly below H. In descending order of I, each
changed coefficient equals a signed original coefficient plus known
terms from higher indices. For sufficiently large H the original
coefficients of X powers at or above $H-Dt+2I$ are determined uniquely
by cancellation. All lower nonnegative powers are free. The new
dimension of V is $NH-DJ+2\sum I$. The inner count uses
$H-\delta_\infty$ in place of H. Evaluation still lands in polynomial
outputs because the original coefficients are polynomial. Local
calculations use the original chart, even at zero. Thus the right
side of (4) becomes

    D(J−J′) − Kδ∞ − 2(Σ I−Σ I′)
      ≤ D(J−J′) − Kδ − 2(Σ I−Σ I′−Kw).

## 5. Verification boundary

[Hermite rows](../../../ArkLib/Research/ProximityGap/Frontier/McaHermiteRows.lean)
prove the simultaneous interpolation and the exact target dimension
for $H\ge\sum_y q_y$.
[Shifted rank](../../../ArkLib/Research/ProximityGap/Frontier/McaShiftedRank.lean)
proves the loss bound from (3) for possibly infinite-dimensional sources.
[Signed dimension](../../../ArkLib/Research/ProximityGap/Frontier/McaSignedDimension.lean)
proves (4) for degree-truncated columns, with an upper bound on the
kernel and local image dimensions. Its theorem `two_marks` combines
the marked budgets, grid credit and strict site inequalities to
produce a kernel vector outside the multiplication image. The
instantiation with actual assigned factors and evaluations, the
rank formulas, the reciprocal variant and the geometric pricing
of the section still require the written proof. No threshold changes
follow from this replacement alone.
