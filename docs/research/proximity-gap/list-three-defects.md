# Three exceptions put the completing pairs on a quintic

## The picture

When the [two-label calculation](list-two-defects.md) reaches a
third exceptional label, the slope becomes a projective point.
There is an apparent problem. Two coordinates determine the sum
and product of a pair, and a point in a plane also has two free
coordinates. Why should many of the points fail to line up?

The key is to retain the constant coefficient in the interpolation
check. Three reciprocal evaluations of a quadratic determine it
up to scale. Recovering the monic normalization and the product
of the roots gives a degree-five equation in the projective plane.
No line containing a valid direction is a component. Thus many
completions supply many **independent triples**. Each such triple
determines a previously unknown locator evaluation. We can now
pay for all completions with the same prime-field estimate.

## 1. Consequences at eighth rate

Use the [setup of the two-label theorem](list-two-defects.md#1-two-consequences).
In particular the reference scalar formula on the 256th roots is
$$
         P(y)+\lambda(y^{32}-c/y),\qquad
         \deg P\le31,\quad \lambda\ne0,\quad c\in\mu_{256}.
$$
Allow an arbitrary change of value at $d$ labels, making a word
$v$. The budget unit is $B=154095187621958656428822154526901524485$,
and $h=2^{22}$.

**Physical list.** Take any eligible prime, normalized smooth
domain of length $256h$, any positive width and arbitrary physical
words $W_0,W$. Count distinct messages of degree below $32h$
with at least $34h$ hits against $W$. Each must also have 33
complete fibres against $W_0$ on a set where the *same* $v$
interpolates in degree at most 31. Here $v$ is on all 256 labels.
If $d\le8$, the count is **below $0.999B$**. The products of the
33 labels may vary. No auxiliary word or whole fibres have been
proved to exist for an arbitrary list.

**Scalar list.** On any 254 of the labels, take $d\le13$ and
allow any prime at least the BLS scalar prime with $256\mid p-1$.
Count distinct degree-at-most-31 polynomials with at least 33 hits
on $v$ and with a prediction from $h$ allowed values at one missing
label. Their number is **below $0.873B$**. Even $2^{30}$ allowed
pairs of a missing label and a predicted value, requiring just
one match, give **below $0.892B$**. In particular the
[scalar palette problem](list-structure.md#5-the-remaining-mathematical-question)
at budget $B$ requires distance at least 14 from every displayed
formula.

## 2. An equation for each pair

Normalize the auxiliary word by removing $P$ and dividing by
$\lambda$. As before, write $\delta_z$ for the resulting error
at $z$, and choose one 33-set per message. Write $\pi_I$ for
the product of a set $I$ and $L_I$ for its monic vanisher.

Fix three exceptional labels $a,b,c_0$ and consider selectors
meeting the exceptional set in exactly $D=\{a,b,c_0\}$. Remove
a pair of clean labels with vanisher $Q(Z)=Z^2-sZ+t$.
The remaining clean set $I$ has size 28. By
[the interpolation equation](list-two-defects.md#2-the-interpolation-equation)
we have
$$
  1-\frac{A}{t}=\frac{U}{Q(a)}+\frac{V}{Q(b)}+\frac{W'}{Q(c_0)},
                                                               \tag{1}
$$
where
$$
 A=\frac{c}{\pi_D\pi_I},\qquad
 (U,V,W')=\left(-\frac{\delta_z}{L'_D(z)L_I(z)}\right)_{z=a,b,c_0}.
$$
All four constants are nonzero. For a fixed core $I$, associate
to each completing pair the point
$$
                [1/Q(a):1/Q(b):1/Q(c_0)] .
$$
This is injective. Proportional evaluations on three distinct
labels give proportional quadratics, which are monic.

## 3. Five points on a line

**Lemma.** Over any field, at most five such points on a projective
line satisfy (1), for fixed nonzero constants and distinct nonzero
labels. No products need be excluded.

Write the point as $[1:x:y]$, where $xy\ne0$. Interpolate the
degree-at-most-two polynomial $P_*(Z)$ with values $xy,y,x$
at $a,b,c_0$. Denote its quadratic and constant coefficients by
$H,T$. The original monic quadratic must be $P_*/H$ and $t=T/H$.
Thus (1) implies
$$
              (T-AH)xy=HT(U+Vx+W'y).                          \tag{2}
$$
This is the affine chart of a homogeneous quintic. Points at
which we cleared a zero denominator are never needed.

If all line coefficients are nonzero, put $y=l+mx$ with $lm\ne0$.
Both $H$ and $T$ now have degree two in $x$, since the Lagrange
basis polynomial for the value $xy$ has nonzero quadratic and
constant coefficients. At each root of $xy$ exactly one of the
three prescribed values survives, so $H$ is coprime to $xy$.
An identity in (2) would force $H\mid T$, hence proportionality.
But $xy,y,x$ are independent polynomials in $x$, and leading
and constant coefficient are independent linear functionals on
quadratics. This is impossible. The nonzero polynomial has degree
at most five.

If just two line coefficients are nonzero, permute the three
labels and their data so $x=r\ne0$ is constant. Write
$H=h_0+h_1y$ and $T=t_0+t_1y$. Both constant terms are nonzero
by interpolation at $y=0$. Also $h_1,t_1$ cannot both vanish.
Otherwise the polynomial interpolating $r,1,0$ would be a
multiple of $Z$ vanishing at $c_0\ne0$.

An identity in (2) would first imply $U+rV=0$ by setting $y=0$.
Cancel $y$ to obtain
$$
                 r(T-AH)=HTW'.                              \tag{3}
$$
If both $H,T$ are nonconstant the degrees disagree. If just one is
nonconstant, set that one to zero at its root. The other is a
nonzero constant and $r,A$ are nonzero. This contradicts (3).
This step includes the case $t=ab$, where many different pairs
could have the same ratio at two labels. The third nonzero
residue prevents that exception. Finally a coordinate line
contains no admissible points. This proves the lemma.

The bound on points is attained in the algebraic lemma over
$\mathbb F_{17}$. Take $(a,b,c_0)=(1,2,3)$ and
$(A,U,V,W')=(1,1,13,16)$. The pairs
$$
             (4,12),\ (5,14),\ (5,16),\ (6,8),\ (14,16)
$$
give five distinct points with $y=4x+5$. Some pairs share a
label, so this does not prove sharpness when completions must
be disjoint.

## 4. Recovering a value of the core locator

Let $d_I$ count completions at $I$ and $e_I$ count ordered
linearly independent triples of their reciprocal evaluation
vectors. Two different points determine a line. The lemma gives
$$
    e_I\ge d_I(d_I-1)(d_I-5),\qquad
    210d_I\le1650+e_I,
$$
where the second inequality follows from
$(d_I-10)(d_I-11)(d_I+15)\ge0$ for an integer $d_I\ge0$.

Given the product of $I$ and three ordered completing pairs
whose vectors are independent, (1) is a nonsingular system for
$U,V,W'$. In particular we know $L_I(a)$. The earlier
[uniform locator value estimate](list-uniform-anchor.md#theorem)
with the adjusted sizes below gives at most $U_{28}$ such cores.
With $n$ clean labels there are at most $256\binom n2^3 U_{28}$
ordered triples summed over cores. Each row has $\binom{30}2=435$
choices of which pair to remove. Thus for each fixed triple
of exceptional labels the row count is at most
$$
             M_3(n)=\frac{1650\binom n{28}
                      +256\binom n2^3 U_{28}}{91350}.        \tag{4}
$$

## 5. Shorter locators at the same prime

The needed multiplicity bounds for prescribed product and
prescribed nonzero value at a label are
$$
                U_{28}=427\cdot10^{21},\qquad
                U_{29}=257\cdot10^{22}.
$$
These use exactly the same moment and frequency estimates as the
[uniform anchor proof](list-uniform-anchor.md#4-counting-the-exact-coincidences).
Here are details for the changed range. Rotate the query to 1,
then fix the selected subset of the 15 exponents divisible by
16 and cancel their factors. Let $N$ denote the number remaining.

For $N\ge17$ use $r=13,14,15,16$ on the respective intervals
$[17,19],[20,22],[23,25],[26,29]$. With $K_r$ from the earlier
proof put
$$
 G=\frac{N\sqrt{0.7716/3}}{1+\sqrt{(N-r)(N-1)/r}},\qquad
 \theta=\frac{2.76-G-0.004607}{2.76+1.595}.
$$
By equations (4) and (5) there and the conditional collision count,
a bound on the number of completions is
$$
        C_N=\left\lfloor\frac{\binom{240}{N-r} K_r}
                           {\binom Nr\theta}\right\rfloor .
$$
For $N<17$ pad to 17 using the other labels among the 240.
A fixed padding gives prescribed product and locator value for
the 17-set. Count all paddings, obtaining
$$
         C_N=\left\lfloor C_{17}
            \binom{240}{17-N}\big/\binom{240-N}{17-N}\right\rfloor .
$$
For $j=28,29$ the sum $\sum_{i=0}^{15}\binom{15}i C_{j-i}$
is at most $426598497551132453764519$ and
$2567126838702589084661749$ respectively, using outward
rounding in the replay. Both satisfy the stated bounds.

## 6. Adding all cases

On $m$ labels put $n=m-d$. Use the [two-defect count](list-two-defects.md#3-two-defects-give-a-family-of-lines)
with the new $U_{29}$, namely
$$
                M_2(n)=\frac{6\binom n{29}
                       +256\binom n2^2 U_{29}}{1350}.
$$
Rows meeting any exceptional labels number at most
$$
  256dU_{32}+\binom d2 M_2(n)+\binom d3 M_3(n)
       +\sum_{j=4}^d \binom dj\frac{\binom n{32-j}}{33-j}.    \tag{5}
$$
Only the last term forgets all the interpolation equations and
uses the disjoint 32-subsets. Clean rows are charged by the
[auxiliary coordinate argument](list-auxiliary-product.md) or
by the scalar prediction itself, as in the
[earlier calculation](list-two-defects.md#4-the-remaining-counts).
These are upper bounds rounded up in millionths of $B$.

| Model | Changes | Rows with a change | Total |
|---|---:|---:|---:|
| Physical, 256 labels | 0 | 0 | 986748 |
| Physical, 256 labels | 1 | 1 | 866357 |
| Physical, 256 labels | 2 through 7 | 152519 | 913556 |
| Physical, 256 labels | 8 | 237120 | 998157 |
| Scalar, 254 labels, $h$ predictions | 0 through 13 | 872817 | 872892 |
| Scalar, 254 labels, $256h$ predictions | 0 through 13 | 872817 | 891965 |

The same calculation exceeds the budget at 9 changes in the
physical statement and 14 changes in the scalar statement.
This does not establish that either threshold is sharp.

## 7. What survives with more than three changes in one row?

Here is a general independence statement. At a fixed core, the
completing pairs are disjoint. Otherwise two selectors share 32
sites. If a row contains $k$ specified exceptional labels, any
$j$ of the completing pairs give independent reciprocal evaluation
vectors on those labels as soon as $k\ge2j-1$. In fact a relation
would give a polynomial
$$
                   \sum_{i=1}^j u_i\prod_{l\ne i} Q_l(Z)
$$
of degree at most $2j-2$ vanishing on all $k$ labels. Evaluating
the resulting identity at either root of $Q_i$ gives $u_i=0$.
In particular, no three points are collinear from five specified
exceptional labels onwards. This uses no assumption about the
size of the field beyond the existence of the labels.

The count needs a full set of $k$ independent equations to recover
all $k$ residues by this method. Independence up to about half
that size does not provide the required reconstruction.

## Verification and the remaining issue

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListThreeDefects.lean)
checks the divisibility implication, the affine coefficient
contradiction including the exceptional product, the moving
coefficient test and the two triple charges. The parametrization,
the application of the locator bound and the list theorems
are written. The [replay](../../../scripts/probes/probe_list_three_defects.py)
uses exact rational arithmetic for (4) and (5) and the sizes
28 and 29. It also checks all 65536 nonzero coefficient tuples
in (1) for the indicated three labels over $\mathbb F_{17}$.

For more exceptional labels the reciprocal evaluations give
points in a higher-dimensional projective space. Even if many
directions are independent, specifying that many pairs to recover
one locator value can cost more than the entire budget. One
would need a cheaper way to recover that value or to use several
of the recovered values together. The separate problem of
messages with scattered physical hits is untouched by the
auxiliary hypothesis.
