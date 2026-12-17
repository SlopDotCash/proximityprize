# Exact third-order contact ranks from two weight filtrations

The [third-order interpolation](mca-third-quotient.md#1-the-interpolation-and-its-rank)
used disjoint slices and subtracted a subspace of the kernel.
Here we determine the entire rank of every local block, over every field.
The derivative application still requires that $2$ and $6$ be units.
[Arithmetic and MCA consequences](mca-two-stage.md) use the same contact
conditions as before.

## Why pair the weights?

A polynomial can have high order at the output even when none of its
individual monomials do. Dividing by the first coordinate turns the
problem into two vanishing conditions at two points. The difficulty is
that the tangent coordinates differ. The useful choice is to index the
basis by its **least** input term, then to spend the unused input weight
on cancellations at the second point. We can choose replacements by a
short recursion. To prove that these cancellations account for everything,
we count the output orders of the constructed basis and compare them with
the dimensions of the full output filtration.

This extends the [line and conic method](mca-line-conic-rank.md). The
conic already has a role in [Hertner's interpolation](https://hexagonmath.org/pdf/2612.00949v1).
Here a cubic and two additional quadrics permit exchanges between different
powers of the last variable. The pairing formula and the counting argument
are the new steps relative to the preceding proofs in this repository.
We make no claim of external priority.

## 1. Formula

In degree $t$ substitute
$$
              (u,v,w,z)=(V-B+C-E,V,B,C)
$$
with both ordered lists of variables weighted $0,1,2,3$.
For a monomial $u^s v^i w^j z^l$ put
$$
 \begin{aligned}
 I&=i+2j+3l,\qquad h=W-I,\\
 g&=\min(3s,3h,h+i+j,\lfloor(6h+3i)/4\rfloor),\\
 J&=j+2l+g .
 \end{aligned}
$$
We use $h$ here for unused index, separately from the scalar height
in the MCA profiles. On input indices $L\le I\le W$ the rank after
keeping output terms of weight below $M$ is **exactly** the number
of these monomials with $J<M$. This holds for integer $L,M$.

In particular, in the contact block $L=y,\ M=m+y-t$. Each monomial
is charged for $t-m+J<y\le I$. These shifts are already within the
permitted range. Output terms of weight below $y-t$ are automatically
absent since every input monomial has output order at least $I-t$.
Summing over shifts gives the unrestricted local layer rank
$$
             R_t=\sum_{s+i+j+l=t,\ I\le W}\max(0,m-s-g).
\tag{1}
$$
Global restrictions on powers of the site variable can lower this cost.

## 2. Two affine points

Divide by $u^t$ and set $a=v/u,\ b=(v-w)/u,\ c=(v-w+z)/u$.
The allowed space has total degree at most $t$ and weighted degree
at most $W$ for weights $1,2,3$ on $a,b,c$. The triangular change
between these coordinates and $a,a-b,c-b$ preserves the upper bounds
in both directions. The minimum input weight uses the latter coordinates
at zero. At the other point we have
$$
 a-1=(B-C+E)/u,\qquad b-1=(-C+E)/u,\qquad c-1=E/u.
$$
Set $V=1$ in the homogeneous output. The remaining exponents still
determine the missing exponent. In the completed local ring $u$ is
a unit with constant term one and the three lowest parts are $B,-C,E$.
Their algebraic independence proves that minimum output weight is the
order in the centered coordinates of weights $1,2,3$. Translation by
$(1,1,1)$ preserves both upper bounds in both directions. Consequently
the dimension of the output tail of order at least $M$ in the entire
capped space is the number of input monomials with $I\ge M$.

## 3. A triangular basis

Use the lexicographically least $(I,j,l)$ to pick the initial monomial.
At fixed $t$ this determines all exponents. The order respects products.
The cost of a replacement is the maximum input weight above its initial
weight. Gain is the increase of the minimum output weight relative to
the initial monomial alone.

| Initial | Replacement | Cost | Gain |
|---|---|---:|---:|
| $u$ | $v-u$ | 1 | 1 |
| $u$ | $u-v+w$ | 2 | 2 |
| $u$ | $v-u-w+z$ | 3 | 3 |
| $uv$ | $P=uv+uw-v^2$ | 1 | 2 |
| $uv$ | $Q=uz-uv-vw+v^2$ | 2 | 3 |
| $uw$ | $R=(v-u)(w+z)-w^2$ | 2 | 3 |
| $uv^2$ | $T=u^2z+u^2w-2uvw-uv^2+v^3$ | 1 | 3 |

Unpaired variables stay unchanged. For $T$ the tie is won by $uv^2$.
The lowest output parts of $P,Q,R,T$ are respectively $VC-B^2$,
$VE-BC$, $BE-C^2$, $V^2E-2VBC+B^3$. These are nonzero in every
characteristic. Both costs and gains add on products.

The following recursion attains $g$. Stop when either $s$ or $h$
is zero. Otherwise make one replacement, subtract its input exponents
and cost, then repeat on the residual tuple.

* For $i\ge2$ use $T$.
* For $i=1$ use $Q$ if $g=3s$, and $P$ otherwise.
* For $i=0$, $j>0$, $h\ge2$ use $R$.
* In the remaining cases use a linear replacement of cost $\min(3,h)$.

Each step lowers $g$ by precisely its gain. For $T$ all four entries
of the minimum decrease by three. In the $Q$ case the fourth entry
implies $h\ge2s$ and the third gives $h+1+j\ge3s$. After removing
$Q$ the remaining gain is $3(s-1)$. In the $P$ case with $i=1$,
$g=\min(3s,h+1+\min(j,\lfloor(h-1)/2\rfloor))$ for $h\ge1$.
Subtracting two gives the new minimum when $g<3s$. For $i=0$ use
$g=\min(3s,h+\min(j,\lfloor h/2\rfloor))$.
[Lean checks the recursion](../../../ArkLib/Research/ProximityGap/Frontier/McaThirdFlags.lean)
against the original four-entry definition.

The resulting polynomials have distinct input initial terms. They form
a basis, and those with $I\ge L$ span the corresponding input tail.
They have output orders $J$. This alone proves (1) as an upper bound,
which suffices for safety. Exactness requires a further count.

## 4. Counting the output orders

We show that the multisets of $J$ and $I$ are identical at each $t,W$.
Use formal variables $D,X,q$ recording degree, cap and output order,
and put $Y=Xq$. The desired identity is
$$
 \mathcal F=\sum_{s,i,j,l,h\ge0} D^{s+i+j+l}X^{i+2j+3l+h}q^J
    =\frac1{(1-X)(1-D)(1-DY)(1-DY^2)(1-DY^3)}.
$$
The right side is the series for $I$. Abbreviate the following
generating monomials by letters local to this section.
$$
 A=DX,\quad B=DXY,\quad C=DXY^2,\quad
 P=D^2Y^2,\quad T=D^3Y^3,\quad R=D^2Y^4.
$$
Free $z$ powers supply $1/(1-C)$. Strip all possible $T$ factors,
supplying $1/(1-T)$ by the first recursion rule. Each residual tuple
extends uniquely by any given number of such factors.

For $i\ge1$ and either $s=0$ or $h=0$, the gain is zero. This contributes
$A/((1-B)(1-D)(1-X))$ after removing the two free factors. Otherwise
either $i=0$, or $i=1$ with $s,h>0$. In the second case strip one
$P$, provisionally counting gain two. Let $e=0,1$ indicate these
cases. With $s,h$ now the remaining counts, the additional gain is
$$
          \min(3s+e,h+\min(j,\lfloor h/2\rfloor)).
$$
This follows by substitution in the original formula and includes
the possible upgrade of $P$ to $Q$. While $s,j>0$ and $h\ge2$ strip
$R$. This lowers the additional gain by three and the baseline by one.
The resulting free factor is $1/(1-R)$.

If $j=0$ the remaining gain is $\min(3s+e,h)$. For $j>0$ one has
$s=0$ or $h<2$, where the same expression applies. Write
$$
\begin{aligned}
 F_e&=\sum_{s,h\ge0}D^sX^h q^{\min(3s+e,h)}
 =\frac{1/(1-D)-Y^e/(1-DY^3)}{1-Y}
   +\frac{Y^e}{(1-X)(1-DY^3)},\\
 E_e&=1+\frac{Z_e}{1-X}+\frac{D(1+Y)}{1-D},
       \quad Z_0=X,\quad Z_1=Y,\\
 H_e&=F_e+B E_e/(1-B).
\end{aligned}
$$
The first line splits the sum at $h=3s+e$. The second counts $s=0$
and then $s\ge1$ with $h\in\{0,1\}$. We have proved
$$
 (1-C)(1-T)\mathcal F =
 \frac{A}{(1-B)(1-D)(1-X)} + \frac{H_0+P H_1}{1-R}.
$$

For clarity put $f_e=(1-D)(1-X)(1-DY^3)F_e$,
$b_e=(1-D)(1-X)E_e$ and $l_e=(1-B)f_e+B(1-DY^3)b_e$.
Simplification gives
$$
\begin{aligned}
 f_0&=(1-X)D(1+Y+Y^2)+1-D,\\
 f_1&=(1-X)(1+DY+DY^2)+Y(1-D),\\
 b_0&=1-DX+D(1-X)Y,\qquad b_1=1-X+Y(1-DX).
\end{aligned}
$$
After clearing denominators the target identity reduces to
$$
 A(1-R)(1-DY^3)+l_0+P l_1
 =(1-B)(1-C)(1+DY+D^2Y^2)(1+DY^2).
$$
This [polynomial identity is checked in Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaThirdFlags.lean).
Thus for every $M$ the basis elements with $J\ge M$ are an independent
subset of the output tail of its full dimension. They span it. The
input and output tails now have a common adapted basis, so their
intersection is spanned by the common subset. This proves exactness.

## 5. Computing the ranks

For fixed $i,j,l$ let $n_0=i+j+l$ and $G$ be the minimum of the last
three entries defining $g$. The summand in (1) is $(m-4s)_+$ for
$s<\lceil G/3\rceil$ and $(m-s-G)_+$ thereafter.
The [C++ implementation](../../../scripts/probes/probe_mca_third_flags.cpp)
adds the two affine functions on their positive intervals with difference
arrays indexed by $t=n_0+s$. It uses $O((W+1)^3+V+1)$ operations and
$O(V+1)$ storage for jet cap $V$. Even at the asserted parameter limits,
there are at most $6001^3$ triples. Four endpoint updates per triple,
each with absolute intercept at most $60000$ and absolute slope at
most four, fit signed 64-bit integers even after multiplying slopes by
$t\le20000$. All weighted profile sums use Python integers.
