# Dense complete fibres force a cyclic or dihedral map

Let $n$ be the grid order and work over an algebraically closed field
of characteristic zero or $p>n(n+1)$. After scaling the grid to
$\mu_n$, let $t$ be a rational function of degree $h\ge1$. Suppose
$q\ge1$ distinct fibres each consist of $h$ distinct grid sites.
There may be other complete fibres.

**Theorem.** If
$$
              3q>2\left(\left\lfloor\frac{n-2}{h}\right\rfloor+4\right),
                                                               \tag{1}
$$
then up to a fractional linear change of the **target**, either
$$
 t=x^h,\quad h\mid n,\qquad\text{or}\qquad
 t=\lambda x^{h/2}+(\lambda x^{h/2})^{-1},
 \quad 2\mid h,\quad h/2\mid n,\quad \lambda\ne0 .
$$
In particular $h$ is a power of two when $n$ is a power of two.

The key observation is that the second derivative of the grid vanisher
produces a rational function constant on all the selected fibres. Its
degree costs the number of uncovered sites plus fewer than four fibre
degrees. Interpolation makes the constancy hold on the entire parameter
line. The residues then determine the ramification.

For related work on small value sets on a **whole finite field**, see
[Rational functions with small value set](https://www.sciencedirect.com/science/article/pii/S0021869320304749).
The argument here uses only the specified multiplicative grid.
The [three-fibre degree classification](dyadic-full-fiber-degree-spectrum.md)
has weaker coverage hypotheses in characteristic zero. We do not assume
any transfer of complex incidences to the production primes.

## 1. Interpolating a function on complete fibres

Choose the target infinity to avoid the images of the grid, zero,
infinity and all ramification points. Write $t=a/b$ in lowest terms,
$\deg b=h$, and $W=a'b-ab'$. We have $\deg W\le2h-2$ and $W\ne0$ by
separability since $h\le n$. Put
$$
  f(T)=\prod_{\tau}(T-\tau),\quad
  Z=x^n-1=G b^q f(t),\quad u=\deg G=n-qh .
$$
Here the product uses just the selected values. Each $a-\tau b$ has
degree $h$ and simple roots on the grid. Thus $G$ is a polynomial
with simple roots at the uncovered sites, with a constant factor
chosen to give the equality.

At a selected site $x$, $Z''/Z'=(n-1)/x$. Differentiating
$Z=M f(t)$ twice with $M=G b^q$ gives
$$
 \frac{2M'/M+t''/t'-(n-1)/x}{t'}
                   =-\frac{f''(t)}{f'(t)} .
$$
All denominators are nonzero at those sites. Since $t'=W/b^2$, the
left side is the function
$$
 R=\frac{b^2}{W}\left(2\frac{G'}{G}
       +2(q-1)\frac{b'}b+\frac{W'}W-\frac{n-1}{x}\right).      \tag{2}
$$
Taking denominator $V=xGW^2$ gives $R=U/V$ with both degrees
at most $u+4h-2$. The numerator terms are constant multiples of
$b^2 x W G'$, $b x G W b'$, $b^2 x G W'$ and $b^2 G W$.

Let $m=\lfloor (u+4h-2)/h\rfloor$. Every polynomial of degree less
than $(m+1)h$ has a unique expansion
$$
              b^m\sum_{i=0}^{h-1}x^i U_i(t),\qquad \deg U_i\le m .
$$
Indeed the dimensions match. An expansion giving zero specializes on
each generic fibre to a polynomial of degree below $h$ vanishing at
$h$ distinct points, forcing every coefficient to vanish.

Use these expansions for $U,V$. For each selected $\tau$, interpolation
at its $h$ sites gives $U_i(\tau)=(-f''/f')(\tau)V_i(\tau)$ for every
$i$. Thus $U_i V_j-U_j V_i$ vanishes on the selected values. By (1)
we have $q>2m$, so every such minor is identically zero. Taking any
nonzero $V_j$ proves
$$
                      R=R_0(t),\qquad R_0=U_j/V_j .            \tag{3}
$$
We only assert descent of the left side of (2). Agreement on the
selected fibres need not imply the identity $R_0=-f''/f'$.

## 2. The two distinguished points and all remaining branches

The pullback of the differential $R_0(T)\,dT$ is
$$
  2\,d\log G+2(q-1)\,d\log b+d\log W-(n-1)\,d\log x .          \tag{4}
$$
For a point $z$ of ramification index $e_z$ the residue of a pullback
equals $e_z$ times the residue at its image. Here it suffices to use
simple poles. Any pole of order $l>1$ downstairs would pull back
to order $e_z(l-1)+1>1$, since $e_z$ is invertible, contradicting
(4). A simple pole gives the residue formula by a local parameter.

Above finite target values, the residue divided by $e_z$ is
$$
  \begin{cases}
   1-n/e_z & z=0,\infty,\\
   1+(2\epsilon_z-1)/e_z & z\ne0,\infty,\quad
                      \epsilon_z={\bf1}_{G(z)=0}.
  \end{cases}                                                \tag{5}
$$
At a finite point under consideration $b$ is a unit and $W$ has
order $e_z-1$. At infinity the order of $t'$ is $e_\infty+1$,
so $\deg W=2h-e_\infty-1$. The residue there is
$-2u-2(q-1)h-\deg W+n-1=e_\infty-n$.

There is no wraparound in comparing (5). A mixed fibre would require
$n e_z=\pm e_0$ or $\pm e_\infty$ in the field, with both sides
bounded in absolute value by $n^2$ and $n$ respectively. Condition
(1) implies $q>1$, so $h<n$ and even the positive equality is
impossible over the integers. The other comparisons use $n\ne0$
and $2h<p$ in positive characteristic. Thus fibres containing either
distinguished point contain only distinguished points. On each other
finite fibre all indices and all indicators $\epsilon_z$ coincide.
The target infinity was chosen unramified.

If $0,\infty$ have distinct images they are both totally ramified.
Sending their images to $0,\infty$ gives a constant times $x^h$ by its
divisor. The ratios of points of one selected fibre give $\mu_h\subseteq
\mu_n$.

Otherwise these two points have equal indices $h/2$. Total ramification
is $2h-2$, by counting the zeros of $W$ and the index at infinity.
The two points use $h-2$ of it. Every remaining branch fibre has a
uniform index $e\ge2$ and contributes $h-h/e$, at least $h/2$ and
strictly below $h$. There must therefore be exactly two such fibres,
both of index two.

Send the common image to infinity and the other two branch values
to $2,-2$, writing $v$ for the resulting map. All orders of $v^2-4$
are even, so this function is a square in the algebraically closed
constant field's rational function field, by factoring numerator and
denominator. Write $z=(v+\sqrt{v^2-4})/2$. The other root is $z^{-1}$.
Since $v=z+z^{-1}$, all zeros and poles of $z$ lie at $0,\infty$, with
orders $h/2$. Replacing $z$ by its inverse if needed gives
$z=\lambda x^{h/2}$. Rotation by every $(h/2)$-th root of unity
preserves each selected fibre, proving $h/2\mid n$.

## 3. A bound for every marking at the half-rate predecessor

Put
$$
 n=2^{30},\quad D=536870911,\quad A=549453955,\quad
 g=A-D=12583044,\qquad B=154095187621958656428822154526901524485 .
$$
Let $M>B$ distinct messages of degree at most $D$ at any positive
finite width agree with a word at $A$ or more sites on a smooth
coset. Mark exactly $A$ hits for each. Extend constants as needed.
Write $h$ for the height of a parameter of the **locator ratio field**.
Then, for every such marking,
$$
                  q\ge144,\qquad h\le 5064819,\qquad 2h<g .   \tag{6}
$$
These bounds do not require the message ratio field to coincide
with the locator field or any upper bound on their dimensions.

Indeed use the [squarefree locator normalization](common-agreement-quotient.md#1-normalize-the-two-series-together)
for the locator series alone. Each original locator has a common
fixed factor and exactly $c$ complete simple degree-$h$ fibres.
The union of the parameter roots gives $q$ selected values. Equal
$c$-subsets give identical marked sets and hence identical messages
by $A>D$. Thus $M\le\binom qc$ and $q\ge131$, since
$\binom{130}{65}=95067625827960698145584333020095113100<B$.

In case (1), $h$ is dyadic and $131h\le n$ gives $h\le2^{22}$.
Otherwise
$$
            (\lceil 3q/2\rceil-4)h\le n-2 ,                  \tag{7}
$$
so $h\le5563429$. Both give $2h<g$. Two distinct root sets now
differ by at least three replacements. At distance at most two
their messages would share at least $A-2h>D$ hits. The radius-one
balls in the space of $c$-subsets are disjoint. If $q\le143$, embed
the palette into 143 sites and use balls in that enlarged space.
Their population bound is
$$
       \max_c\left\lfloor\frac{\binom{143}c}{1+c(143-c)}\right\rfloor
         =144749950953333286719520525668158497445<B .
$$
Consequently $q\ge144$ and (7) gives $h\le5064819$, proving (6).

## 4. Combined dimension 134

Write $r,s$ for the affine dimensions of the messages and monic
locators. When $r+s=134$, [field rigidity](pp26-fieldrigidity.md)
gives a common parameter, $55\le r,s\le79$ and no dimension loss
under scalar packing. Write $d$ for the intrinsic message degree and
$k=d-r+1,\ w=c-s$. Then
$$
         k\ge5,\qquad w\ge7,\qquad q\ge148,\qquad h\le4925421 .
$$

In fact [common agreement descent](common-agreement-quotient.md)
gives a quotient on $d+c+L$ sites with $L=\lceil g/h\rceil\ge3$.
A message has at least $d+L$ hits and every nonzero locator value
implies a hit. For any $3\le j\le L$ keep $d+c+j$ sites.
On the nonzero positions of another locator each error row has at
least $j$ nonzero entries by the degree bound. The same crossing
supplies at least $j$ nonzero locator positions against the error
row. Multiply either family by polynomials of degree below $j$.
[Subspace separation](shared-locator-rank.md#restriction-to-whole-subspaces)
therefore gives
$$
 M\binom{s+j-1}s\le\binom{s+d+2j-1}s,\qquad
 M\binom{r+j-1}r\le\binom{r+c+j-1}r .
$$
The error products use dimension at most $d+j$ for message products
plus $j$ for received word multiples. Locator products use dimension
at most $c+j$. At $j=3$ either $k\le4$ or $w\le6$ would give
$$
 M\le\max_{55\le x\le79}\left\lfloor\binom{142}x/\binom{x+2}2\right\rfloor
 =143765831240169598872748338722085158787 < B .
$$
Now $q\ge d+c+L\ge148$ and (7) or the dyadic case bounds $h$.
Increasing the guaranteed surplus strengthens the calculation.

| Surplus at least | Minimum $k$ | Minimum $w$ | Palette size at least |
|---:|---:|---:|---:|
| 3 | 5 | 7 | 148 |
| 4 | 7 | 10 | 156 |
| 5 | 10 | 14 | 163 |
| 6 | 12 | 17 | 170 |

## 5. Verification and remaining cases

[DenseGridFibres.lean](../../../ArkLib/Research/ProximityGap/Frontier/DenseGridFibres.lean)
proves the field calculation at a simple zero, both polynomial
interpolation implications and the height implications from the
two alternatives. The geometric derivation of (1), the residue and
branch argument, and the application to lists are written proofs.

[The exact verifier](../../../scripts/probes/probe_dense_grid_fibres.py)
checks the population comparisons and enumerates the 174,674 distinct
pencils generated by pairs of disjoint full fibres on the grids
$(n,h)=(16,2),(16,3),(32,2)$ in characteristic 65,537. It checks (2)
on representatives of each fibre count and on nine explicit
higher-coverage examples, including dihedral maps missing grid sites.
These tests exercise the identities without inferring a theorem from
the enumeration.

~~~sh
python3 -B scripts/probes/probe_dense_grid_fibres.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/DenseGridFibres.lean
~~~

The sparse alternative still allows surplus three. The list cases of
higher surplus and larger dimension, and the unrestricted first
failure, remain open.
