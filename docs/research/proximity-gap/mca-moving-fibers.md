# Can each challenge use a different rational map?

Keep the field, grid and two error allowances of the
[fixed-map theorem](mca-fiber-compression.md#a-theorem-about-the-choice-of-a-partition).
In particular $n=256m=2^{30}$ and $k=128m$. At each counted challenge
we require a witness $S$, $|S|\ge132m$, and an occupied union $C$ of
grid fibers of the chosen degree-$d$ map, indexed by $I$, with
$$
 |S\setminus C|+2|C\setminus S|\le3m,\qquad d|I|-|C|\le8m.             \tag{1}
$$
Exclude the exceptional maps of that theorem. Allow the chosen map,
its degree and $I$ to depend on the challenge. Consider two kinds
of dependence.

* If the coefficients of a presentation $P_z/Q_z$ are polynomials
  of degree at most $2^{66}$ in the challenge $z$, the number of
  labels is below the BLS budget.
* If the coefficients are affine-linear in **five parameters**, the
  number is below $2^{126}$. The parameters may be arbitrary functions
  of the challenge.

In both cases require no simultaneous zero of the displayed numerator
and denominator on the grid at the chosen parameter values. Degrees
of the rational maps are measured after cancellation. These are
written results. The [arithmetic check](../../../scripts/probes/probe_mca_fiber_compression.py)
uses rational numbers throughout.

## One parameter supplied by the challenge

For every unordered pair of different sites ask whether
$$
                P_z(x)Q_z(y)-P_z(y)Q_z(x)=0.                        \tag{2}
$$
Except for at most $2^{67}\binom n2$ labels, all answers are independent
of $z$. Indeed, a nonidentity has at most $2^{67}$ roots. The remaining
maps have exactly the same partition. Choose one of minimum degree
among them, if any. Its fibers realize all the same unions and the
degree charge in (1) can only decrease. The fixed-map theorem gives a
total at most $2^{114}+2^{66}n(n-1)$.

For five independent parameters the same root count fails. A collision
equation can vanish on an entire hypersurface. The replacement is to
show that a competing map needs to satisfy **many** equations missed by
one reference map. Each equation removes one parameter, and a double
count pays for the choices of equation.

## Two bounds for a single partition

First treat $d\le n/8$ when at least one component of
$\phi(x)=\phi(y)$ has multiplicatively independent coordinates.
Write $g$ for the number of dependent graphs, $z_0=g/d$, $s=n/d$,
$t=s/(1-z_0)$, $r_y=b_y/d$, $w_y=(2r_y-1)_+$, where $b_y$ is the
number of grid sites over $y$. Put
$$
 L(t)=\min(t/2+7,2t/5+14,t/3+23),\qquad U=(1-z_0)L(t).
$$
The [curve estimate](mca-fiber-compression.md#how-much-of-the-grid-can-lie-in-nearly-full-fibers)
for a component of bidegree $(a,a)$ and a square of side $j=2,3,4$
bounds its grid pairs by
$$
           2na/(j+2)+(j^2+2j-1)a^2.                               \tag{3}
$$
The descended degrees are at least eight and $8na<p$.
The independent components have $\sum a=d-g$, hence
$\sum a^2\le(d-g)^2$. On a fiber each such component has at least
$adw_y$ pairs by specialization. Together they cover at least
$b_y^2-gb_y$ pairs, since the dependent graphs cover at most $gb_y$.
Comparing both lower bounds with the sum of (3) gives
$$
              \sum_y w_y\le U,\qquad
              \sum_y r_y^2\le z_0s+(1-z_0)U.                       \tag{4}
$$
Before trimming, $|C|\ge129m$ and the deficit is at most $8m$.
Thus $\sum w_y\ge121s/256$. The side-four bound now gives
$t\le17664/107<166$.

Trim as in the fixed-map proof, discarding fibers below $d/9$.
The retained index set $J$ satisfies $\sum_J r_y\ge s/2$ and
$\sum_J(1-r_y)\le s/32$. For $1/9\le r\le1$ we use
$$
     \log_2(1+2^{12r-17/2})\le r^2+\tfrac{21}{8}(2r-1)_+.           \tag{5}
$$
To verify this subtract the right side. On the first interval through
$1/2$ the difference has increasing second derivative and starts with
negative first derivative, so it takes its maximum at an endpoint.
On the second interval it is convex, since with $y=2^{12r-17/2}$
we have $1/6\le y\le12$ and $144(\log 2)y/(1+y)^2>2$.
At $1/9$ use $\log_2(1+y)\le3y/2$ and $y<1/128$. At $1/2$ and 1 the
claims follow by taking fourth and eighth powers respectively.

Weight each included fiber by $2^{(7r_y-17(1-r_y))/2}$, so every
retained subset has weight at least $2^{95s/64}$. Expanding the product
of the two choices over eligible fibers and using (4) and (5) gives
$$
 \log_2\#\{J\}\le
 (1-z_0)\big[(29/8-z_0)L(t)+(z_0-95/64)t\big]<48.5 .
$$
The expression is piecewise linear in $t$. At $0,70,135,166$ maximize
the quadratics over $0\le z_0\le1$. The four maxima are less than
$25.38,48.35,47.74,44.72$.

For a given $J$, three witnesses share at least $k$ sites. In the
affine-line argument at least those $k$ sites agree with both coefficient
polynomials, so only $n-k$ sites can distinguish the labels. This cap
also covers populations below three. We have proved a bound of
$2^{77.5}$ per partition in this case.

## A competing map must lose collisions

Let $\phi$ be as in the last section, with the selected union $C$.
Suppose $\psi$ has degree $1\le d'\le d$ and is inequivalent up to a target
projectivity. Then more than $n^2/400$ ordered pairs in $C^2$ satisfy
$\phi(x)=\phi(y)$ but $\psi(x)\ne\psi(y)$.

To see this take $K(\phi,\psi)=K(\theta)$ by Lüroth, where the constants
are algebraically closed and $h=\deg\theta$. Then $h\mid d,d'$ and
$h\le d/2$. The common components of the two collision curves are
precisely the components of $\theta(x)=\theta(y)$, by expressing
$\theta$ as a rational function of the other two at the generic point.
No projection of a component is constant. The curves are reduced by
separability. After removing the common part, Bézout on
$\mathbf P^1\times\mathbf P^1$ bounds the remaining intersection by
$2(d-h)(d'-h)$. The shared ordered pairs thus number at most
$h|C|+2(d-h)^2$. The total $\phi$-pairs are at least
$d|C|-8md$, by $\sum_I b_y(d-b_y)\le8md$.

An independent component has $a\ge n(121/256-1/3)/23>n/166$ by (3).
It lies either in the common part of degree $h$ or in its complement
of degree $d-h\ge h$. Hence $u=(d-h)/d\ge\max(1/2,s/166)$. The
fraction of separated pairs out of all $n^2$ pairs is at least
$$
              (129u-8)/(256s)-2u^2/s^2>1/400.
$$
This increases in $u$ for $s\ge8$, and at its lower envelope the
minimum occurs at $s=83$.

## Counting parameter choices

Assign one map to each label. Work on any irreducible affine parameter
variety of dimension $r$ and degree $\Delta$ over the algebraic closure.
Among the small-degree independent maps occurring there choose one of
minimum degree as reference. Its projective class costs at most
$2^{77.5}$ labels. Each remaining assignment satisfies more than
$n^2/400$ of the equations (2) that fail at the reference. Each is a
proper hypersurface section of degree at most two. The sum of degrees
of its irreducible components is at most $2\Delta$. Summing over ordered
pairs, dividing by $n^2/400$, and inducting down the dimension therefore
bounds the population by
$$
                   2^{77.5}\Delta\sum_{i=0}^r800^i .
$$
At dimension zero there is only one parameter point. Each induction step
may choose a different reference.

For $d>n/8$ use the common refinement of all grid partitions in this
degree class occurring on the current variety. Retain in each selected
fiber a largest refinement block. Each selected fiber has more than
$3d/4$ sites by (1). If the total loss is at most $m$, each retained
block has more than $23m$ sites. There are at most eleven such blocks
in the refinement. The same triple-intersection argument as for (2)
of the fixed-map proof applies to each union, at a total cost of at most
$2^{11}(n-k)=2^{40}$ labels. Otherwise, in a selected fiber of size $b$
with largest block of size $a$, at least $b(b-a)$ ordered pairs coincide
for the assigned map but separate somewhere on the variety. Hence more
than $3dm/4>n^2/3000$ equations give proper sections. This case costs
at most $2^{40}\Delta\sum_{i=0}^r6000^i$.

Finally, in the all-dependent case each nonexceptional map satisfying
(1) is a cyclic or dihedral quotient with $d\ge4m$. Across these
degrees there are fewer than 512 grid partitions. Indeed for rotation
subgroup order $b$ there is one cyclic action and at most $n/b$ choices
of a reflection coset. There are at most 65 orbits in each partition,
giving cost at most $512\cdot2^{65}(n-k)$.

Set $r=5$ and $\Delta=1$. The sum of the three bounds is below $2^{126}$.
This conclusion rules out many deformations of a power map under (1).
The exceptional maps, arbitrary higher-dimensional choices and witnesses
lacking a near-complete fiber description remain outside the conclusion.
