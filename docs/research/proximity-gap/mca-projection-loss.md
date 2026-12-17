# A moving direction must trace a line or stay still

The [moving-label argument](mca-moving-labels.md) associates
projective points to labels and a moving kernel to the physical
coordinate. What stops that kernel from tracing a complicated
curve? In a quotient by the kernel, the messages can all be
made zero at the same point. That buys a free degree. It is
precisely the possibility of **identifying distinct labels**
that prevents us from spending this degree elsewhere.

An isolated identification need not matter. We can discard a
few labels and still profit. The consequence is geometric.
When just one direction is left, the kernel must lie on a
secant for every value of the parameter. In higher dimension
a single small linear space accounts for every identification
that genuinely depends on the parameter.

## 1. The price of saving degrees

Use the unrestricted [maximum of total excess](mca-excess-rigidity.md#1-total-agreement-above-the-dimension)
on any injective grid over the BLS scalar field, with
$n=2^{30}=2k$, $A\in\{553650579,553650580\}$,
$J=A-k$ and $M=\lfloor p/2^{128}\rfloor+1$.
Assume a family of $M$ genuine labels exists. At the maximum
write $W=\sum_i(s_i-k)\ge MJ$.

Suppose some labels are discarded, losing total excess $D$.
On the same grid take *any* new received pair, distinct new
labels for the survivors and messages in dimension $k-h$,
where $1\le h\le\lfloor J/2\rfloor$. Require each old mask
to remain a set of agreements and to admit no joint explanation
in this smaller code. Extra hits are allowed.
Let $l$ count the survivors and $U=W-D$.
Then
$$
             nD\ \ge\ h\bigl((n-k-h+1)l-2U\bigr).               \tag{1}
$$

Indeed, multiply the new pair and all messages by the vanisher
of a uniformly random $h$-subset $B$ of the grid. This restores
dimension $k$ and adds all of $B$ to every old mask $S_i$.
Discard a survivor if it becomes joint on $S_i\cup B$.
In that case the two explanations vanish on $B$ and divide
down to a joint explanation in dimension $k-h$ on $S_i\setminus B$.
All such explanations for this label agree, even across different
choices of $B$. The overlap has at least $s_i-2h\ge k-h$ sites.
If there is any loss, one fixed site of $S_i$ disagrees with
this unique pair and must belong to every losing $B$.

Each site belongs to $B$ with probability $h/n$. The expected
number of new hits outside $S_i$ is $h(n-s_i)/n$. A deletion
costs the old excess and at most $h-1$ new hits because it had
to include the fixed site. Its probability is at most $h/n$.
Thus the expected net gain from this label is at least
$$
          \frac hn\bigl(n-s_i-(s_i-k)-(h-1)\bigr).
$$
Sum and use maximality, which proves (1).

Here is a uniform consequence, with sufficiently little slack
to make it useful to keep the dependence on $h$.
$$
                         D>\frac{3h}{8n}W.                       \tag{2}
$$
Indeed write $H$ for the number of survivors with **original**
score at least $759260000$. The [Johnson estimate](mca-excess-rigidity.md#the-population-estimate)
gives
$$
 H\le684n\,10^{18},\qquad U\le222389088l+Hk.
$$
If $8nD\le3hW$, then $U\ge(1-3\cdot8389834/(8n))W$.
To see the contradiction without rounding, put $a=222389088$,
$b=536870912-8389834+1$. Then
$$
 8b l-16U\ \ge\ (8b/a-16)U-8bHk/a\ >\ 3W
$$
using $W\ge M\cdot16779667$. This contradicts (1).
Even if an additional $n^2$ discarded labels are charged
separately, the others alone must have cost more than
$hW/(3n)$, since $n^2 k<W/(24n)$.

## 2. What a projection must identify

We recall the [polynomial relations](mca-moving-labels.md#3-a-degree-budget-for-the-common-space)
with the notation adapted to an excess maximum. Let $r$ be the
dimension of the enlarged space of rows modulo codewords.
On every mask the restrictions of these rows span a line
modulo codewords. Write $w(x)\in F^r$ for a column of values.
There are distinct projective label points $[c_i]$ spanning
the space and polynomials $B_i$ of degree below $k$ with
$$
       w(x)=B_i(x)+c_i b_i(x)\quad(x\in S_i),
$$
where the scalar $b_i$ is not interpolable on $S_i$ in that
degree range. These facts use the original pair and
[uniqueness](mca-excess-rigidity.md#3-consequences-of-uniqueness).
The shifted basis construction uses only the sizes of the
grid and masks. The affine-line exclusion needs more than $n$
labels, available by the population bound.

Put $s=\lfloor J/2\rfloor$. For the short rows $[P,-U_0]$
of shifted degree at most $s$, write
$$
   P B_i=U_0-Pc_i\beta_i,\qquad
   q=\dim_{F(X)}\ker P,\qquad 1\le q\le62.                       \tag{3}
$$
The entries of $P$ have degree at most $s$. The rational $\beta_i$
exist by cross multiplication since $k-1+2s<A$.
All the following projection arguments also work for any polynomial
matrix and right side with these degree and compatibility properties.

Group the nonzero $P(X)c_i$ according to proportionality over
$F(X)$. Drop the zero columns and retain a label of largest
original excess in each group. Write $D_0$ for the excess dropped.
Then
$$
                              D_0> W/(3n).                       \tag{4}
$$

To prove this, specialize $X=y$ away from the grid and from the
zeros of one nonzero entry of each retained column. At most
$n+Ms\le2Mn$ values are forbidden. At every remaining value the
corresponding $\beta_i$ is regular by (3). Two retained columns can
become proportional only at a zero of some fixed nonzero minor
of degree at most $2s$. Thus at some allowed $y$ the number of
additional colliding pairs is at most
$$
                   \frac{2sM^2}{p-2Mn}<2^{24}.
$$
Delete at most that many more labels to make all images distinct.
If there are no survivors the bound follows immediately.

Choose two linear functionals $a,b$ on the target of $P(y)$ so
that $bP(y)c_i\ne0$ and
$t'_i=-aP(y)c_i/(bP(y)c_i)$ are pairwise distinct on the survivors.
First avoid the hyperplanes for $b$, then those for $a$ after
normalizing by $b$. Each step excludes fewer than $p$ proper
hyperplanes since $M^2<p$. Set the new received rows to
$aP(y)w,bP(y)w$. Their folds on $S_i$ have messages
$$
                       (a+t'_i b)P(y)B_i(X).
$$
They remain genuine because the second row contains a nonzero
multiple of $b_i$ modulo codewords on $S_i$. By (3) the displayed
messages take values $(a+t'_i b)U_0(y)$ at $y$. Subtract the
corresponding constants from the two rows and their folds.
Divide all rows and messages by $X-y$. A joint explanation in
dimension $k-1$ would multiply back, so these are witnesses as
in Section 1. Applying (2) with $h=1$, including the allowance
for the additional deletions, proves (4).

## 3. A single small space for the moving identifications

Let $K=\ker P\subset F(X)^r$ and $C_0=K\cap F^r$, with
$c=\dim_F C_0$. Every zero column comes from $C_0$.
An identification with constant ratio is precisely equality
of projective points modulo $C_0$ for nonzero images. For all
the remaining identifications there exists **one** subspace
$E\subseteq F^r$ with
$$
       C_0\subseteq E,\qquad \dim_F E\le2q-c,\qquad
       c_i,c_j\in E
       \ \text{whenever }Pc_i=\alpha(X)Pc_j\ne0,\quad
                                  \alpha(X)\notin F.             \tag{5}
$$
Indeed, extend a constant basis of $C_0$ by as many independent
relations $c_i-\alpha(X)c_j$ of this kind as possible over
$F(X)$. There are at most $q-c$ additions. Let $E$ be the
constant span of $C_0$ and both endpoints of each chosen pair.
Every relation maps to zero modulo $E$ after scalar extension.
Two constant vectors in the quotient cannot differ by a
nonconstant ratio unless both vanish. This proves (5).

In particular if $C_0=0$, more than $W/(3n)$ excess is carried
on a subspace of dimension at most $2q\le124$. If $q=1$, either
the kernel is constant or (4) supplies an actual pair defining
the kernel over $F(X)$. Its primitive polynomial generator
$D(X)$ then takes values on the fixed projective line through
that pair, including at infinity by homogeneity. Thus the
nonlinear image alternative in the [one-direction classification](mca-moving-labels.md#a-single-moving-direction)
is excluded. A nonconstant map *onto* a line can still have
high degree.

## 4. How large must the line be?

Assume $q=1$, $P$ has at least two rows in the short basis and
$D(X)$ spans the two-dimensional $E$ in (5). Write $e=\deg D$
in a primitive presentation. Then
$$
           1\le e\le s,\qquad
           \sum_{i:\,c_i\in E}(s_i-k)>\frac{e}{3n}W.             \tag{6}
$$
In fact a row of $P$ restricting nontrivially to $E$ exists by
nullity one. Its two components in a basis of $E$ are polynomial
multiples of the relatively prime pair $(-D_2,D_1)$. This gives
$e\le s$.

Use the [removal of the right sides](mca-moving-labels.md#4-removing-the-right-sides-without-increasing-the-degree)
to subtract a global codeword vector. Its proof uses the spanning
property, two short rows and (3), all available at this maximum.
At an ordinary site $w(x)=D(x)u(x)$. At an exceptional site
$w(x)$ and $D(x)$ are independent. For a label outside $E$ the
vector $B_i+c_i\beta_i$ is $D g_i$ for a **polynomial** $g_i$
of degree below $k-e$. Indeed a constant functional killing $E$
but nonzero on $c_i$ proves $\beta_i$ polynomial of degree below
$k$, and primitivity gives the assertion about $g_i$. Every hit
requires
$$
                    w(x)-D(x)g_i(x)\in F c_i .                  \tag{7}
$$
At ordinary hits this says $g_i(x)=u(x)$. At exceptional hits
the difference is nonzero, so $P(x)c_i=0$ and $w(x)\notin E$.
There are at most $s$ such hits since $Pc_i\ne0$ over $F(X)$.
At least one is necessary. Otherwise $Dg_i$ explains the entire
vector word on $S_i$.

For each exceptional site with $w(x)\notin E$ draw the projective
line through $[w(x)]$ and $[D(x)]$. It meets $\mathbf P E$ in
exactly $[D(x)]$. Group equal lines, even if they come from
different sites. Remove the labels on $\mathbf P E$ and any
outside label at an intersection of distinct drawn lines. The
second cost involves at most $n^2$ labels. By (7) every remaining
label hits exceptional sites in exactly one group.

On a given line choose representatives $d_C$ for its point in
$\mathbf P E$ and $a_C$ for another point. Write at its sites
and for its remaining labels
$$
    D(x)=\delta_x d_C,\qquad w(x)=b_x a_C+u_x d_C,\qquad
    c_i=a_C+\lambda_i d_C
$$
after rescaling each $c_i$. Both $\delta_x,b_x$ are nonzero.
Equation (7) gives at every exceptional hit
$$
                      g_i(x)=\frac{u_x-\lambda_i b_x}{\delta_x}.
$$
Choose independent translations $t'_i=\lambda_i+\tau_C$ on the
groups, making all labels distinct. Each pair from different
groups forbids one affine hyperplane in the translations and
$M^2<p$. Thus prescribe the two scalar received rows on each
group by the intercept and slope of this expression in $t'_i$.
On ordinary sites take $(u,0)$ and on the unused exceptional
sites take $(0,0)$.

This realizes the old masks in dimension $k-e$. The direction
row is zero at at least $A-s\ge k$ ordinary hits and is nonzero
at an exceptional hit of each survivor. Hence the witnesses
are genuine. Apply (2) with $h=e$, allowing for the intersection
labels, to obtain (6).

There is a second degree constraint. A group has at most $e$
sites since all are in one fiber of the nonconstant degree-$e$
map $[D]$. Thus if an outside label is off all the intersections
and has at most $a_0$ ordinary hits then $e\ge A-a_0$. For instance
$a_0=132\cdot2^{22}-1$ at score $553650580$ would force $e\ge2453$.
That ordinary score bound is an additional hypothesis.

## 5. Verification and scope

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaProjectionLoss.lean)
proves the common obstruction for deletions, exact frequencies
of the restoration sets, the averaging bound (1) given the
maximality inequalities, the implication (2) under the score
and population bounds, the field-size comparison and the
allowance for $n^2$ extra deletions. Division by a vanisher,
the application to moving labels, the small-space argument
and the line construction are written proofs.

The reason for keeping the variable $h$ is that a projection at
one point spends only one degree, while forgetting the labels on
a moving line can save its *entire* degree. The cost of doing so
is visible in (6). This does not establish $q=1$, exclude the
constant case or bound the number of rational messages on the
line. In particular the two original rows may be the whole
enlarged space and there may be no short rows.
