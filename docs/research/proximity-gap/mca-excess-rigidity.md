# Omitting one member of the pencil

The [first uniqueness theorem](mca-unique-pair.md) makes all the
original misses available for changing the pair of received rows.
It uses an exponential price because some of these opportunities
can disappear with the very label they were meant to help.
But the most expensive place to lose a label is also the place
where the entire received pair is closest to a joint explanation.
That same explanation bounds how many opportunities every other
label can waste there.

This gives a simpler principle. **Omit one specialization from
the average.** Choose it using the largest mask at which a label
is lost. On this one member of the pencil, the messages which
might cost too much have to be folds of a single codeword pair.
The remaining calculation is linear, with a unit of strict gain
coming from the difference between dimension and degree.

## 1. Total agreement above the dimension

Let $C$ be a linear code over a finite field $F$ on $n$ sites
in which any $k$ sites determine a codeword. Assume $A>k$.
Use distinct labels $t_i$, a single pair $(u,v)$ and codewords
$f_i$ with full masks
$$
        S_i=\{x:f_i(x)=u(x)+t_i v(x)\},\qquad s_i=|S_i|\ge A .
$$
Require no joint explanation of $(u,v)$ by two codewords on
$S_i$. Put $N=n-k$, $J=A-k$. Suppose $M$ such labels exist and
$$
                            MJ>N n (N+1).
$$

**Theorem.** Maximize
$$
                            W=\sum_i(s_i-k)
$$
over families with at most $M$ labels. One can also restrict
to subsets of the original labels and require that **every
surviving label retain its entire original mask**.
In either case $W\ge MJ$, and at every maximum
$$
  \{(b,c):(b+t_i c)|_{S_i}\in C|_{S_i}\ \text{for all }i\}
                        = C^2\oplus F(u,v).                     \tag{1}
$$
There is no quotient assumption, common zero requirement,
or comparison with safety at $A+1$.

The number $L$ of surviving labels is at least $MJ/N>n(N+1)$.
For the BLS scalar field, $n=2^{30}=2k$,
$M=\lfloor p/2^{128}\rfloor+1$ and either
$A=553650579$ or $553650580$, we get the stronger bound
$$
           L\ge11626764440437983931573923101766351606
                       >0.07545 M.                             \tag{2}
$$
The last estimate uses the Reed–Solomon code and works on
every injective grid. In particular on the BLS predecessor
it suffices to exclude families satisfying (1), (2), $L\le M$
and $W\ge MJ$. This replaces an upper bound on the number of
labels by a bound on their total excess. An increase in score
of one raises the normalized price by just $1/J$.

## 2. The omitted specialization

Suppose $(b,c)$ in the left side of (1) is independent of
$(u,v)$ modulo $C^2$. Use its interpolants $g_i$ on $S_i$ and
the pencil
$$
         (b+a u,c+a v),\qquad g_i+a f_i,\qquad a\in F.
$$
No member is a global codeword pair. Let $U_i(a)$ be its full
mask, $s_i(a)=|U_i(a)|$ and $h_i(a)=s_i(a)-s_i$. At parameter
$a$ discard exactly the labels with joint explanations on the
enlarged masks. Write $D_a$ for the discarded set. By the
[partition of misses](mca-unique-pair.md#3-the-projective-line-argument),
$$
          S_i\subseteq U_i(a),\qquad
          \sum_a h_i(a)=n-s_i,\qquad
          D_a\cap D_b=\varnothing\quad(a\ne b).
$$
Indeed a missed equation is affine in $a$ with nonzero slope.
Two joint explanations on the original mask would give one for
the original pair by subtraction. Maximality now gives
$$
             \sum_i h_i(a)-\sum_{i\in D_a}(s_i(a)-k)\le0.        \tag{3}
$$
All the surviving original masks are still contained in the new
ones. Some label has a miss since two global folded agreements
would explain the original pair. Hence there must be a deletion.

Choose $a_*$ and $l\in D_{a_*}$ making $m=s_l(a_*)$ largest
among all deletions. On $T=U_l(a_*)$ the received rows agree
jointly with a codeword pair $(P,Q)$. We have $m<n$. Omit
$a_*$ in the sum of (3). Write $u_i^*=s_i(a_*)$.

* If label $i$ is lost at $a_*$, its contribution to the remaining
  sum is $n-u_i^*\ge1$. It cannot be lost again.
* If $u_i^*+m<n+k$, its contribution is at least
  $n-u_i^*-(m-k)\ge1$. The first two terms are precisely its
  remaining gains. There is at most one debit, of size at most
  $m-k$.
* Every remaining label is genuine at $a_*$ and hits at least
  $k$ sites of $T$. Its specialized message is therefore
  $P+t_i Q$ globally. Somewhere in $U_i(a_*)$ the received
  pair differs from $(P,Q)$, or the label would be joint there.
  Each such site can serve just one $t_i$. There are at most
  $n$ of these labels, and each contributes at least $-N$.

Thus the left sides of (3) summed over $a\ne a_*$ add to at
least $L-n(N+1)>0$. This proves (1). In particular there is no
need to assume double coverage, puncture the grid, or pay
separately for restoring any sites.

### The population estimate

For the parameters of (2), at most $684 n\,10^{18}$ labels have
$s_i\ge759260000$. Apply
[the finite Johnson-regime MCA bound](../../../ArkLib/Research/ProximityGap/Frontier/CarbonMCAGenConjectureResolution.lean)
`johnson_regime_mca_poly_bound` with $\eta=10^{-6}$ and
$\delta=1-759260000/n$. Its slack condition follows from
$$
  (759260000\cdot10^6-n)^2-(k-1)n\,10^{12}
       =13365873036677024606846976>0.
$$
Multiply the probability bound by $p$ and use $k/n=1/2$.
Thus
$$
       MJ\le W\le L(759260000-k)+684n\,10^{18}k.
$$
The smaller value $J=16779667$ gives (2).

## 3. Consequences of uniqueness

First, **every site is hit at least twice**. Otherwise a
nonzero pair supported there and annihilated by the only
label hitting it, if any, would be compatible. Its two
components are proportional. Neither the original pair nor
a nonzero multiple of it modulo $C^2$ can have dependent rows
modulo $C$. Indeed, if the two rows lie on one line modulo $C$,
some nonzero restriction of that line is necessary on every
mask by genuineness. Then only one challenge can work. A
nonzero word supported at one site cannot be global since
$n-1\ge k$, so (1) gives a contradiction.

For Reed–Solomon, the [common factor argument](mca-unique-pair.md#4-consequences-for-the-message-space)
therefore applies. After subtracting a secant in the label,
the homogeneous gcd is exactly the locator of the common hits.
The [rank and simultaneous projection conclusions](mca-unique-pair.md#6-a-geometric-test-when-the-labels-may-move)
apply with this much larger population, using the maximum over
arbitrary labels for the projections. In particular every
separating projection has the unique-pair property.

## 4. Two sheets and one new zero

Specialize now to $G=\mu_n$ and fix $\gamma(X)=-X$ or
$\gamma(X)=a/X$ with $a\in G$. Call a mask good if it is invariant
and contains every grid fixed point of $\gamma$. Write $D$ for
the number of other masks. Then at the maximum of Section 1
$$
                         D>15\cdot10^{27}.                       \tag{4}
$$
For the half-turn there are no fixed points, so these are all
genuine failures of symmetry. For a reflection, omission of a
fixed point alone can contribute to $D$.

Here is a move that preserves **all** the good labels, including
their names and original agreements. Assume there is at least
one. Shorten at the $f=0$ or $2$ fixed sites. Subtract interpolating
polynomials for the two rows and their folded combination from
the messages, then divide by the fixed-site vanisher $Z_0$.
Nonjointness survives since a joint explanation would lift.
Write $2\ell=k-f$. On the remaining grid take the quotient
$\phi=P/Q=X^2$ or $(X^2+a)/X$, respectively. Each shortened
message has the unique form
$$
             Q^{\ell-1}(h(\phi)+Xj(\phi)),\qquad \deg h,\deg j<\ell.
$$
The right side has degree below $2\ell$, and evaluation on
$\ell$ complete fibers recovers both polynomials, proving the
statement by dimension. Each good label hits at least $\ell+1$
complete fibers.

Apply the same two-coordinate change separately to each received
row on each fiber. On the old hit fibers the fold is now given
componentwise by $h,j$. For each label some component pair
has no joint explanation in degree below $\ell$, since combining
two explanations gives one upstairs. The scalar projections for
which this obstruction disappears form a proper linear subspace
of $F^2$. As $L\le M<p$, choose one scalar projection preserving
all these obstructions simultaneously.

Pick any nonfixed site $x$. Pull back the projected scalar
received rows and messages and multiply by
$$
                       Z_0(X)(X-x)Q(X)^{\ell-1}.
$$
Use zeros at the fixed sites. The messages have degree below $k$.
Each good mask survives and now also contains $x$. A joint
explanation on this enlarged set would vanish at the fixed
sites and at $x$. Dividing by $Z_0(X)(X-x)$ leaves degree at
most $2\ell-2$. On at least $\ell$ intact hit fibers each
resulting polynomial has values $Q^{\ell-1}$ times the same
scalar on the two sheets. In its two-coordinate expansion the
$j$ term thus vanishes identically. The surviving mate of $x$
also enforces the scalar equality on its fiber if that fiber
was hit. This produces a joint scalar explanation on every old
hit fiber, a contradiction.

For each $x$ the gain from the good labels missing $x$ cannot
exceed the lost excess from the $D$ discarded labels. Sum over
$x$. At $T=760000000$ let $H$ count scores at least $T$.
By the [high-score incidence bound](mca-unique-pair.md#5-bounding-the-price-of-high-scores)
we have
$$
 H\le3730522439072523105,\qquad
 (L-D-H)_+(n-T)\le n\bigl(D(T-k)+Hk\bigr).
$$
Together with (2) this implies (4). If we maximize total hits
with **exactly** $M$ labels instead, the same move still
excludes $D=0$, since a miss exists and we can choose it for
$x$. No deletion is needed for that conclusion.

## 5. The full hit locators generate the rational function field

At either maximum, with $K=\overline F$ and
$L_i(X)=\prod_{x\in S_i}(X-x)$, we have
$$
                     K(L_i/L_j:i,j)=K(X).                       \tag{5}
$$
In contrast with the [equal-size argument](mca-three-sheets.md#1-distinguish-shared-sites-from-variable-fibers),
the degrees can vary. The possible extra fiber at infinity
needs to be counted once.

Every site is used, since an unused site can be changed freely to
add a hit. The common sites number $z<k$. Otherwise two messages
on those sites determine an affine line containing every message,
which allows at most $n$ genuine labels by the discrepancy-site
argument of Section 2. Also all masks are distinct since two folds
on the same mask explain both rows there.

If (5) fails, Lüroth's theorem gives a generator $\phi$ of
degree $d>1$, with $d\le n<p$ by any nonconstant ratio. At each
varying site some ratio has order $1$ or $-1$. The site is thus
unramified. Every other finite point of that fiber must be on
the grid, since it has nonzero order for the same ratio. It also
has order of absolute value one and hence is unramified. All
finite points of the fiber have identical membership in every
mask, as is seen by pulling back the orders of all ratios.
Only the fiber through infinity might be incomplete.

Let $b$ count the complete varying fibers away from infinity.
Then
$$
        2^{123}<L\le2^{b+1},\qquad n/2<n-z\le(b+1)d .
$$
Here take $L=M$ in the exact-count case. So $b\ge123$ and
$bd\le n$ gives $d\le n/4$. If a component of
$\phi(X)=\phi(Y)$ has multiplicatively independent coordinates
modulo constants, [equation (3) of the grid estimate](mca-fiber-compression.md#how-much-of-the-grid-can-lie-in-nearly-full-fibers)
gives
$$
            bd\le2n/5+14d<\bigl(4(b+1)/5+14\bigr)d,
$$
forcing $b<74$.

Otherwise the [group case](mca-fiber-compression.md#when-the-curve-has-only-group-components)
gives $d$ deck maps, rotations and inversions. Each preserves
$G$ by the existence of one complete fiber. The rotation group
has order dividing $n$, with index one or two, so the group
contains an involution of the form used in Section 4. The orbit
of infinity lies in $\{0,\infty\}$ and contains no grid point.
Every varying fiber is therefore a free orbit and all grid
fixed points of this involution are common. This gives $D=0$,
a contradiction.

## 6. What has been checked

[The Lean file](../../../ArkLib/Research/ProximityGap/Frontier/McaExcessRigidity.lean)
proves the pencil theorem `unique` under its stated maximality,
interpolation and size hypotheses. It includes the missed-site
partition via the preceding module, uniqueness of a debit, the
exceptional affine line bound and the summation contradiction.
`bls` and `manyExceptions` check the integer implications given
their mass and count inequalities. The passage from the finite
maximum, the applications of the high-score estimates, descent,
lifting and the function-field proof are written mathematics.

The valuation argument uses the locators of the **full** masks
at the maximum. It does not imply (5) for arbitrarily trimmed
masks or for ratios of the messages. A family with primitive
locators and a unique compatible pair is still possible as far
as these arguments show. The unrestricted first failure remains
undetermined.
