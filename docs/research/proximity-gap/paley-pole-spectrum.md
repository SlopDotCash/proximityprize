# What two independent poles remove from a product comparison

Let $\chi$ be the quadratic character of the odd prime field,
extended by zero. Suppose $X,Y$ are **arbitrary disjoint**
$n$-sets, $m=\lceil p^\beta\rceil$, $n\ge m p^\eta$ for
fixed $\eta>0$. Fix an integer $d\ge2$, $0<\beta<1/(4d)$
and $0<\xi<1/2$. Put
$$
                k=\lfloor\log_2(n/m)\rfloor .
$$
For large $p$ we will select $m$-sets $U\subset X,V\subset Y$
and $k$ distinct poles $t_i$ avoiding $U\cup V$.
The same law will have the exact joint inclusion probabilities
of independent uniform subsets through order $d$ per side
and all the simultaneous admissibility and sign conditions
in the [selection theorem](paley-sign-cells.md).

For $x\in U,y\in V$ put
$$
 D_{ij}(x,y)=\frac{y-x}{(x-t_i)(y-t_j)},\qquad
 F_{ij}(\psi)=\mathbb E_{x,y}\psi(D_{ij}(x,y)),\qquad
 \mu_*=\mathbb E_{x,y}\chi(x-y).
$$
Thus $D_{ii}$ is an ordinary difference after inversion.
When $i\ne j$ we have a translated product
$$
        (t_j-t_i)D_{ij}
        =1-\frac{x-t_j}{x-t_i}\frac{y-t_i}{y-t_j}.
$$
We prescribe row signs $+1$ and column signs $\chi(-1)$
at all poles. Hence $\chi(D_{ij})=\chi(x-y)$ in either case.

## The comparison theorem

There are a fixed even $r$ and a constant $\delta>0$
depending only on the fixed parameters such that every
outcome has the following properties. Let $P_{ij}$ be the
product of $r$ independent uniform edges evaluated at $D_{ij}$
and take all comparisons with independent draws.
The probabilities in (1) and (2) condition on the selected outcome.

* For $i\ne j$, uniformly for $z\in\mathbb F_p^\times$,
  $$
         (p-1)\Pr(P_{ij}=z)=1+\chi(z)\mu_*^r+O(p^{-\delta}).         \tag{1}
  $$
* For $i\ne j$ and every $g\in\mathrm{PGL}_2(\mathbb F_p)$,
  $$
   (p-1)\Pr(P_{ii}=g(P_{jj}))=
   \begin{cases}
    1+\chi(c)\mu_*^{2r}+O(p^{-\delta}),& g(z)=cz\text{ or }c/z,\\
    1+O(p^{-1/2+\xi}),&\text{otherwise}.
   \end{cases}                                                      \tag{2}
  $$
  A pole or zero of $g$ in the second line never matches a
  nonzero finite value.

For $n\ge p^{1/5+\gamma}$ with fixed $\gamma>0$, we may
also require (1) for $i=j$ and allow $i=j$ in (2), adjusting
$r,\delta$ depending on $\gamma$. This last step uses the
[scaling convolution estimate](paley-scaling-convolution.md).
The two distinct pole statements do not need that incidence
input.

The exact inclusion law gives $\mathbb E\mu_*=\mu$ where
$\mu$ is the original signed mean, so some outcome preserves
or increases $|\mu|$ in its original orientation. In fact the
proof permits $|\mu_*-\mu|\ll p^{-\delta}$ on every outcome.

The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPoleSpectrum.lean)
checks the finite fourth-trace budget under the rectangle
identity, the field identities for differences and two poles,
and Fourier comparison for independent products. The
selection, moment bounds and asymptotic estimates are written.

## Keeping exact marginals

We use two details of the [sign-cell proof](paley-sign-cells.md#a-positive-score-above-both-expected-sizes).

1. We may exclude any additional event of probability
   $O(p^{-\nu})$ for fixed $\nu>0$ **uniformly after
   prescribing any $2d$ or fewer complete binary sign words**.
   As in that proof, record a pole at a label as a failed
   sign at that label. No conditioning word prescribes a raw zero.
   Indeed (7) of that proof bounds the separating score's
   absolute expectation on the event by a power saving,
   using the decomposition into conditioned atoms. Add
   the event to (9) and choose the positive window constant
   $a$ sufficiently small in (12).
2. Start with size-$n_0$ parents, $n_0=2^k m$, within $X,Y$.
   Use uniform independent sampling for the inclusion claim,
   or the modified law below to preserve the original mean as well.
   Since $n_0>n/2$, the size ratio hypothesis still holds
   with $\eta/2$. The fair-sign reference size on each side
   is $m$. The actual unconditioned expectation is
   $m(1-1/p)^k$ because a pole at a label excludes it.
   The proof uses
   exactly $k$ poles. We can require that the actual sizes
   lie in $[m,m+m^{2/3}]$ before thinning. The lower bound
   comes from the positive window. For the upper bound,
   conditional on boundedly many words, the individual
   inclusion probabilities for all other labels and the
   two-label probabilities are $2^{-k}$ and $2^{-2k}$ up
   to relative error $O_d(k/\sqrt p)$ by (3) of that proof.
   Thus the expected squared deviation from $m$ is
   $O_d(m+k m^2/\sqrt p)$ and the additional upper-tail
   rejection has power-small probability.

All estimates to follow concern the two eligible sets before
thinning. We will require properties inherited by **every**
thinning to size $m$. This is important for exactness, since
the separating score can be arbitrarily close to zero.
Composition with the initial parent restriction then
gives exactly the requested marginals by cancellation of the
intermediate falling factorials.

The mean of the eligible character sum divided by $m^2$
differs from the size-$n_0$ parent mean by a power-small
amount except on an event of power-small probability. Expand
the mean square of the difference, using the same word
comparison through four labels. Terms sharing a label cost
$O_d(1/m)$, and the relative comparison error costs
$O_d(k/\sqrt p)$. Terms touching the boundedly many fixed
labels cost $O_d(1/m)$ as well. The norm change on
thinning costs only $O(m^{-1/3})$.

For the last assertion about the original $\mu$, in the
initial step use a law with the same joint marginals as
uniform $n_0$-subsets through order $d$, excluding outcomes
whose bias differs from $\mu$ by more than $n_0^{-1/4}$.
Under the uniform law these have probability at most
$2\exp(-c\sqrt{n_0})$, by exposing the sampled labels and
using the transposition coupling, which changes one row or
column and hence the mean by at most $2/n_0$.
To justify the exclusion, the space of all scores spanned
by the requested inclusion indicators has dimension
$D=O_d(p^{2d})$ and is invariant under all permutations
within each parent. For an orthonormal basis under the
uniform law the sum of the squared basis values is constant,
hence $D$ by averaging. Thus $\|f\|_\infty\le\sqrt D\|f\|_2$
for every such score. A nonzero centered score has
$\Pr(f>0)\ge1/(2D)$ since
$\|f\|_2^2\le2\|f\|_\infty\mathbb E f_+$.
Therefore no strict separator from the required moments
exists after deleting the exceptional outcomes. This proves
the initial law by finite convex separation.

## The simultaneous spectral estimates

Write $\sum'$ for a sum over all multiplicative characters
except $1,\chi$. We will prove for a sufficiently large
fixed even $r$ that on the final sets
$$
 \begin{aligned}
   \sum_\psi|F_{ii}(\psi)|^r&\ll p^{\xi/2},\\
   \sum_\psi'\left(|F_{ij}(\psi)|^r+
                 |F_{ii}(\psi)F_{jj}(\psi)|^r\right)
                      &\ll p^{-\delta}\qquad(i\ne j).
 \end{aligned}                                                      \tag{3}
$$
All exceptional probabilities in the construction will be
power-small, uniformly conditional on the words at any
bounded number of labels as above. This conditioning precedes all rejections, including
rejection for repeated poles. The pole coordinates remain
independent under this conditioning, each uniform
on a set defined by its own bounded list of sign conditions,
with point masses $O_d(1/p)$.

**The first line.** Fix all poles except $t_i$. The
intermediate eligible sets have sizes between $m$ and $4m$
except on a power-small event by the same variance estimate
with reference size $2m$. On these sets include both remaining
sign masks in the summands but keep the intermediate sizes
in the denominator. Call the resulting coefficients $G_i$.
Write $r=2l$. By multiplicative orthogonality
$\sum_\psi|G_i(\psi)|^{2l}$ is $p-1$ times the normalized
count of pairs of lists of $l$ eligible edges whose inverted
difference products agree. Extend characters by zero on
edges omitted by the masks.

For fixed lists, clearing the denominators gives a
polynomial of degree at most $2l$ in $t_i$. If this is the
zero polynomial the two lists have identical endpoint
multisets on each side, since the linear factors record the
endpoints and the parents are disjoint. The probability of
this coincidence for independent uniform intermediate
lists is $O_l(m^{-2l})$. Otherwise the root count and the
conditional atom bound cost $O_{d,l}(1/p)$. Consequently
$$
                    \mathbb E\sum_\psi |G_i(\psi)|^r
                              \ll_{d,r}1+pm^{-r}.
$$
Take $r\beta>1$ and apply Markov with cutoff $p^{\xi/2}$.

**The second line.** Instead fix all poles except $t_i,t_j$.
Except on a power-small event the intermediate sets $A,B$
have sizes $a,b$ between $2m$ and $8m$. Include both poles'
sign masks on both sides and again divide by $ab$ to obtain
$G_{uv}$, $u,v\in\{i,j\}$. For each $\psi\ne1,\chi$ and
each fixed positive integer $s$ we have
$$
 \begin{aligned}
 \mathbb E |G_{ij}(\psi)|^{2s}&\ll_{d,s}(m^{-s}+p^{-1/2})^2,\\
 \mathbb E |G_{ii}(\psi)G_{jj}(\psi)|^{2s}
                    &\ll_{d,s}(m^{-2s}+p^{-1/2})^2 .
 \end{aligned}                                                      \tag{4}
$$
To see this expand the powers over independent edge lists
and fix the labels. The two pole sums factor. At a singleton
label of the row list in $G_{ij}$, the first pole has local
character $\psi^{\pm1}\chi^e$ with $e=0,1$ upon expanding
all sign indicators, including the conditioning. This is
nontrivial even for a conditioned label. Excluding the
bounded number of exceptional points where a pole equals
a label costs $O_{d,s}(1/p)$. Thus the
[multiplicative Weil estimate, Theorem 5](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf#page=35)
bounds the normalized sum by $O_{d,s}(p^{-1/2})$.
Use the column list at the other pole. A list of $2s$
independent labels has no singleton with probability
$O_s(m^{-s})$ by grouping the occurrences. The two lists
are independent. For the diagonal product use the entire
first block's row and column lists at the first pole, and
the second block's at the second. The other block supplies
only sign masks there. Both lists of a given block have
no singleton with probability $O_s(m^{-2s})$. This proves
(4), even when labels agree across blocks.

The estimate $O(1/p)$ for each character must still be
summed. The normalized fourth trace $T_\psi$ of the matrix
$(\psi(y-x))_{A\times B}$, divided by $a^2b^2$, satisfies
$$
     \sum_\psi T_\psi=(p-1)\frac{a+b-1}{ab}.
$$
Indeed orthogonality requires
$(y-x)(y'-x')=(y'-x)(y-x')$, equivalent to $x=x'$ or
$y=y'$. All masks and denominator characters are bounded
vertex weights, so $|G_{uv}(\psi)|^4\le T_\psi$ by the
operator norm bound. The product also obeys this bound
since each factor has magnitude at most one. Take
$s\beta>1/2$, $r\ge2s+4$ in (4) to obtain
$$
   \mathbb E\sum_\psi'
      (|G_{ij}(\psi)|^r+|G_{ii}(\psi)G_{jj}(\psi)|^r)
                                                        \ll m^{-1}.
$$
Thus Markov gives a power saving off a power-small event.

Changing to the eligible denominators costs bounded factors.
Going to any size-$m$ thinning changes each coefficient and
each product by $O(m^{-1/3})$. For an $r$th power sum, by
the triangle inequality in $\ell^r$ the resulting extra term
in the norm is $O(p^{1/r}m^{-1/3})$. Choose $r\beta>3$.
There are only $O((\log p)^2)$ events to exclude. The first
part of the proof now yields (3) under the exact law.

**A smaller comparison order.** For just the distinct-pole
conclusions it suffices to take $s=\lceil 1/(2\beta)\rceil$
and $r=2s+4$, even if $r\beta\le3$. Indeed equality
$s\beta=1/2$ is allowed in (4). Use Markov at $m^{-1/2}$
for the second line of (3) before thinning. To pass to any
thinning, take the full sums including $1,\chi$. For even
$r$ these are normalized counts of product equalities
by orthogonality. For the mixed term use the product of
one independent edge in each chart as the sampled variable.
None of the unnormalized counts increases on restriction.
The denominator change costs at most $(1+m^{-1/3})^{4r}$.
For the second line, subtract the unchanged principal term
and the quadratic term, which changes by $O_r(m^{-1/3})$.
Thus the second line is $O_r(m^{-1/3})$ after every thinning.
The first line keeps its bound up to a constant factor.
This argument does not require the single-pole enhancement.

## A single pole on larger parents

We now show $\sum_\psi'|F_{ii}(\psi)|^r\ll p^{-\delta}$
under the extra size hypothesis. This time fix $t_i$ first.
On the size-$n_0$ parents impose only its sign conditions,
divide by $n_0^2$ and call the resulting coefficients
$B_\psi$. As before we allow a bounded list of complete
words to be fixed. First suppose $4n_0^2\le p$.
The [operator count](paley-scaling-convolution.md) with
size exponent $1/5+\gamma/2$ (decreasing $\gamma$ first
if necessary) gives a $\sigma>0$ such that at most
$O(p^{1/2-\sigma})$ characters on the original matrix
have normalized operator norm greater than $p^{-\sigma}$.
All the other $|B_\psi|$ obey this bound for every $t_i$.
For the exceptional characters except $1,\chi$ use the
one-block singleton argument from (4), giving
$$
 \mathbb E_{t_i}\sum_\psi'|B_\psi|^r
 \ll p^{1-r\sigma}+p^{1/2-\sigma}(n_0^{-r}+p^{-1/2}).
$$
For sufficiently large fixed $r$ this saves a power.
If $4n_0^2>p$, average over uniform subsets of size
$\lfloor\sqrt p/2\rfloor$ on each side first. Their
coefficients average to $B_\psi$ pointwise, so Jensen
gives the same conclusion. The distribution of $t_i$
retains its bounded list of sign conditions even when
the corresponding labels lie outside the subsample.

Next impose all other pole conditions. Put $q=2^{1-k}$ and
call the resulting coefficients $W_\psi$, now dividing by
$(n_0 q)^2=(2m)^2$. For fixed $t_i$ compare with a model
which independently keeps each remaining unconditioned
label with probability $q$. Labels with fixed words have
their actual prescribed status in both models.
Under the independent model
$$
                   \mathbb E_0|W_\psi-B_\psi|^r\ll_r m^{-r/2}.
$$
Indeed deterministic changes at boundedly many fixed labels
shift the mean by $O_d(1/m)$. Expand the other Bernoulli
variables as their means plus centered terms. Group the
terms in the difference according to which of the two
sides are centered. On each centered side in an $r$th
moment there are at most $r/2$ distinct labels, because
singletons vanish. Each distinct label contributes at
most $O(q)$ and has at most $n_0$ choices. Uncentered
sides cost $O_r(1)$ after normalization. This proves the
bound, also allowing the deterministic masks of $t_i$.

To transfer the small sum excluding $1,\chi$ it
would be wasteful to pay the word comparison error $p$ times.
Instead expand $\sum_\psi |W_\psi|^r$ first. By orthogonality
every coefficient in its expansion in the remaining inclusion
indicators is nonnegative. Thus by the relative comparison
(3) in the [selection proof](paley-sign-cells.md#setup-and-comparison-of-sign-words)
the transfer error is at most
$$
          O_{d,r}(k/\sqrt p)\mathbb E_0\sum_\psi|W_\psi|^r .
$$
The expected sum on the right, averaged also over $t_i$,
is $O_{d,r}(1)$ by the preceding two displays and the two
trivial bounds for $B_1,B_\chi$. For $|W_1|^r$ and
$|W_\chi|^r$ separately, absolute coefficients are bounded
by those of $|W_1|^r$. Their transfer errors therefore also
save a power. Subtract these two terms. We conclude that
$\mathbb E\sum_\psi'|W_\psi|^r$ saves a power, using
$r\beta>3$. Markov, renormalization and thinning as before
give the desired extension.

## Inverting the products

On $\mathbb F_p^\times$ the law of $P_{ij}$ has density
with respect to uniform probability
$$
                   f_{ij}(z)=\sum_\psi F_{ij}(\psi)^r\overline{\psi(z)} .
$$
This immediately proves (1). For $g(z)=cz$ or $c/z$,
the normalized comparison probability is the inner product
of one density with the other transported by $g$. Orthogonality
pairs identical or inverse characters. The error is bounded
by $\sum_\psi'|F_{ii}(\psi)F_{jj}(\psi)|^r$ since opposite
characters have conjugate coefficients. If $i=j$ under the
extra size hypothesis use $|F_{ii}|\le1$ as well.

For every other $g$, average $f_{ii}(gz) f_{jj}(z)$ over
$z\ne0$, omitting the at most two zeros or poles of $g$.
The two principal terms give $1+O(1/p)$. In every other
pair of terms the divisors of $z$ and $gz$ have different
supports, so a nontrivial exponent remains somewhere.
Writing both characters as powers of a primitive character
and reducing the exponents of the finite linear factors
modulo $p-1$ gives a polynomial that is not a $(p-1)$st power. The same multiplicative Weil bound
gives $O(p^{-1/2})$ for the normalized average. The first
line of (3) bounds the total absolute coefficient cost by
$O(p^\xi)$. This proves (2).

## What still needs cancellation

Since $r$ is fixed, proving
$$
                    (p-1)\Pr(P_{ii}=P_{jj})\le1+O(p^{-\delta'})
$$
for some distinct selected poles with $\delta'>0$ would
give a power saving on $|\mu_*|$ by (2). It would suffice
to do this on the selected configurations for arbitrarily
small $\beta>0$, with an exponent allowed to depend on
$\beta$. Arbitrary rectangles reduce to disjoint equal
parents by [sampling](paley-square-cover.md#getting-the-three-maximal-cardinalities).
The estimates for projectivities moving $\{0,\infty\}$
do not bound this identity comparison. On both sides
the surviving quadratic coefficient is exactly the mean
whose size is in question.

### Why fixing the poles first can fail

If a pole $t$ were prescribed before constructing the law,
then exact one-edge marginals and sign preservation would
force $\chi(x-t)\chi(y-t)=\chi(-1)$ on the **whole** parent
rectangle. In fact every edge is retained with positive
probability. Take $t=0$ and include both a square and a
nonsquare on the row side to contradict this condition.
Likewise an admissibility conflict at a prescribed pole
would survive with positive probability under the two-row,
two-column law. The flexibility to select the poles jointly
with the labels is essential.
