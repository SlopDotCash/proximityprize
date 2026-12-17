# What has to break when the sites move?

## A test on the full physical pattern

The [relation degrees](list-relation-degrees.md) depend on the
evaluation sites and on the chosen sets of hits. Which part of a
putative overflow could persist if the sites moved independently?
This question makes sense even in a finite field. Replace each
$x$ by $x+\epsilon v_x$ with $\epsilon^2=0$. Require that every
filling lift, allowing independent changes to its polynomial
coefficients and to the word. The velocities permitted by this
test form a linear subspace.

Fix one chosen $t$-set per message in an over-budget list of
dimension $k$ on $n=2^{30}$ sites. Write $d=t-k$ and use the
notation of the linked proof. For $0\le a\le d$ let $W_a$ be the
space of velocities on $U$ for which **every** filling at dimension
$t-a$ lifts. The original sets are prescribed throughout. The
filling before lifting can have coincidences. Write $c_a$ for the
codimension of $W_a$.

**Theorem.** At the following agreement levels, every such family
would satisfy the bounds below. The third column applies at some
cutoff in $[0,d]$. The last column bounds the number of distinct
messages if the space of template rows at the original cutoff
is closed under differentiation, as defined in Section 2.

| Rate | $t$ | $\max_{0\le a\le d} c_a$ at least | Population under differential closure at most |
|---:|---:|---:|---:|
| $1/2$ | 549453858 | 152834 | 1709 |
| $1/4$ | 278921216 | 69627 | 5685 |
| $1/8$ | 142606336 | 37957 | 12210 |
| $1/16$ | 71303168 | 8793 | 56882 |

There is no assumption about power fibres. High codimension in
the space of all independent velocities is quite compatible with
a configuration on the smooth grid. In particular common scaling
always lifts. This is a necessary condition on any over-budget
pattern, with no assertion that the allowed velocities between
smooth cosets violate it.

## 1. A moment equation at a gap in the degrees

Use the complementary locators $P_i$, vanisher $N$ of $U$,
and the basis of relation rows with degrees $\mu_j$. The active
templates $D_{ji}$ have degrees at most $t-\mu_j$. Fix $a$,
a relation $b=(b_i)$ of degree $s<a$, and a template of degree
index $\mu_j>a$. Put
$$
 B_{bj}=\sum_i b_iP_iD_{ji}' .
$$
If $B_{bj}$ is nonzero, then
$$
 c_a\ge\mu_j-s-1. \tag{1}
$$

Indeed $H D_{ji}$ gives a filling whenever $\deg H<\mu_j-a$.
Write its lift with corrections $g_i$ of degree below $t-a$.
For every $x\in T_i$, a lifted equality gives
$g_i(x)+v_x(HD_{ji})'(x)=\dot w(x)$, with one common word
correction. Multiply by $b_i(x)P_i(x)$ and sum. The unselected
terms have zero locator. The word correction cancels by the
relation. The terms with $H'$ cancel because the template also
agrees on the selected sets. This leaves
$$
 \sum_i b_i(x)P_i(x)g_i(x)=-v_x H(x)B_{bj}(x)
 \qquad (x\in U).
$$
The left side has degree below $u+s-a$. Multiply by each monomial
of degree below $a-s$ and sum with the interpolation weights
$1/N'(x)$. The resulting sum vanishes since the degree is below
$u-1$. Varying $H$ over monomials gives
$$
 \sum_{x\in U}\frac{v_x B_{bj}(x)x^\ell}{N'(x)}=0,\qquad
 0\le\ell<\mu_j-s-1.
$$
The strict inequality $s<a$ is essential here. At $s=a$ there
is no monomial in the first range. Section 3 chooses the cutoff
inside a gap so that both ranges are nonempty. The polynomial
$B_{bj}$ has degree at most $u+s-\mu_j-1$, so if nonzero it
is nonzero at at least $\mu_j-s+1$ of the sites. Vandermonde
independence proves (1) for $s<a$.


## 2. If differentiation preserves the span

Put $r=\#\{j:\mu_j>a\}$. Let $E$ be the rational row span of
the all-ones row and the $r$ active template rows $D_j$. Its
dimension is $r+1$ by (1) of the
[relation theorem](list-relation-degrees.md#1-a-fixed-family-at-all-degrees).
All rows are annihilated by the short basis rows multiplied
entrywise by $P_i$. Those short rows are rationally independent
and there are $m-1-r$ of them, so this describes $E$ exactly.
If $B_{bj}=0$ identically for every short basis row and active
template, this same annihilator description puts $D_j'$ in $E$.
By the product rule differentiation then preserves $E$.

We prove that under differential closure, any family still
separable at cutoff $a$ has
$$
 m\le1+r\frac{u-t}{a+1}. \tag{2}
$$
Write $F$ for the matrix of the $r+1$ rows defining $E$. Then
$F'=JF$ for some rational matrix $J$. Differentiating any
maximal minor multiplies it by $\operatorname{tr}J$ by expansion
in the rows. Thus all maximal-minor ratios have derivative zero.
The minors have degree at most $rt<p$ since $r\le R$ and
$n^2<p$. A rational function with zero derivative and numerator
and denominator degrees below $p$ is constant. Indeed after
cancelling common factors each of the two polynomials divides
its own derivative and hence has zero derivative.

Choose an invertible submatrix of columns including column 1,
which consists of a 1 above zeros. By Cramer's rule every column
is a constant linear combination of the chosen ones. The template
columns therefore have the form $G(X)b_i$ with a polynomial
$r$-by-$r$ matrix $G$ nonsingular over $K(X)$ and distinct
constant points $b_i\in K^r$. Distinctness follows from pair
separability. Every entry of $G$ has degree at most $t-a-1$.

For completeness let $C=(u-t)/(a+1)$. We prove by induction
that every subfamily whose points span affine dimension $s$ has
size $v\le1+Cs$. This is immediate for $s=0$. For positive $s$
restrict $G$ to the $s$-dimensional direction space and choose a
generically invertible minor of size $s$. At each site $x$ let
$s_x$ be the affine dimension of the points of the subfamily
selecting $x$, zero for empty sets. Their images under $G(x)$
coincide since all templates agree there. The determinant thus
vanishes to order at least $s_x$, by putting $s_x$ independent
kernel vectors first in the column basis at $x$. Its degree
implies
$$
 \sum_x s_x\le s(t-a-1).
$$
Let $l$ count sites with $s_x=s$. At these charge all $v$
members. Elsewhere induction bounds the number selecting $x$ by
$1+Cs_x$. Counting incidences gives
$$
 v(t-l)\le u-l+Cs(t-a-1-l)
           \le (1+Cs)(t-l),
$$
where the last step uses $Cs(a+1)=s(u-t)\ge u-t$.
Since $l\le t-a-1$, division proves the claim. This also handles
the exceptional sites where the full minor vanishes. Taking
$s\le r$ proves (2).

## 3. A gap forces many independent conditions

At every cutoff $a\le d$ the selected sets admit distinct messages
since the original filling is still allowed. The list size is
larger than $1+n^2$, making (2) impossible. Thus at every cutoff
some short basis row and some active template have nonzero
$B_{bj}$.

Mark $0,d$ and all distinct relation degrees strictly between them.
Let $L$ be the largest gap between consecutive marks. We use $d$
as a virtual top endpoint. There is at least one degree greater
than $d$ by separation, so this virtual endpoint can be charged
to an actual degree. Moving down from $d$ by steps of at most $L$
gives
$$
 n-t\ge R=\sum_j\mu_j\ge\sum_{i\ge0}(d-iL)_+ .
$$
The [integer replay](../../../scripts/probes/probe_list_moving_sites.py)
shows that at the proposed lower bound on codimension in each row
of the table, substituting that integer for $L$ already makes the
last sum exceed $n-t$. Thus $L$ is at least one greater.

Write $s_0,s_0+L$ for the ends of such a gap and take
$a=s_0+1$. In particular $L\ge2$. Every short row has degree
$s\le s_0<a$ and every active template has $\mu_j\ge s_0+L$.
The nonzero polynomial from Section 2 now satisfies the strict
cutoff condition in Section 1. Consequently $c_a\ge L-1$, as
claimed. The other column follows from (2) at $a=d$ by using
$r\le\lfloor(n-t)/(d+1)\rfloor$.

## Scope

When $U$ is the full normalized smooth domain,
$1/N'(x)=x/n$. The constraints are consecutive multiplicative
moments of a common velocity multiplied by one polynomial.
The remaining issue is whether the specific cyclic configuration
can meet these exceptional conditions together with the required
population. The codimension is for lifting every filling, possibly
at a larger message dimension than the original one. It is not
a lower bound on the number of independent conditions to lift just
one specified word.

Run `python3 scripts/probes/probe_list_moving_sites.py` for the
four numerical comparisons. This proof is written mathematics,
without a Lean formalization.
