# Shorter challenges for the complete ListFold test

At the larger [weighted list radii](deep-weighted-stages.md), two
replies per input row suffice with about half the pre-response randomness
of the earlier [projected ListFold test](deep-listfold.md). Three replies
require still fewer field draws. The new ingredient is a power sum of
several evaluations of the **same** message. Different powers force
different leading variables when a whole space of messages vanishes.

The grid is the subgroup of order $N=2^{30}$ in the BLS scalar field
$\mathbb F_q$. The last message has 32 coefficients. All rows include
every binary fold and have total soundness error at most $2^{-128}$
against a top oracle outside the stated constrained radius. We keep two
running claims and the same terminal query counts.

| Rate | Top errors | Folds | Chained queries | Previous draws, two replies | New draws, two | Previous draws, three | New draws, three |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1/2 | 363,809,575 | 24 | 215 | 992 | 507 | 480 | 177 |
| 1/4 | 617,298,668 | 23 | 104 | 1,001 | 505 | 469 | 177 |
| 1/8 | 779,951,703 | 22 | 69 | 1,062 | 569 | 458 | 174 |
| 1/16 | 883,356,610 | 21 | 52 | 1,047 | 532 | 435 | 171 |

Draws here are independent uniform base-field elements before the
responses, summed across the chain. Each new fold also uses **three**
fresh field draws afterwards, one for the fold and two for batching.
[Query bits are separate](deep-fold-queries.md). For example, at half rate the three-reply
test uses 249 field draws in all and 215 query indices. Each fold sends
three affine responses and two degree-at-most-two sumcheck polynomials.

| Rate | Draws with four replies | Five | Six | Variable replies, pre-response | Variable replies, all field draws |
|---|---:|---:|---:|---:|---:|
| 1/2 | 172 | 150 | 144 | 116 | 188 |
| 1/4 | 168 | 145 | 138 | 114 | 183 |
| 1/8 | 160 | 140 | 132 | 110 | 176 |
| 1/16 | 152 | 135 | 126 | 106 | 169 |

The variable plan uses a single extension point of degree four to six
per layer. Its sum of affine-response counts equals its pre-response
draw count. The two-reply plans use the previous normalized projection
in 1, 1, 1 and 2 layers respectively. The others use only power sums.
The schedule is public and fixed before any interaction.

These are written interactive-oracle bounds for a modification of
[ListFold, Algorithm 4.1](https://arxiv.org/pdf/2612.20259#page=18).
They assume complete oracles and independent verifier coins. The
ordinary prize tests do not enforce these extra openings. No claim
about Fiat–Shamir, commitment security, prover time or transcript bytes
follows from counting field draws.

## A map with a simultaneous fibre bound

Let $K=\mathbb F_{q^b}$ with $2\le b\le6$. At a layer with lower
dimension $k$, choose $j\le k$ points $x_1,\ldots,x_j$ independently
and uniformly in $K$. Use all $b$ coordinates of the following linear map,
which costs $bj$ base-field draws.

$$
 \Phi(f)=\sum_{i=1}^j x_i^{j+1-i}f(x_i),\qquad \deg f<k.
$$

For the multilinear message use the coefficient order of the previous
[projected test](deep-listfold.md#projected-replies-with-two-running-claims).
Evaluation at $x$ means the multilinear evaluation at
$(x,x^2,x^4,\ldots)$. Use the same powers and sum on the extension
equality kernels in that test, taking the $b$ base coordinates as
weights. Equivalently each kernel at $u$ is the corresponding coordinate
of
$$
 \sum_i x_i^{j+1-i}\prod_t((1-u_t)(1-x_i^{2^t})+u_t x_i^{2^t}).
$$
Boolean interpolation gives the required inner products. Reversing
the order of the independent points gives the probe's convention.

For every fixed $r$-dimensional message space, $1\le r\le j$, and any
assigned outputs on a basis, the probability of equality is at most
$$
 p_r=(k/q^b)^r.
$$
Condition on the first $j-r$ points and absorb them into the targets.
Row-reduce the basis and the targets together. The resulting monic
polynomials have distinct degrees $d_1<\cdots<d_r<k$. With
$e_i=r+1-i$, the system has one equation for each $t$,
$$
 \sum_{i=1}^r X_i^{e_i} f_t(X_i)=y_t.
$$
Choose positive rational variable weights $w_i$, starting with $w_1=1$.
For $i<r$, take $w_{i+1}/w_i$ strictly between the two numbers
$$
 \frac{d_{i+1}+e_i}{d_{i+1}+e_{i+1}}
 \quad\text{and}\quad
 \frac{d_i+e_i}{d_i+e_{i+1}} .
$$
Such weights exist since $(d+e_i)/(d+e_{i+1})$ strictly decreases
in $d$. Clear denominators. At degree $d_t$ the consecutive scores
$w_i(d_t+e_i)$ strictly increase up to $i=t$ and strictly decrease
afterwards. All other monomials have lower weight too. The pure term
$X_t^{d_t+e_t}$ therefore reduces on the fibre to strictly lighter
monomials.

Repeated substitution expresses every monomial on the fibre in terms
of those whose exponents are smaller than $d_i+e_i$ in every coordinate.
These monomials span all functions on a finite set of distinct solutions.
Indeed one can isolate a point by multiplying one separating affine
coordinate per other point and normalizing. Thus the fibre size is at most
$\prod_i(d_i+e_i)\le k^r$, since $d_i\le k-1-r+i$. This proves the
bound after division by $|K|^r$. For $j=1$ use the one-dimensional
bound for any larger space as well.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/DeepPowerSums.lean)
checks the existence of positive integral weights, separation, the
decreasing-weight induction and the $k^r$ bound for arbitrary targets
given the monic equations with strictly increasing degrees. The Lean
choice of each ratio uses the ratio of sums of the two numerators
and the two denominators, which is also strictly between the endpoints.
Basis reduction and the use of the count in the protocol remain written.

## Two batching coordinates from one extension element

Let the fold scalar be $z$. Use the two running claims of the earlier
[projected test](deep-listfold.md#projected-replies-with-two-running-claims),
including their sumcheck messages. Replace the two shifted coefficient
vectors by the two coordinates of the powers
$\gamma,\gamma^2,\ldots,\gamma^b$ for a fresh uniform
$\gamma\in\mathbb F_{q^2}$. Use them on both the submitted responses
at $z$ and their corresponding weights. This preserves completeness.

For a fixed lower candidate with a nonzero vector of opening errors
$(a_1,\ldots,a_b)$, satisfying both updated claims requires
$\sum_i a_i\gamma^i=c$ for a fixed extension element $c$. At least
one **positive** degree coefficient is nonzero. There are at most $b$
roots, including the possibility $\gamma=0$. Conditioning on $z$ and
the earlier transcript is legitimate since the list of the actual fold
is fixed before sampling $\gamma$. The union cost is $bL/q^2$.

## One error budget for the chain

Let $u$ and $v$ denote the upper and lower layers. Use lower parameters
$n,k,A,L$ and upper parameters $n_u=2n,k_u=2k,A_u,L_u$. With
$h=N/n$ the lower hit requirement is $A=n-\lfloor e/h\rfloor$.
Use the [same spoiled indices](deep-listfold.md#exact-lifting-through-the-chain).
The full hit set, response equations and linear combination must lift
for a **single** candidate. Define
$$
 D_j=n\left(\frac{n-k+1}{A-k+1}\right)^{j-1},\qquad
 C=\left(\frac{n_u-k_u+1}{A_u-k_u+1}\right)^2.
$$
The [flat moment](deep-flat-moments.md#the-moment) bounds the probability
of a bad fold, averaged over the seed and the later independent $z$, by
$D_j/q+L p_j^{1/(j+2)}$. This applies to adaptive replies since the
moment simultaneously bounds all replies for each seed. For the
upper-list bucket $M$ the [triple argument](deep-listfold.md#two-different-uses-of-the-higher-moments)
gives $\mathbb E[(M-C)_+^3]\le L_u^3 p_2$.
Consequently $\mathbb E[M]\le C+L_u p_2^{1/3}$, with $p_2=p_1$
if the power sum has just one point. With normalized projections use
$p_r=q^{-br}+(k-1)q^{-s}$ for $r=j,2$ as before.

If a compatible upper witness is close it must violate a previous
claim. The sumcheck polynomial for that claim has at most two accidental
roots. Take a union over its bucket **before** testing $z$.
Together with the batching cost, a transition costs at most
$$
 \frac{D_j+2C}{q}+L p_j^{1/(j+2)}
 +\frac{2 L_u p_2^{1/3}}q+\frac{b L}{q^2}.
$$
This is an average conditional on an arbitrary prior transcript with
no close candidate. It does not bound the worst conditional error after
the seed has been revealed. Adding the transition costs and
$(1-e/N)^t$ suffices for the complete chain.

### Short layers

Start with the [scaled list caps](deep-listfold.md#reproduction-and-scope).
For $d=k-1$ fix any $s\le d$ sites that agree with a candidate.
After removing these sites, two candidates agreeing on them share
at most $d-s$ hits. Select exactly $A-s$ residual hits per candidate.
Cauchy applied to the site multiplicities bounds the number of candidates
containing the prescribed sites by
$$
 \left\lfloor\frac{(n-s)(A-d)}{(A-s)^2-(n-s)(d-s)}\right\rfloor
$$
whenever the denominator is positive. Each candidate supplies at least
$\binom As$ choices, so multiply by $\binom ns/\binom As$ and round down.
Trying $s\le1023$ improves the caps on 4, 3, 3 and 2 layers respectively.

### Verification

The [probe](../../../scripts/probes/probe_deep_power_sums.py) uses exact
integers, rounding each root term and the combined rational term up to
units of $2^{-184}$. It reserves the query cost first, then minimizes
total seed length in the tested menu by retaining the lowest accumulated
cost at each length after every layer. It tries power sums up to 80
points and the earlier normalized degree menu at two outputs. No
global optimality claim is made. In each case the query term alone
at one fewer query exceeds $2^{-128}$.

The prime-field extensions use $T^b-5$ for degrees two and four,
$T^b-7$ for three and six, and $T^5-T-2$ for five. Their Frobenius
checks and Boolean interpolation are replayed. The small test enumerates
all 27 nonzero subspaces of the three-coefficient message space over
$\mathbb F_3$ and all input tuples over $\mathbb F_9$, checking *all*
fibres, plus 1,084 nonzero batching vectors.

~~~sh
python3 -B scripts/probes/probe_deep_power_sums.py --schedule
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/DeepPowerSums.lean
~~~
