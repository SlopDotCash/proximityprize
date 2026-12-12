# Contact from the full Newton polygon, at arbitrary excess

This refines the retained degree-sixteen linear case of [the half-rate
proof](deep-cubic-half.md). The argument uses every exposed mixed term of
each local coefficient. The same list of root valuations gives the charges
for resultants, discriminants and individual message evaluations.

On any injective grid with the sponsor hypotheses take $n=2^{30}$,
$D=2^{29}-1$, $723000000\le A\le723500000$, and
$\gamma=A-D+4$. Use an order-four jet equation of total jet degree
16, maximum derivative weight 8, last degree 1, discounted degree
$\Delta$, and forward contact $g_a$. Put
$$
 U=35000000,\qquad Q=4555/10000.
$$
A tight message has a fixed set of $A$ hits with contact sum at least
$\Delta+\gamma-U$. Discard at most thirteen exceptional messages.
For every distribution on the remaining tight messages, their hit
probabilities satisfy $\sum_a p_a^2>Qn$. **No bound on the excess**
$e=\Delta+8-16D$ is required.

At $A=723197989$, under the irreducibility and characteristic
hypotheses for the retained regular population, this gives the upper
bound **1603967859350625619060880751827335** including the Light
charge. The former charge including Light was
602753255654021009871739180639129458. Other terminal cases still
limit the overall threshold.

The [quarter-rate construction](newton-quarter.md) also uses exposed
faces of Newton polygons. Here the seven linear cases use the
[half-rate comparison](newton-prices-half.md) without an excess bound.
The [determinant proof](newton-sylvester.md) supplies an alternative
derivation of the local orders.

## Primitive groups

Use the [length inequality and grouping](linear-hit-moment.md#removing-degree-one-groups).
Choose a shortest positive monomial of weight eight and length $r$
with nonzero bivariate coefficient $B$. Discard the message roots
of $B(X,f)$, at most $16-r\le13$. Over an algebraically closed
constant field factor $B=c(X)\prod_i F_i^{\lambda_i}$ by exact
multiplicity, using primitive groups without repeated factors. Put
$d_i=\deg_Y F_i$, $E_i=\deg_{(1,D)}F_i-d_iD$, and
$h=\operatorname{ord}_a c$ at a site. Discard groups of degree
one from the index set below and put $m=\sum_i\lambda_i d_i$.
Such a group contributes its multiplicity to the removed local
charge if it passes through the mark and zero otherwise. Write
$g'$ for the nonnegative part of contact after removing these
charges. In the notation of (2) of the linked proof, with
$E=(16-r-\deg_Y B)D+e-\sum_{d_i=1}\lambda_i E_i$, one has
$$
 \sum_a p_a g'_a\ge(r+m-1)D+A-4-U+E,\qquad
 \sum_a h_a+\sum_i\lambda_i E_i\le E.
$$
Only these two inequalities are needed. They follow by summing
the evaluation degrees of the removed groups and using the weighted
degree of $B$, respectively.

## Local parameters and faces

At a mark translate to $T=X-a,Z=Y-y_a$. Give each group a list
of $d_i$ valuations in $[0,1]$. To construct the list, make a
constant invertible projective change of ordinate simultaneously
for all groups with the mark at zero and all leading coefficients
units at the site. This is possible since each primitive group
specializes to a nonzero form and the constant field is infinite.
In the resulting variable the change to the old translated variable
has form $Z=bZ'/(1+c'Z')$, $b\ne0$. Clearing the denominator
to degree $d_i$ preserves the initial monomial for all positive
ordinate weights whenever unique, up to multiplication by a nonzero
constant. Indeed each term of ordinate degree $j$ acquires only
terms of larger ordinate degree in addition to its scaled copy.

Take the roots over a valued algebraic closure of the Laurent series
field. The leading unit and integral coefficients ensure nonnegative
valuations. Clip valuations at one, including a zero root. For every
distinct valuation $v$ of multiplicity $t_v$, **$t_v v$ is an
integer**. For an interior valuation this follows by taking the
difference of the two parameter exponents at the adjacent exposed
vertices. More explicitly, if $0<\tau<1$ avoids all listed
valuations then the unique minimizer of $u+\tau j$ in a group has
$$
 u_i=\sum_{v<\tau}t_vv,\qquad j_i=N_i(\tau)=\sum_{v>\tau}t_v .
$$
In each linear root factor one term has strictly smaller weight, and
the leading unit has weight zero. The minimizing terms therefore
multiply without cancellation and determine a nonzero coefficient
over the original power series field. The exponents at zero and
one satisfy the integrality claim automatically.

The removed degree-one groups have $u_i=0$ and ordinate degree
one exactly at a marked root, since their clipped valuation is zero
or one. Their contributions cancel from the length inequality for
this exposed term. Consequently for **every** open interval between
the successive points of the combined lists with zero and one added,
$$
 u=\sum_i\lambda_i u_i,\qquad j=\sum_i\lambda_i j_i,\qquad
 g'\le r+h+u+j-L_r(h+u).
$$
Here the right side is nonnegative since $L_r\le r$.
Use the minimum of the right sides over all intervals. Even for
no retained groups the single interval $(0,1)$ applies.

## Charges and dual check

Use at each site the integers
$$
 a_i=\int_0^1 N_i(t)\,dt,\qquad
 C_{ij}=\int_0^1 N_i(t)(N_j(t)-\mathbf1_{i=j})\,dt.
$$
The first is the sum of clipped root valuations. The second sums the
minimum of two clipped valuations over all pairs, excluding equal
indices on the diagonal but counting both orders there. Integrality
also follows by summing over distinct valuations, since the number
of pairs having a given minimum is a multiple of its multiplicity
in a group with that valuation, or a sum of such multiples.

For a hitting message the evaluation order is at least $a_i$ by
the ordinary mixed-order minimum, obtained at weight one by
continuity. Thus $\sum_a p_a a_i\le d_iD+E_i$. The order of each
root difference is at least the minimum of its clipped valuations.
The projective change scales binary resultants and discriminants by
nonzero constants. The root product formulas and the global degree
bounds of [the two-interval proof](tight-quadratics.md#discriminants-on-all-fibres)
therefore give, with $\epsilon=\mathbf1_{i=j}$,
$$
 \sum_a C_{ij}\le d_i(d_j-\epsilon)D+
 (d_j-\epsilon)E_i+(d_i-\epsilon)E_j .
$$
Separability and disjointness hold since the groups are squarefree,
pairwise coprime and of ordinate degree below the characteristic.

[The verifier](../../../scripts/probes/fourth_order_lists/newton_half.py)
enumerates the possible lists exactly, using multiples of
$1/\operatorname{lcm}(1,\ldots,13)$. It checks 121811 states for
233 length and partition choices. For $M=10^8$ and all
$0\le p\le1$ it verifies
$$
 c+sp+qp^2+\sum_{i\le j} z_{ij}C_{ij}+p\sum_i b_i a_i
       +Mh-Mpg'\ge0
$$
at the maximum allowed $g'$ by testing endpoints and any interior
minimum. Beyond $h=r$ the ceiling increases by one per step and
the expression increases by $M(1-p)$. All prices except $s$
are nonnegative. The total coefficient charged to each $E_i$ is
at most $M\lambda_i$. If $\sum p_a^2\le Qn$, summing over sites
cancels $ME$ and forces
$$
 M((r+m-1)D+A-U-4)\le cn+sA+qQn+
 D\Big(\sum_{i\le j}z_{ij}d_i(d_j-\epsilon)+\sum_i b_i d_i\Big).
$$
The left side exceeds the right at both endpoints of the agreement
interval and hence everywhere on it. The minimum difference divided
by $M$ rounds down to **1643049**, at length three and parts
$(3,3,3,3)$. The check uses only integers and no optimization oracle.

## Regular population

Use [the two full comparisons](deep-cubic-half.md#comparisons-and-charges)
directly, with no high-excess case. Assume $G$ primitive, irreducible
over the function field and $\Delta+4<p$ for characteristic $p$.
At $A=723197989$ use
$(m,W,v,c,C)=(3200,2343,4310,434,15097)$ and grade at least 48.
Non-tight words with contact above $\Delta+4$ use allowance
$\gamma-U$, while remaining tight words use $\gamma$ and variance
$Q-(A/n)^2$. Take the original Light support at allowance four for
words with low contact. [The comparison replay](../../../scripts/probes/fourth_order_lists/newton_retained.py)
gives normalized floors 299251, 66337 and 2204859 in that order.
The [proper high-contact bound](linear-hit-moment.md#population-from-a-proper-high-contact-cut)
charges thirteen exceptions plus twice the population at the reduced
caps, totaling 752347673601139655353947285952903. The Light
charge is 851620185749485963706933465874432.

## Formal boundary

[TraceForward](../../../ArkLib/Research/ProximityGap/Frontier/TraceForward.lean)
represents the full jet by its bivariate coefficients. Contact means
the vanishing below the prescribed order of the explicit binomial
sums for the raw output coefficients. For input key $f$, output key
$k$, output zeroth exponent $d$ and parameter order $q$, the input
ordinate exponent is $d+\ell(k)-\ell(f)$ and the required parameter
exponent is $q+w(f)-d-\ell(k)-w(k)$. The four upper choices are
recovered starting at slot four. An integral inverse identity on the
52 keys groups these sums into the [translated blocks](trace-bands.md),
so the shortest top key satisfies the length table.

[TraceMessageCharge](../../../ArkLib/Research/ProximityGap/Frontier/TraceMessageCharge.lean)
uses that table to charge each hit
$\min_{0\le u\le8}\max(u,g+L_r(u)-r)$. Every translated mixed term
has total degree at least this charge. Thus evaluation at a hitting
message gives that much parameter divisibility, and any list exceeding
the weighted degree budget consists of at most $\deg_Y B$ roots.
This direct message theorem does not need factorization. The Newton
polygon estimates, numerical duals and population comparison above
remain written arguments.
