# Spacing of triangular orders in the half-rate variance test

The weighted interpolation debit for half-rate supports can use a
quadratic coefficient of **$9/14$ per positive tuple** plus a linear
error. This gives smaller auxiliary supports for two weight-eight
branches at $A=723100000,723130000,723145000$ agreements.
The checks cover the retained linear factor below excess $10^9$ and
the quadratic covariance cases. A global list bound still needs the
other factors, larger excesses and the total population charge.

## A bound on slope changes

Take the [triangular support](triangular-contact.md#formula) with
parameters $(m,W,v,c,C)$ for reference order, derivative weight,
total jet degree, last exponent and grade $3t+2x$, respectively.
For $Y_0^bY_1^iY_2^jY_3^aY_4^r$ put $x=i+j+a+r$, $t=b+x$.
Let $P$ count nonnegative tuples $(i,j,a,r)$ with
$i+2j+3a+4r\le W$ and $r\le c$, and let $Z$ count all monomials
in the support. Define $R(y)=\sum_\lambda(y-\lambda)_+$, counting
one triangular order $\lambda$ for each monomial. This bounds local
rank at each nonnegative integer order.

For a fixed tuple the
[two-preimage argument](stronger-linear-half.md#two-preimages-per-positive-tuple)
gives
$$
 \lambda(b)=\min\{b+\delta_0(b),\,b+3H(b)+\min(H(b),c-r)\},
 \qquad H(b)=\left\lfloor(C-5x-3b)/2\right\rfloor .
$$
Here $\delta_0$ is the largest promotion without the grade cap,
nondecreasing in $b$. The first branch increases by at least one
per step. On the second branch $H(b+2)=H(b)-3$, so the order falls
by **at least seven in two steps**. Split this branch by parity of
$b$. In any real interval of length $u\ge0$ the tuple contributes
at most
$$
 (1+u)+2(1+u/7)=3+9u/7
$$
orders, including possible endpoints. Restriction to those $b$ where
each branch attains the minimum only decreases the count.

Each order contributes a unit jump of the slope. Taking the left
slope at $m$ and integrating the jump bound over intervals from $m$
of length between zero and $|z|$ gives
$$
 R(m+z)\le R(m)+zR'_-(m)+P(9z^2/14+3|z|).                  \tag{1}
$$
This applies in both directions since the slope difference in
absolute value is bounded by the number of orders between the
arguments, including a possible jump at $m$.

## Weighted interpolation

Use the [half-rate setup and width count](stopped-half.md#shared-parameters-and-width-count)
over a prime of size at least the BLS scalar prime, with any injective
grid, $n=2^{30}$, $D=2^{29}-1$, $\gamma=A-D+4$, $\alpha=A/n$.
Pack any positive finite interleaving width as there. On a nonempty
finite population choose one set of $A$ hits per word. Suppose for
every probability distribution on these words the site probabilities
$p_a$ of those hits have variance
$V=\sum_a(p_a-\alpha)^2/n\ge V_0>0$, with $V_0<1/1000$.

Take the [minimum-norm choice](graded-hit-orders.md#choosing-one-order-at-each-site)
of $p$ in the convex hull of the hit indicators. The first variation
toward each indicator gives $\sum_{a\in I}(p_a-\alpha)\ge nV$
for every chosen set $I$. Use
$$
 l=\operatorname{round}(7Z/(9P)),\quad
 z_a=l\sqrt{V_0/V}(p_a-\alpha),\qquad m_a=\lfloor m+z_a\rfloor .
$$
All orders are nonnegative since $lA<mn$. Each chosen hit set receives
total order at least $L=(m-1)A+\lfloor nlV_0\rfloor$. We have
$\sum_a z_a=0$, $\sum_a z_a^2=nl^2V_0$, and Cauchy–Schwarz gives
$\sum_a|z_a|\le nl\sqrt{V_0}<nl/30$. Monotonicity and (1) give
$$
 \sum_a R(m_a)\le nR(m)+Pn(9l^2V_0/14+3l/30).
$$
Consequently in the full quotient comparison use cutoff $L$,
allowance $\gamma$ and signed surplus
$$
 S+(L-mA)Z-Pn(9l^2V_0/14+3l/30),
$$
where $S$ is the ordinary surplus at $m$. The rank debit occurs
once at the start of the telescoping comparison. The width loss
uses the new cutoff. The comparison on a complement with contact
sum below $\Delta+\gamma-U$ uses uniform orders and allowance
$\gamma-U$, where $\Delta$ is the discounted degree of the factor.
Empty populations need no cut.

## Retained linear factor

Take the [retained factor hypotheses](deep-cubic-half.md) with
$(d,w,q)=(16,8,1)$ and $e=\Delta+8-16D<10^9$. Use lower grade
48 throughout and take
$$
 U=13700000,\qquad Q=45408/100000.
$$
A tight word has some $A$ hits with contact sum at least
$\Delta+\gamma-U$. Choose such hits. After discarding at most
13 coefficient roots, every distribution on the remaining tight
words has $\sum p_a^2>Qn$. The verifier checks all 233 partition
duals from the retained factor argument with these parameters,
including the [repeated cubic states](repeated-cubic-half.md#a-local-constraint-on-the-cubic).
Apply the weighted comparison with $V_0=Q-\alpha^2$ to those
words and the uniform comparison to the non-tight words.
Both use one sixteenth of the Linear support in
[the Hermite schedule](hermite-half.md),
$$
 (320000,234300,431090,43450,1509700),\quad
 P=5209216725962606562,\quad l=254856 .
$$
Since the factor is irreducible these cuts are proper on the same
factor. The separate low-contact comparison uses the original
$(1100,796,1483,116,5193)$ with allowance four.

| $A$ | Minimum dual floor | Non-tight | Weighted tight | Low contact |
|---:|---:|---:|---:|---:|
| 723100000 | 3587361 | 2911 | 39293 | 2106870 |
| 723130000 | 7327233 | 32319 | 52763 | 2136870 |
| 723145000 | 7298220 | 47023 | 59498 | 2151870 |

For high contact the two [proper cut charges](linear-hit-moment.md#population-from-a-proper-high-contact-cut)
and 13 exclusions total $75237704433533940488504030896656893$,
below the full Linear charge $601901635468271523908032247173255026$.
The latter may also cover a separate large-excess alternative since
$e$ is fixed for the factor.

## Quadratic covariance

Use the [quadratic setup](split-covariance-half.md#setup-and-first-comparisons)
with $d\le16$, $w=8$, $q=2$ and leading ordinate degree
$10\le M\le14$. For a split product the same two weight-four
charges fit the single allowance. On an irreducible product
choose $U,V_0$ from the following table according to $M$.
Apply the [covariance proof](split-covariance-half.md#covariance-and-comparison)
with its $T$ replaced by $U$ in that band. The verifier checks
the 369 local states, the split cost and the strict inequalities
$a_0,b_0>0$, $a_0^2>V_0(5h)^2/256$, $2a_0b_0>115V_0/4$ there,
where $h$ is the upper endpoint of the band. Thus the tight words
after the same exclusions satisfy the required variance bound.

Both comparisons use one quarter of Adaptive,
$$
 (96000,69216,129408,9216,453024),\quad P=37958161527770201,
 \quad l=76698 .
$$
The lower bounds $(d',\mu')$ on degree and grade come from the
leading coefficient. The last three columns give the non-tight and
weighted floors. All interpolation margins in both tables are
divided by $mZ$ and rounded down.

| $M$ | $(d',\mu')$ | $U$ | $10^5V_0$ | 723100000 | 723130000 | 723145000 |
|---|---|---:|---:|---:|---:|---:|
| 10–11 | (12,40) | 17800000 | 61 | 2534 / 2160 | 31992 / 31605 | 46720 / 46327 |
| 12 | (14,46) | 14000000 | 47 | 15985 / 16348 | 45452 / 45805 | 60185 / 60533 |
| 13 | (15,49) | 11000000 | 38 | 8643 / 14941 | 38114 / 44396 | 52849 / 59127 |
| 14 | (16,52) | 8000000 | 31 | 2489 / 22035 | 31964 / 51504 | 46701 / 66238 |

The two cuts fit the two full Adaptive charges by monotonicity of
the mixed degree in the auxiliary caps. Retain the original reserve
for the excluded roots, singular locus and factor intersections.
The enclosing proof must still verify its characteristic and degree
hypotheses for the initial product, in particular $\Delta+4<p$ for
each irreducible factor, and pay for the remaining populations.

## Replay

Run the [exact verifier](../../../scripts/probes/fourth_order_lists/weighted_curvature.py)
with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/weighted_curvature.py

A successor schedule may call $\,\mathrm{retained}(A)$ for the linear
branch and $\,\mathrm{adaptive}(A)$ for the quadratic branches.
The former returns the full Linear high-contact allowance excluding
low contact. The latter leaves the frequency comparison at $M\le9$
and the deletion at $d\ge17$ to the caller.
