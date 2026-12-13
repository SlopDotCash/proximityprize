# A primary and one cofactor support at 723,060,000 agreements

Take any injective length-$2^{30}$ grid over a prime field
$p\ge P_{\rm BLS}$, dimension $k=2^{29}$, any positive interleaving
width and any fixed centre. If more than $\lfloor p/2^{128}\rfloor$
words have at least $A=723060000$ agreements, then **one irreducible
fourth-order factor** carries at least
$$
             152841937653632352266919298844010139475
$$
remaining regular trajectories. The following 31 degree triples
are the only ones left by this calculation. Each excess bound holds
on **every** choice of $A$ hits of each remaining word.

| Last degree $q$ | Weight $w$ | Total degree $d$ | Excess at least | Gap at most |
|---:|---:|---:|---:|---:|
| 1 | 8 | 17–20 | 173448245 | 12740848 |
| 1 | 9 | 11–16 | 171757868 | 14431225 |
| 1 | 10 | 8–10 | 180697650 | 5491443 |
| 2 | 8 | 12–20 | 160793497 | 25395596 |
| 2 | 9 | 7–15 | 172528083 | 13661010 |

The gap is from $\gamma=A-D+4=186189093$ where $D=k-1$.
It suffices in each case to cover the remaining words by proper
sections of aggregate degree and weight at most **$(260000000,156000000)$**
and at most $n^2$ exceptions. This note proves the reduction and the
allowance. A full safety proof needs the terminal comparisons.

Use [scalar packing](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
and $K=F(X)$ with the resulting coefficient field $F$. Write
$n=2^{30}$ and $B=154095187621958656428822154526901524485$
for the minimum budget. Use Hasse jets $j_4 f$.
For a polynomial representative let $\Delta$ give $X$ weight one and
$Y_i$ weight $D-i$. Use primitive representatives of irreducibles
over $K$. On the monomial with exponents $\beta$, write $t=\sum\beta_i$,
$x=t-\beta_0$, $w=\sum i\beta_i$ and $\mu=3t+2x$. The corresponding
polynomial gradings take separate maxima. They add on products.

## Multiplicity forty and the first contact cut

Use these supports, where $m$ is the free order and the four remaining
entries cap $w,t,\beta_4,\mu$.

| Row | $m$ | $W$ | $v$ | $c$ | $C$ |
|---|---:|---:|---:|---:|---:|
| Primary | 2539 | 1879 | 3399 | 342 | 11958 |
| W | 240000 | 176511 | 322023 | 33030 | 1131402 |

For the primary, the monomial count, total degree sum, weight sum
and [triangular rank](triangular-contact.md#formula) are
$$
 (Z,P,U,R)=(56018360386781,115337249611128632,
 82803474260075166,37792579331206020).
$$
Set $\ell=40$, $a=\lfloor39\gamma/6\rfloor$,
$L=mA-39\gamma+a=1829798194477$ and
$C_*=DP-U+nR=102500687252911402174529066$.
By [Hermite trajectory rank](hermite-trajectory-rank.md) there are
at least $Z-\lfloor C_*/L\rfloor=878479599$ independent equations
of discounted degree below $L$ with multiplicity at least 40 on
the listed jets. The support is closed under divisors, the relevant
degrees and orders are below $p$, and $Dv<1+\lfloor C_* /(Z-1)\rfloor<L$.

Take **all** equations on the primary support with that cutoff and
list multiplicity, allowing equations without free contact. Let $G_0$
be the squarefree product of common irreducible factors involving $Y_4$
of minimum exponent at least 40. The [degree-layer estimate](hermite-layers.md#the-resulting-estimate)
on this family gives the following lower bounds on rank modulo a
proposed fortieth power. Each shift $(d,w,q)$ includes the grade
shift $\max(3d,5\lceil w/4\rceil)$.

| Lower shift | Last layer | Rank at least |
|---|---:|---:|
| $(69,4,1)$ | 49 | 62564139 |
| $(8,32,1)$ | 58 | 78180172 |

For $G_0$ this rank would be zero. Thus $d(G_0)\le68$,
$w_0=w(G_0)\le31$ and $q(G_0)\le7$ by $4q\le w\le4d$.

For each factor $H$ use the primary again, now with free order $m$
and cutoff $mA$. As in [critical products](critical-product.md),
maximize $\tau_H=(mA-\Delta(Q))/\operatorname{ord}_H Q$ over these
nonzero free-contact equations, taking infinity for zero denominator.
Write a maximizer $Q_H=H^u B_H$ and cut by
$$
              (G_0/H)\partial_{Y_4}^{[u]}Q_H .
$$
The Hasse partial modulo $H$ equals $(H_{Y_4})^u B_H$.
This section is proper since the last degree is below $p$ and
$H\nmid B_H$. For $u=0$ the equation vanishes on all listed words
by root counting. Otherwise the section removes intersections with
other factors, singular trajectories and cofactor zeros. Every
remaining word on $H$ has $H_{Y_4}(j_4 f)\ne0$ and
$$
 \gamma\ge E_I(H)=\sum_{a\in I}g_a(H)-\Delta(H)\ge\tau_H
$$
for every $A$-hit set $I$, using the free orders of the cited note.

For either row let $Z_i$ count the support after subtracting $i$ times
the four shifts. Set $S=mAZ-C_*$ using that row's counts. By the
[simultaneous threshold bound](critical-product.md#individual-and-simultaneous-thresholds),
$S/\sum_{i\ge1}Z_i$ bounds $\tau_H$ below for an individual factor.
For a product of distinct factors critical for that row the ratio
cannot exceed $\gamma$. On the primary these tests give

| Shift | Ceiling of ratio |
|---|---:|
| $(1,4,1)$ | 64249861 |
| $(3,12,2)$ | 191176351 |
| $(4,12,1)$ | 192375898 |
| $(34,4,1)$ | 190945332 |

Thus [saturated contact](saturated-contact.md) gives independent
Taylor tail differentials on the remaining regular words. The
characteristic exceeds $k+3$ and $\Delta(H)+4$, since a critical
factor divides a free equation below $mA$. The last three tests
leave the product of remaining factors with $d\le33,w\le11,q\le2$.
Indeed at weight at least twelve, last degree one forces degree at
least four by $w\le3d+q$, and larger last degree requires $d\ge3$.

## Population through the W cut

Use the [reduced threefold count](eliminant-population.md#counting-a-reduced-threefold)
with its $J,\Phi,\phi,V_i$ and the updated constants
$$
 \beta=kn/A,\qquad K_2=1+2\beta+4\beta^2,\qquad
 L_3=k+80,\qquad Q_3=\tfrac83L_3^3 .
$$
For $w_0=0,4,\ldots,31$ put $X_0=3399$, $y=1879-40w_0$,
$V=\lfloor2X_0/40\rfloor=169$, $T=\lfloor2y/40\rfloor$.
Dividing by the actual common powers preserves multiplicity off
$G_0=0$ and leaves caps $(X_0,y)$. Use the
[outside count](eliminant-population.md#outside-the-common-product)
$$
 V_4(X_0,y)K_2+J(V,T)+T M_y(Q_3+K_2).
$$
Here $M_y$ maximizes
$\Phi(\max(i,j+1),j+1;i,j;u,b)/(2(40-r)j)$ with
$(u,b)=2(X_0-ri,y-rj)+\min(r,40-r)(i-1,j-4)$.
Use $0\le r<40$, $4\le j\le T$, $rj\le y$, and the two endpoints
of $\lceil j/4\rceil\le i\le V$ with $ri\le X_0$, by piecewise
affine convexity. The denominator uses the generic length of the
squared cofactor section only on components where the order condition
holds generically. The complementary proper partial cut fits since
$80X_0K_2\le Q_3$. Compression applies with $y\ge4\ell$,
$\ell^3\le54(\ell-3)^2$ and $V\ge T+1$. The non-invariant cost fits
by $(2X_0+2V\cdot2X_0)\beta^2<k^3$.

For $w_0>0$ add the leading coefficient and first contact cut charge
$J(68,w_0)+\phi(68,w_0;3467,1879+w_0)(Q_3+K_2)$.
The maximum after 110344 endpoint checks is
$619213078314511204338576896418187443$ rounded up, attained at zero.
If $G_0=1$ this covers the list.

For each remaining factor repeat the critical definition on row W
alone and remove its maximizing cofactor zeros. The factor is already
regular on the population being counted. A noncritical factor loses
all these words. As in [the active product accounting](active-products.md#population-accounting),
the proper second equations can differ among factors. Enlarge their
pair uniformly, then sum the actual first pairs by linearity with
common filtration $(33,12)$. This costs at most
$$
 \phi(33,11;322023,176511)Q_3=634036890011792957564278786473197568 .
$$
Thus the total discarded ceiling is
$C_{\rm out}=1253249968326304161902855682891385011$.
Multiplying by $2\ell$ to undo any length discounts still gives less
than $B2^{128}\le p$. The displayed levels fit below $k-2600$.
An overflow leaves at least $B+1-C_{\rm out}$ distinct words,
each on exactly one remaining factor.

## Which factors can remain?

Row W has $S=252501203111469723248705397784348394$.
Use [the height refinement](active-products.md#one-definition-and-three-tests).
For fixed last degree $q$ and lower bounds $d,w$, use the grade shift
$$
 \max(3d,5\lceil w/4\rceil,5\lceil(w-q)/3\rceil).
$$
Indeed $w\le3x+q$ on a term attaining weight $w$ or higher.
For spacing $\eta$ use slope $h/b$ if
$\Delta(G)+w(G)+\eta\ge hD/b$. This adds the cut
$$
 bt+hi\le\lfloor b(mA+W+\gamma)/D\rfloor
$$
to the shifted counts $Z_i$. For products take $\eta=\gamma$.
Since $\Delta(G)+w(G)\ge dD$ and $3\gamma>D$, slope $d+1/3$
is always available. At each entry in the table the resulting
$S/\sum Z_i$ exceeds $\gamma$, excluding the indicated degree and
all larger degrees at that fixed weight and last degree.

| $q$ | $w=4$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 31 | 29 | 27 | 24 | 21 | 17 | 11 | 4 |
| 2 | — | — | — | — | 21 | 16 | 11 | 3 |

Weight eleven is impossible by $w\le3d+q$.
The same tests with the grade shift increased to one above each
displayed cap give the following optional restrictions. Otherwise
one may use $\mu\le\min(5d,3d+2w)$.

| $(q,w)$ | Degrees in order | Corresponding upper grades |
|---|---|---|
| $(1,8)$ | 20, 19 | 69, 71 |
| $(1,9)$ | 16, 15, 14 | 53, 58, 59 |
| $(1,10)$ | 10, 9 | 36, 41 |
| $(2,8)$ | 20, 19 | 65, 69 |
| $(2,9)$ | 15, 14 | 56, 58 |

A split product consists of two last-linear factors of individual
weight at most six. Use the [isolated graph charges](isolated-low.md#surviving-factors)
on each factor, with its own four independent tail differentials.
The maximum sum over degree and weight partitions respecting the
product caps, including $C_{\rm out}$, is at most
$18246484249002290926478400052883754531<B$.
Thus an overflow requires a single irreducible factor.

For a last-linear factor use the same graph charges at weights four
through six. Use [paired base points](sixteen-base.md) through the
following pairs of upper degree and weight, respectively
$(30,7),(16,8),(10,9),(7,10)$. Each proof works with a degree cap,
so covers every smaller degree at that weight. The largest paired
ceiling is $143393933640286001336343377998452291923$, also covering
the lower weights. For a quadratic of weight nine use the isolated
graph through degree six. The largest of all these isolated or split
alternatives including $C_{\rm out}$ is
$148776792709561925400948291084758939763<B$.

## Regular proper sections

On a remaining irreducible factor a proper section means a nonzero
jet polynomial over $K$ coprime to that factor. By the
[regular differential cut](eliminant-population.md#the-proper-section-by-the-eliminant)
the charge for sections of aggregate pair $(u,z)$ is at most
$\phi(d',w;u,z)Q_3$ with $d'\ge\max(d,w+1)$. Use the small first
factor for the Taylor recurrence, and sum by linearity in the second
pair. This applies also to sections involving $Y_4$ by properness.
For $(u,z)=(260000000,156000000)$ the section levels fit below
$k-2600$. The total ceilings below include $C_{\rm out}$ and $n^2$
extra words. All are below $B$, so the graph degree times $L_3^3$
also fits below the characteristic.

| $(d',w)$ | Total ceiling |
|---|---:|
| $(20,8)$ | 138126151598851247111361932953258231987 |
| $(16,9)$ | 149981496008157934311665934687231565321 |
| $(11,10)$ | 132748778374886309693094329753485787543 |

In particular, for a quadratic $H$ there must exist a remaining
trajectory off $H_{Y_4Y_4}=0$. Otherwise this one proper section would
suffice. This is an alternative, so no part of the section allowance
is consumed in the branch with a witness. By the
[mixed partial estimate](active-products.md#mixed-partials-and-the-active-product)
that trajectory forces
$$
 \Delta(H)\ge10(D-4)+4E_I(H)\ge10(D-4)+4\tau_H ,
$$
where $\tau_H$ now uses row W. Thus for **individual** spacing
$\eta=\tau_H$ any lower bound $a\le\tau_H$ permits slope
$h/b$ whenever $hD/b\le10(D-4)+w+5a$.

## Quadratics and the excess bounds

At weights eight, nine and ten the initial ratios on W with degree
$\lceil(w-2)/3\rceil$ and $q=2$ give ceilings
$137628274,155231309,171119551$. For weight ten this permits slope
11 by the preceding inequality. Repeating the ratio test gives
ceiling $186716712>\gamma$, a contradiction.

At weight eight let $M$ be the ordinate degree in $Y_0$ of
$[Y_4^2]H$, which only uses $X,Y_0$. If $M\le9$ then
[the frequency argument](split-covariance-half.md#setup-and-first-comparisons)
bounds the number of words with excess above $\Gamma+8=132679554$
by $n^2$. Here $\delta=A-D$ and
$\Gamma=2\delta-n/2+\lfloor\sqrt{n^2-4n\delta+4}/2\rfloor$.
The checks include $n^2-14\ge n\delta$ and
$0<2(3A-4D+8)\le\Gamma+8$. The eight accounts for discounted degree
in the leading coefficient. Every remaining word exceeds this
allowance and there are more than $n^2$ of them. Hence $M\ge10$,
$d\ge M+2$ and $\mu\ge3M+10\ge40$.

Finally take each minimum degree in the opening table, including
the grade lower bound 40 in the weight-eight quadratic case.
Use individual spacing on W. The initial ratio $a$ satisfies $4a>D$,
so $\Delta(H)+w+\tau_H\ge dD+a$ allows slope $d+1/4$. Keep the
larger rational lower bound. For quadratics try the further slopes
$11,34/3,23/2,35/3$ in order, using each only if certified by the
current bound via the mixed partial inequality. The resulting
ceilings give the opening excesses by integrality. They hold for
every degree in each row by monotonicity. For a quadratic with tabulated excess lower bound $e$ the witness also gives $\Delta(H)\ge10(D-4)+4e$.

Run the [exact verifier](../../../scripts/probes/fourth_order_lists/primary_w_half.py)
with assertions enabled. It uses local parameters throughout, checks
the ranks and shifted sums at two specializations, and replays the
paired base volumes and population calculations.

    python3 -B scripts/probes/fourth_order_lists/primary_w_half.py
