# When the product changes at exceptional labels

## Which information replaces the product?

In the [auxiliary word proof](list-auxiliary-product.md) all
33-sets have the same product. A single change in the auxiliary
word can destroy this property. There is still an exact relation
between the product and an evaluation of the locator. A second
change makes the relation a sum of two terms. It looks as though
we have lost a whole equation.

Instead of trying to solve that equation, hold 29 of the clean
labels still and ask which pairs can supply the last two clean
labels. Two different equations can determine a missing evaluation.
If all equations are proportional, the pair products themselves
satisfy a quadratic. The point of this alternative is that both
outcomes cost little. We can afford even the first two completions
of every core for free.

## 1. Two consequences

Use $B=154095187621958656428822154526901524485$, $h=2^{22}$ and
the same prime and degree conventions as in the
[physical theorem](list-auxiliary-product.md#1-a-physical-list-bound).
On $m$ labels $S\subseteq\mu_{256}$ let $v$ be a scalar word
which differs on $d$ labels from
$$
             P(y)+\lambda(y^{32}-c/y),\qquad
       \deg P\le31,\quad \lambda\ne0,\quad c\in\mu_{256}.
$$
A selected set $T$ is a 33-subset of $S$ on which $v$ interpolates
in degree at most 31. No constancy of $\prod T$ is assumed.

* **Physical messages.** Take $m=256$ and $d\le5$. Fix arbitrary
  words $W_0,W$ on the physical sites, of any positive width.
  Count distinct messages with at least $34h$ hits on $W$ and all
  33 fibres of some selected $T$ complete on $W_0$. Their number
  is strictly below $0.986748B$. The auxiliary word $v$ need
  have no other connection with either word.
* **Scalar predictions.** Take $m=254$ and $d\le9$. The number
  of distinct degree-at-most-31 messages with at least 33 hits
  on $v$ and a prediction from a set of size $h$ at a fixed
  missing label is less than $0.943507B$. More generally allow
  up to $2^{30}$ ordered pairs of an external label and an
  accepted value, asking for at least one accepted prediction.
  The bound is then $0.962581B$. These claims use only
  $256\mid p-1$ and the lower bound on the prime.

A scalar [palette](list-structure.md#5-the-remaining-mathematical-question)
overflow on 254 labels must therefore differ from **every** such
Laurent formula at ten or more sites. This result does not limit
the number of sites at which a general word can differ.

## 2. The interpolation equation

Choose one $T$ per message. Different chosen sets meet in at most
31 labels, by uniqueness of interpolation at 32 labels for scalar
messages or on 32 full fibres for physical messages. This holds
even if $v$ would interpolate to the same scalar polynomial on
several sets in the physical case. We shall only use the stated
intersection property and the vanishing of a linear check on $v$.

Subtract $P$ and divide by $\lambda$. Write the normalized word
as $y^{32}-c/y+\delta_y$. The nonzero $\delta_y$ specify the
defect set $D$ of size $d$, and $n=m-d$ labels are clean. Define
$L_T(Z)=\prod_{a\in T}(Z-a)$ and $\pi_T=\prod_{a\in T}a$.
The vanishing of the top coefficient of interpolation on $T$
is exactly
$$
            1-\frac{c}{\pi_T}
            +\sum_{a\in T\cap D}\frac{\delta_a}{L'_T(a)}=0 .
                                                               \tag{1}
$$
The sign follows by evaluating the partial fractions of $1/L_T$
at zero, since $L_T(0)=-\pi_T$.

If $T$ is clean, (1) fixes the product. If $T$ contains exactly
one defect $a$, fixing the product determines the nonzero value
$L_{T\setminus\{a\}}(a)$. For $j=32,33$ let $U_j$ be the bounds
for $j$-sets of prescribed product and prescribed nonzero locator
value in the [uniform anchor theorem](list-uniform-anchor.md#theorem).
Rotation allows the query at any label off the selected set.
Thus at most $256dU_{32}$ rows use just one defect.

We also use
$$
            U_{29}=\frac{\binom{255}3}{\binom{226}3}U_{32}.
$$
Indeed each 29-set with prescribed product and nonzero value can
be padded by any three other labels avoiding the query. There
are 226 eligible labels. For each fixed padding the 32-set has
prescribed product and value, and determines the original 29-set.

## 3. Two defects give a family of lines

Fix exactly two defect labels $a,b$. For a row meeting $D$
in precisely this pair, remove two clean labels $Q=\{x,y\}$.
The other 29 clean labels form $I$. Write
$$
 \begin{aligned}
 t&=xy,& r&=L_Q(a)/L_Q(b), & u&=c/(ab\pi_I),\\
 U&=-\frac{\delta_a}{(a-b)L_I(a)},&
 V&=-\frac{\delta_b}{(b-a)L_I(b)}.
 \end{aligned}
$$
Multiplying (1) by $L_Q(a)$ gives a line in the two unknowns,
$$
                       U+rV=(1-u/t)L_Q(a).                  \tag{2}
$$
The right side and the slope parameter $r$ are known from $Q$
and the product of $I$. Two different parameters determine $U$
and hence $L_I(a)$, since $\delta_a\ne0$. Over all $I$ the
number of ordered pairs of completions with different parameters
is therefore at most
$$
                         256\binom n2^2 U_{29}.               \tag{3}
$$
This counts the core product just once per ordered pair of
completions. With $I$ and $Q$ specified there is only one row.

### Why repeated slopes are cheap

Ignore completions with $t=ab$. For any fixed $I,r$, put
$q=L_Q(b)$. Cancelling the pair sum $x+y$ gives
$$
                    (a-br)q=(a-b)(t-ab).                    \tag{4}
$$
Thus $a-br\ne0$. By (2), $(t-u)q=t(U/r+V)$. Eliminating $q$
gives the monic quadratic
$$
        (t-u)(t-ab)=t\frac{a-br}{a-b}(U/r+V).                 \tag{5}
$$
For each root $t$, the sum $x+y$ is uniquely determined by
$L_Q(a)=rL_Q(b)$ since $a-br\ne0$. So at most two unordered
pairs have a given parameter. This argument does not require a
classification of pencils of pairs on the grid.

Let $d_I$ count the retained completions and $e_I$ their ordered
pairs of different slopes. Then
$$
               d_I^2\le 2d_I+e_I,\qquad 3d_I\le6+e_I.
$$
The second inequality is automatic through two completions,
and otherwise follows from $d_I(d_I-2)\ge3(d_I-2)$.
Of the $\binom{31}2=465$ deletions in each row, at most 15 have
product $ab$ because pairs of this product are disjoint. Thus
the number of rows using exactly $a,b$ is at most
$$
     M_2(n)=\frac{6\binom n{29}+256\binom n2^2 U_{29}}{1350}. \tag{6}
$$

## 4. The remaining counts

For $j\ge3$ defect hits, keep the exact $j$-subset of $D$ fixed.
Omit one of the $33-j$ clean sites in each row. Each resulting
32-set occurs at most once. Hence the total number of rows
using any defect is at most
$$
 R(m,d)=256dU_{32}+\binom d2 M_2(m-d)
       +\sum_{j=3}^d\binom dj\frac{\binom{m-d}{32-j}}{33-j}. \tag{7}
$$

For physical messages apply the auxiliary coordinate bound only
to the clean rows. Use 256 data labels for $d=0$, 255 for $d=1$
and pad the clean label set to 254 otherwise. The following upper
bounds are in millionths of $B$ and rounded outwards.

| $d$ | Rows using a defect | Clean rows | Total |
|---:|---:|---:|---:|
| 0 | 0 | 986748 | 986748 |
| 1 | 1 | 866356 | 866357 |
| 2 | 4316 | 761037 | 765353 |
| 3 | 34351 | 761037 | 795388 |
| 4 | 104083 | 761037 | 865120 |
| 5 | 221714 | 761037 | 982751 |

For the scalar word the clean rows already have prescribed
messages. After the same normalization as in §2 their predictions
at $z$ equal $(z^{33}-c-L_T(z))/z$. Each permitted prediction
therefore pays for at most $U_{33}$ rows. For $0\le d\le9$,
$R(254,d)<0.943432B$. Adding $hU_{33}$ or $256hU_{33}$
proves the claimed bounds.

At ten defects on 254 labels, the price (7) alone exceeds
$1.22B$. This is a failure of the estimate. In particular a
counterexample has not been constructed at ten defects.
The step losing most information is the use of only 32-site
uniqueness as soon as a row contains three defects.
The [three-label calculation](list-three-defects.md) keeps the
corresponding projective information and reaches eight changes
in the physical statement and thirteen in the scalar one.

## Verification

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListTwoDefects.lean)
checks (4), elimination to (5), the quadratic root and pair sum
arguments, the two-line comparison and the two counting steps
leading to (6). The interpolation and use of the anchor and
auxiliary estimates are written. The
[verifier](../../../scripts/probes/probe_list_two_defects.py)
recomputes the arithmetic with exact fractions. Over $\mathbb F_{97}$
it checks the analogue with degree below six by enumerating all
seven-label sets using the two specified defects on $\mu_{16}$,
then comparing the line and quadratic identities with direct
interpolation. That example tests the argument only.
