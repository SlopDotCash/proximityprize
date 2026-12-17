# Counting list members by differentiating products

## What should survive a change of agreement threshold?

An interpolant with a single extra agreement can be counted many
times if we mark its hits in every possible way. There is a different
way to keep that redundancy. Give such a message a value and all its
first derivatives. Two extra agreements give all derivatives through
order two. Raising the required agreement count by one then takes
away precisely the last homogeneous layer at **every** message.

One might expect to need the message locations before forming these
spaces. Instead they arise as quotients by products of the given
site equations. In these quotients the common kernel of differentiation
retains one scalar for each message. Including one extra derivative
counts only the messages that disappear when we raise the threshold.

Products of linear forms are classical objects. Relevant backgrounds
are [Holtz and Ron on zonotopal algebra](https://arxiv.org/abs/0708.2632),
[Anzis, Garrousian and Tohăneanu on code arrangements](https://arxiv.org/abs/1604.01311)
and [Burity, Tohăneanu and Xie on resolutions of product ideals](https://arxiv.org/abs/2004.07430).
The argument below proves the specific interpolation statement directly
over the alphabet, including positive characteristic. The feature of
interest for the list problem is using the *maps between consecutive
degrees* to forget the multiplicities. I do not claim priority for it.

## 1. The formula

Take any $n$ distinct sites, a scalar word $w$, $1\le k\le t\le n$,
and a field $K$ of characteristic zero or greater than $n$. Write
$$
 R=K[Z,Y_0,\ldots,Y_{k-1}],\quad
 L_x=w(x)Z-\sum_{j<k}x^j Y_j,\qquad D=n-t+1 .
$$
Use the space $S_i\subseteq R_i$ spanned by products of the forms
$L_x$ at $i$ distinct sites. In particular $S_0=K$.
Put $Q_i=R_i/S_i$. The product rule makes each partial derivative
a well-defined map $Q_i\to Q_{i-1}$.
For the number of messages with at least $t$ hits at $w$ one has
$$
 \boxed{L_w(t)=\dim\ker
    \left(Q_D\xrightarrow{(\partial_{Y_j})_{j<k}} Q_{D-1}^{\,k}\right).}
 \tag{1}
$$
Including $\partial_Z$ in the map gives **$L_w(t)-L_w(t+1)$**,
the number with exactly $t$ hits. Here $L_w(n+1)=0$.
An unrestricted upper bound at a given radius is therefore equivalent
to a uniform kernel bound on these product spaces. The dimensions
of the ambient spaces make direct computation at $n=2^{30}$
impractical. This is a written exact test, with no improved
production error count.

At positive interleaving width, replace the alphabet by the rational
function field in one variable per coordinate, and project every
received symbol by the linear form with those variables as coefficients.
Any scalar candidate with at least $k$ hits is obtained by interpolation
at $k$ of them. Its coefficients are therefore the same linear
combinations of the separately interpolated coefficients. An additional
hit is exactly a joint hit by independence of the variables. This gives
a bijection, so both formulas apply at every positive width.
For just the budget decision in the prize range, even the original
prime field works. On any $B+1$ witnesses a uniform linear functional
changes a miss into a hit with probability at most $1/p$ per test.
The union bound for any change is $(B+1)(n-t)/p<1$. Exact preservation keeps
all the messages distinct. See also the
[general scalar reduction](scalar-projection-list.md).

## 2. Why the product space is exactly the kernel of the jet tests

For each $f$ with $h_f\ge t$ hits put $j_f=h_f-t$. Let
$J_j=K[\epsilon_0,\ldots,\epsilon_{k-1}]/(\epsilon_0,\ldots,\epsilon_{k-1})^{j+1}$
for $j\ge0$ and $J_{-1}=0$. Here $f$ also denotes its coefficient
vector. The map
$$
      Q_D\longrightarrow\bigoplus_{f:h_f\ge t} J_{j_f},
       \qquad P\longmapsto(P(1,f+\epsilon))_f                  \tag{2}
$$
is an isomorphism. This part needs no characteristic assumption.

Every product in $S_D$ contains at least $D-(n-h_f)=j_f+1$
factors vanishing at $f$, proving that (2) is well-defined.
For surjectivity use the product $G_f$ of the site equations
at the errors of $f$. It is a unit in the local truncated ring
at $f$. At another $g$ at least $h_g-k+1$ factors vanish, since
$f,g$ share at most $k-1$ hits. This suffices to kill the entire
required jet at $g$. Multiply $G_f$ by a polynomial representing
the desired jet divided by that unit, of degree at most $j_f$.
The total affine degree is at most $D-1$. Homogenize with $Z$.
This also proves surjectivity from $R_{D-1}$, even before using
the last degree of freedom.

For the reverse inequality let $b_D=\dim Q_D$. Delete one
site $a$. Multiplication by $L_a$ embeds the degree-$(D-1)$
product space on the other sites into $S_D$. Modulo $L_a$ the
image of $S_D$ is exactly the degree-$D$ product space of the
restricted forms. These restricted forms are again site equations
in dimension $k-1$. Indeed write the variable polynomial as
$$
             f(X)=w(a)Z+(X-a)g(X)
$$
and divide each other equation at $x$ by $x-a$. The new received
symbol is $(w(x)-w(a))/(x-a)$. Dimensions of the corresponding
ambient polynomial spaces add by the same multiplication and
restriction. Thus
$$
          b_D\le b_{D-1}^{\rm deleted}+b_D^{\rm restricted}.
$$
The thresholds on the right are $t$ and $t-1$ respectively.
Messages missing $a$ contribute in the first problem only.
A message hitting $a$ with excess $j$ contributes
$$
          \binom{k+j-1}{k}+\binom{k+j-1}{k-1}=\binom{k+j}k
$$
across the two problems, with zero first term for $j=0$.
For $D=0$ both sides of (2) vanish. At $k=0$ there is just
the zero message and the degree-$D$ quotient in the single
variable $Z$ has dimension one exactly when fewer than $D$ site
forms are nonzero. This includes threshold zero if it arises.
Induction therefore gives $b_D\le\sum_f\binom{k+j_f}k$, proving
(2) by surjectivity. The argument works even for a received word
that is already a codeword.

## 3. Forgetting multiplicity

At degree $D-1$ the same description has summands $J_{j_f-1}$.
On (2) the maps $\partial_{Y_i}$ act from each jet to the next
shorter jet by ordinary differentiation in $\epsilon_i$.
The joint kernel consists exactly of the constants on each
summand. Indeed a nonconstant monomial has a positive exponent
at most $n$, and differentiation in that variable cannot cancel
with the derivative of any different monomial. This proves (1).

On this kernel the remaining derivative $\partial_Z$ acts by
multiplication by $D$ followed by dropping the summands with
$j_f=0$. This follows from Euler's homogeneous identity evaluated
at $Z=1$. Since $D$ is nonzero in the field, precisely the
exact-$t$ messages remain in the joint kernel.

One can also count without a derivative matrix. Taking $b_i=0$
for $i<0$, the formula
$$
        L_w(t)=\sum_{j=0}^k(-1)^j\binom kj b_{D-j}
$$
follows by taking $k$ backward differences of the truncated
binomial sequence for each message. The derivative formulation
has no cancellation of large integers.

### The two counting methods agree on a common space

On the kernel in (1) we have a copy of the algebra of functions on
the list. Multiplication on $Q_D$ is intrinsic after dehomogenization.
Indeed $R_{D-1}\to Q_D$, $P\mapsto[ZP]$, is surjective by §2.
The domain here matters. In general multiplication by $Z$ does
not descend from $Q_{D-1}$ to $Q_D$. For $w=0$ the products in
these two degrees span the forms in the $Y$ variables alone by
the omitted-site argument in §4. Then $Y_0^{D-1}$ represents zero
in $Q_{D-1}$ but $ZY_0^{D-1}$ survives in $Q_D$.

Choose any lift of a class through the map from $R_{D-1}$. Multiplying that lift by
$L_x$ gives a well-defined operator on $Q_D$, since in (2) this
is just multiplication by $L_x(1,f+\epsilon)$ independently of
the lift. On each summand this multiplication is invertible at
a miss and nilpotent at a hit. Its $D$th power has image equal
to the sum of the miss summands and kernel equal to the sum of
the hit summands. The projection onto the former along the latter
therefore preserves the kernel of (1). Denote this projection by
$P_x$. The projections commute.

For any error test $U$, the product $\prod_{x\in U}P_x$ selects
exactly the messages missing $U$. Its rank on the kernel in (1)
is their unweighted number. On $Q_D$ itself the weight of each
such message is $\binom{k+j_f}k$. To obtain the precise weight
in the [moment identity](list-error-moments.md#2-converting-the-tally-into-moments),
one can instead use its ranks on the exact-hit kernels at all
thresholds $h\ge t$, multiplied by $\binom ht$ and summed.
The same operators thus distinguish multiplicities due to extra
agreements from multiplicities due to different messages.

Over any field, products of at most 128 of the projections,
applied to $[Z^D]$, span a space of dimension greater than $B$
if and only if the list has more than $B$ members, when
$B<2^{128}$. For the nontrivial direction take $B+1$ distinct
error patterns. Their evaluation columns on squarefree Boolean
monomials of degree through 128 are independent. Indeed a nonzero
relation annihilating the moments through order $s$ would require
at least $2^{s+1}$ terms. At $s=0$ it requires two, then split
on a distinguishing site as in the signed proof there. The
product vectors are exactly the corresponding evaluations in (2).
At the four proposed cuts over the prize fields, the
[distance argument](list-error-moments.md#what-the-distance-between-messages-adds)
reduces 128 to 127 projections.

## 4. One symmetric polynomial removes the extra multiplicities

The differential picture suggests a second way of keeping one
dimension per message. Define the ideal $I=(S_D)$ and put
$$
   G=\sum_{|A|=D-1}\prod_{x\in A} L_x
     =-\frac1t\partial_{Y_0}
          \left(\sum_{|A|=D}\prod_{x\in A}L_x\right).
$$
Each term of the shorter sum occurs $n-D+1=t$ times in the
derivative, with sign $-1$.

**Claim.** At every degree $r\ge1$,
$$
        (I:G)_r=\{F\in R_r:F(1,f)=0
                  \text{ for every } f\text{ with } h_f\ge t\}.
        \tag{3}
$$
In particular the rank of multiplication by $G$ from $R_r$ to
$(R/I)_{D+r-1}$ is the degree-$r$ Hilbert function of the
*distinct* messages.

First, the jet description (2) continues to hold for $R/I$
in all degrees at least $D$, with the **same** jets. To check this,
reduce modulo $Z$. The products on any $D+k-1\le n$ sites span
the degree-$D$ piece in $k$ variables. There are exactly
$\binom{D+k-1}{k-1}$ such products. For each product evaluate
at the coefficient vector of the monic vanisher of the $k-1$
omitted sites. Precisely that product is nonzero. Thus the
products are independent and their number is the dimension.
It follows that multiplication by $Z$ from degree $i-1$ onto
degree $i$ of $R/I$ is surjective for $i\ge D$. For $i>D$ this
cannot decrease dimension since the jet evaluations still
surject by homogenization, and all elements of $I$ kill those jets.

At $f$ all terms of $G$ vanish to order at least $j_f$.
The coefficient of $\epsilon_0^{j_f}$ in its Taylor expansion is
$$
      (-1)^{j_f}\binom{h_f}{j_f}
           \prod_{x:\ f(x)\ne w(x)} L_x(1,f)\ne0.
$$
Indeed such a term must use every miss and exactly $j_f$ hits,
and the constant coefficient of the message enters every site
equation with the same sign. The characteristic condition prevents
cancellation. Therefore $G$ has only its top homogeneous part
left in each truncated jet, and it is nonzero there.
Multiplication by $F$ scales that part by $F(1,f)$. This proves (3).

### A finite degree for the budget test

Use $B=\lfloor p/2^{128}\rfloor$, $p<2^{256}$. Take $t$ and
$m$ from the [four-rate table](list-error-moments.md#4-even-the-multiplicities-can-be-erased).
Then
$$
  L_w(t)>B
   \quad\Longleftrightarrow\quad
  \dim R_m/(I:G)_m>B.                                     \tag{4}
$$
In fact choose any at most $B+1$ messages. For each one the
[private subset argument](list-error-moments.md#4-even-the-multiplicities-can-be-erased)
gives at most $m$ of its misses containing at least one hit of
every other chosen message. The corresponding product of $L_x$'s,
padded to degree $m$ with $Z$, is nonzero at just the designated
message among those chosen. Thus the evaluations on the chosen
messages are independent. The converse follows from (3).

For example, at eighth rate $m=9804$. The reduction limits the
degree of the *input* to the multiplication map. Its target still
has degree $931135488+9804$. Replacing the target by an
unconstrained polynomial space would lose the ideal that enforces
compatibility among the sites.

## 5. Verification and the remaining obstruction

The [finite check](../../../scripts/probes/probe_list_product_gradients.py)
computes the actual spans of products and both derivative maps,
then independently interpolates the messages. It compares the
multiplication ranks of (3) at degrees one and two with the
evaluation ranks on those distinct messages. The comparisons
include every threshold $k\le t\le n$, all $7^4$ words up to
translation by a line at $n=6,k=2$ over $\mathbb F_7$, and 42
words at $n=8,k=3$ over $\mathbb F_{17}$ on a multiplicative
subgroup. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListErrorMoments.lean)
proves the private subset assertion and the four integer cuts.
The jet isomorphism, the two kernel formulas and the ideal argument
are written proofs.

The [erased-site theorem](list-erased-syndrome.md) supplies
one way of reconstructing the input arrangement up to the affine
changes that preserve lists. It also gives a warning. Even a
maximum-degree syndrome can have far too many list members just
below the proposed agreement threshold. A proof based on (1)
must show why **the dimension of the joint kernel** drops to the
budget after one change of degree, uniformly over the word.
Recovering the underlying arrangement does not show this.
