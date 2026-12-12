# An obstruction to using more derivatives of one message

Could we turn the [many-pencil argument](mca-label-filtration.md)
into a proof about one pencil by replacing the other messages with
derivatives of the first? There is a quantitative obstruction at every
derivative order. It uses the same idea of counting the cost in
different coordinate systems that motivated the positive result.
This time two choices of coordinate system give lower bounds on the
cost. We can combine them because the distribution of monomials must
be the same for both.

## Precisely which argument fails

Put $n=2^{30}$, $d=2^{29}-1$, $A=132\cdot 2^{22}+2452$. Take a
nonempty collection of $N$ monomials
$$
            Z^c\prod_{i=0}^d U_i^{b_i}
$$
where $Z$ is the challenge and $U_i$ is the Hasse derivative of
index $i$ of a degree-at-most-$d$ message. Require that decreasing
any of the $b_i$ with the other exponents fixed keeps the monomial
in the collection. A standard monomial basis has this property.
There is no restriction on the degree in $Z$ or the maximum jet
order. Write $\mathbb E$ for the uniform mean on this finite collection.

At site $x$ use the formal chart for agreement with
$L_x(Z)=u(x)+Zv(x)$. With local parameter $T$ it is
$$
 U_0=L_x(Z)+TV_0,\qquad U_i=V_{i-1}+TV_i\quad(1\le i\le d),
 \qquad V_d=0 .
$$
Indeed write the message as $L_x(Z)+(X-x)g(X)$ and apply the
Hasse product rule at $X=x+T$. Here the $V_i$ for $i<d$ are formal
indeterminates, independent of $Z$. Let $R_x(\mu)$ be the dimension
over the constant field of the span of the substituted monomials
and all their $T$-multiples modulo $T^\mu$. This is the cost of the
formal contact test, prior to restrictions on the actual padded rows.

**Theorem.** If $N\le 2^{131}$, for every integer $\mu>0$,
$$
 \frac{R_x(\mu)}{\mu N}+
 \frac{\mathbb E\sum_i(d-i)b_i}{n\mu}>\frac An .                 \tag{1}
$$
The same holds replacing $d-i$ by $d-2i$ if all indices are at most
$\lfloor d/2\rfloor$. In particular it holds for the smaller score
$A-1$.

For example, to obtain a contradiction by the averaged determinant
count at contact $\mu$ one needs the total hit charge $\mu AN$
to exceed the sum of the local costs and the global degree charge.
Inequality (1) rules this out even using the exact formal ranks. A
minimal over-budget BLS population has fewer than $2^{127}$ rows,
so every square minor built from it is on the obstructed side of the
bound if its support obeys the closure condition.

This does **not** rule out interpolation using more monomials than
rows, a gain from the actual distribution of hits, partial local
relations among the $V_i$, a different support condition, or the use
of global dependencies to lower the degree charge. It places no
upper bound on the bad population itself.

## 1. Omit one coordinate in two ways

Set $r=R_x(\mu)/(\mu N)$. For each $1\le j\le d$ we have both
$$
 \begin{aligned}
 r&\ge\mathbb E\left[{\bf1}_{b_j=0}
               (1-\textstyle\sum_{i<j}b_i/\mu)_+\right],\\
 r&\ge\mathbb E\left[{\bf1}_{b_j=0}(1-jb_0/\mu)_+\right].
 \end{aligned}                                                   \tag{2}
$$
Use only the monomials omitting $U_j$. Order the $V$ variables so
that $TV_i$ leads for $i<j$ and $V_{i-1}$ leads for $i>j$, with
every $V$ ahead of $Z$ in lexicographic order. These are two chains
of variables on disjoint index sets. The leading monomials in the
$V_i,Z$ are distinct and the coefficients carry exactly the first
indicated $T$-order. Taking multiples by $T$ up to truncation proves
the first inequality. For the second, $U_1,\ldots,U_d$ are themselves
independent variables after an invertible triangular change. Use
$$
      U_0-L_x(Z)=\sum_{i=1}^d(-1)^{i+1}T^i U_i .
$$
Put $U_j$ first. Its leading exponent now records $b_0$, with the
second indicated order. The leading terms still separate the columns.
The two estimates use separate minors. We do not take a pointwise
maximum inside the expectation.

## 2. A single inequality for an exponent chain

Given the other exponents, $b_0$ is uniform on a chain of length
$L$ starting at zero. For $t\ge0$, $0\le a<1$ and any real $y$,
$$
 \frac1L\sum_{i=0}^{L-1}(y-ti)_+
       \ge ay-a^2 t(L-1)/2 .                                     \tag{3}
$$
Keep the first $m=\lfloor aL\rfloor$ terms and a fraction $aL-m$
of the next one, dropping the positive parts. After multiplying by
$L$, the excess over the desired bound is
$$
 \frac t2\left[(m-a(L-1))^2+m(1-a)^2+a^2(L-1-m)\right]\ge0 .
$$

Choose $j$ independently with $\Pr(j>i)=(d-i)/d$. For the modified
degree charge use $\Pr(j>i)=(1-2i/d)_+$. Each slot has probability at
most $2/d$. Put
$$
 W=\sum_{i<j} b_i/\mu,\quad w=\mathbb EW,\quad
 f=\mathbb E(1-W)_+,\quad c_0=\mathbb E b_0/\mu .
$$
Any monomial uses at most 131 distinct positive-index variables,
since all its squarefree divisors in these variables occur at the
same challenge exponent. The forward bound in (2) gives
$f\le r+262/d<r+0.0000005$. Failure of (1) gives
$nr+dw\le A$, so $r+w/2\le0.515628$.

Apply (3) conditionally with $y=1-W+b_0/\mu$, $t=1/\mu$ and
$a=0.707$. This yields
$$
 a+a(1-a)c_0\le aw+f,\qquad
 (2a-1)r+a(1-a)c_0\le 2a\cdot0.015628+0.0000005 .
$$
Since $a(1-a)\ge(2a-1)/2$, we obtain
$$
                         r+c_0/2\le0.0534.                       \tag{4}
$$
Bounding $r$ and $c_0$ separately loses the necessary precision.

Now fix $j$ again and put $p_j=\Pr(b_j=0)$. Apply (3) to the reverse
bound in (2) with $y=1$, $t=j/\mu$ and $a=1/\sqrt{2j}$. On these
chains the indicator for omitting $U_j$ is constant. Dropping it
from the subtracted term only weakens the bound. Hence
$$
 r\ge a p_j-a^2 j c_0,\qquad p_j\le\sqrt{j/175},                  \tag{5}
$$
using $350(0.0534)^2<1$.

## 3. The integer saving

Use entropy in bits. The chain rule and conditioning give
$$
 \log_2 N\ge\sum_{j=1}^{175} H(b_j\mid c,(b_i)_{i\ne j}).
$$
Each term is $\mathbb E\log_2 L_j$ for the corresponding chain
length, and $\mathbb E(1/L_j)=p_j$. Jensen gives the lower bound
$-\log_2 p_j$. For the first 43 slots, (5) gives a total exceeding
72.5 bits since $175^{43}>2^{145}\,43!$.

For the remaining slots use that $L_j$ is an **integer**. We have
$\log_2 L_j\ge2(1-1/L_j)$ by checking $1,2,3$, with larger values
immediate. These slots contribute at least
$$
          \sum_{j=44}^{175}2(1-\sqrt{j/175})>58.5.
$$
This contradicts $N\le2^{131}$. Using the continuous logarithm
bound for every slot would miss the required budget.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaJetEntropy.lean)
checks (3), the cost combination, (5) given its chain estimate,
normalization and the factorial comparison. The
[exact verifier](../../../scripts/probes/probe_mca_jet_entropy.py)
checks the arithmetic including an integer upper rounding of each
square root. The local triangularizations and entropy argument are
written proofs.
