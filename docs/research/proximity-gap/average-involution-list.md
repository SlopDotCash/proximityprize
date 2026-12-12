# The exact worst list at $k+1$ agreements on large smooth domains

**Written theorem.** Let $n=2^\nu\ge 2^{24}$, $d\in\{2,4,8,16\}$, $k=n/d$,
and let the field have prime characteristic $p>256n$. On any multiplicative
coset of size $n$, at every positive interleaving width, the maximum number
of codewords matching a single received word on $k+1$ or more sites is

$$
                       P=\frac1n\binom n{k+1}.
$$

Normalize the domain to $G=\mu_n$ by dividing by its coset representative.
Up to addition of a codeword, the maximizers are precisely the vector words

$$
                 w(x)=a(x^k-\gamma/x),\qquad a\ne 0,\quad \gamma\in G.
$$

Every other centre has fewer than $0.990P$ list members. At $n=2^{30}$,
$p>2^{40}$, the respective upper bounds for other centres are
$0.508P,0.758P,0.883P,0.946P$ in increasing order of $d$.

The argument also reduces the sufficient budget for safety at $k+2$
agreements given by [two-error sampling](reflection-list-sampling.md). The
last section gives the resulting intervals of exact list thresholds.
The intervals require much larger budgets than those of the two named
primes or of 256-bit fields at length $2^{30}$. This proves a slice of
the list profile and leaves the intervening agreements open.

## Why averaging helps

In the [earlier inverse theorem](surveys/2026-11-29-list-inverse-theorem.md),
a puncture retaining $k+3$ sites determines a projective involution.
An involution other than negation or scaled inversion has relatively few
transpositions in $G$. Charging every puncture for **all** those
transpositions loses a factor close to $d^2$, since usually only about
$1/d^2$ of the pairs survive.

The involution depends on the puncture. Treating them as independent
would invalidate that saving. The key is that two transpositions determine
the whole map. This leaves only $n^4$ possibilities to control
simultaneously. A falling factorial moment pays for the choice of map and
recovers the saving. The second observation is that every exact list member
with a majority level set in its error weights gives the *same* short
representation of the received word. This avoids summing a separate bound
over many candidate anchor sets.

The geometric input below is already formalized in
[MobiusSubgroupBound.lean](../../../ArkLib/Research/ProximityGap/Frontier/MobiusSubgroupBound.lean).
The new counting argument and the classification here are written mathematics.

## 1. The mean number of surviving transpositions

A non-dihedral involution means a projective involution other than
$x\mapsto -x$ or $x\mapsto b/x$. Let $T$ bound its number of
transpositions with both endpoints in $G$. Fixed points do not count.
The theorem `cubic_graph_graded` with $u=256$ gives

$$
  2u^2 T_{\rm actual}\le u^2-1+n(u-1)+n(2u-1)<3nu,
$$
so $T=3n/512$ suffices. Indeed $u^3\le n$ and
$u^2-1+n(u-1)<p$. At $n=2^{30}$ and $p>2^{40}$,
`production_graph_graded` bounds the number of matched sites by
$3\,143\,679$, giving $T=1\,571\,839$. Both graph theorems apply over
field extensions in the same characteristic.

Choose a uniform $(k+3)$-subset $A\subseteq G$. Let $X_g$ count
the transpositions of $g$ in $A$, and let $Y$ be the maximum of
1 and the $X_g$ for non-dihedral $g$ having at least two
transpositions in $G$. There are at most $n^4$ such maps, since the
images of three distinct sites determine a projectivity. Put
$\theta=(k+3)/n$. For any integer $j\ge 2$, write
$(z)_j=z(z-1)\cdots(z-j+1)$. Counting ordered selections of disjoint
pairs gives

$$
  \mathbb E (X_g)_j \le T^j\theta^{2j},\qquad
  \mathbb E (Y)_j\le n^4 T^j\theta^{2j}.
$$

Indeed the probability that $2j$ specified sites survive is at most
$\theta^{2j}$ by sampling without replacement, and is zero if
$2j>k+3$. For $Z=\max(0,Y-j+1)$, one has $Z^j\le (Y)_j$.
The finite power-mean inequality gives
$(\mathbb E Z)^j\le\mathbb E Z^j$. This step also follows by applying
$z^j\ge h^j+jh^{j-1}(z-h)$ termwise with $h=\mathbb E Z$.
Thus whenever $6^j\ge n^4 5^j$,

$$
                \mathbb E Y\le c:=j-1+\frac65 T\theta^2.             \tag{1}
$$

We use $j=16\nu$, since $6^{16}\ge16\cdot5^{16}$. For the separate
production estimates we take $j=512$, which also satisfies the test.
All comparisons can be made with integers.

## 2. A single functional for each centre

Work first with a scalar word $w$ over any extension of the field.
Write $e=n-k-1$. For polynomials of degree at most $e$, define

$$
             \Phi(H)=\sum_{x\in G}x w(x)H(x).
$$

The kernel of $w\mapsto\Phi$ is the code. Indeed a polynomial of degree
below $k$ contributes only powers of $x$ from 1 to $n-1$, whose
sums vanish, and the $e+1$ moment rows are independent by Vandermonde.
Let $\delta_x$ denote evaluation at $x$ and $\delta_\infty$
extraction of the coefficient of $X^e$. Any at most $e+1$ distinct
such functionals are independent. If one of them is $\delta_\infty$,
first test the finite evaluations on polynomials of degree below $e$.

A list member $f$ with error set $S$ gives
$$
  \Phi=\sum_{x\in S} b_x\delta_x,\qquad b_x=x(w(x)-f(x))\ne0.
$$
For a fixed $S$ with $|S|\le e$ there is at most one such $f$,
since at least $k+1$ evaluations are fixed. Put
$Z_R(X)=\prod_{z\in R}(X-z)$. For any $(e-2)$-set $R$
define
$$
  U=\Phi(Z_R),\qquad V=\Phi(X Z_R),\qquad W=\Phi(X^2 Z_R).
$$
Whenever $S\setminus R=\{x,y\}$, put
$b'_x=b_xZ_R(x)$, $b'_y=b_yZ_R(y)$. Then
$$
 Uxy-V(x+y)+W=0,\qquad UW-V^2=b'_x b'_y(x-y)^2\ne0.
$$
Thus the pair is exchanged by $g(z)=(Vz-W)/(Uz-V)$, an invertible
trace-zero projectivity. Whenever $V\ne0$ and $x\ne-y$, this is a
non-dihedral involution. For a given $R$ every pair determines at
most one counted word, because all $k+1$ sites outside
$R\cup\{x,y\}$ are agreements. Consequently the total number of
incidences with $V\ne0$ and $x\ne-y$ is at most
$$
                           c\binom n{e-2}.                           \tag{2}
$$
Here $A=G\setminus R$ in (1). This argument applies simultaneously
to all error sizes.

## 3. Exact members and majority levels

Suppose $|S|=e$, and put
$\mu_S(x)=x b_x Z'_S(x)$. For $R=S\setminus\{x,y\}$ we have
$$
                  V=\frac{\mu_S(x)-\mu_S(y)}{x-y}.
$$
If no value occurs more than $e/2$ times, at most
$e(e/2-1)/2$ pairs have equal values. Removing these and at most
$e/2$ antipodal pairs leaves at least $e(e-2)/4$ incidences in
(2). Dividing by $P=\binom ne/n$, the proportion relative to $P$
of these exact members is at most
$$
             D=\frac{4n(e-1)c}{(e-2)(k+2)(k+3)}.                    \tag{3}
$$

Otherwise suppose a level $L\subset S$ of value $m_0$ has more
than $e/2$ elements. By interpolation on $S$,
$$
 \delta_0-Z_S(0)\delta_\infty
      =\sum_{x\in S}\frac{-Z_S(0)}{x Z'_S(x)}\delta_x .
$$
Subtracting $-m_0/Z_S(0)$ times this functional from $\Phi$
cancels exactly $L$. Hence
$$
 \Phi=\alpha\delta_0+\beta\delta_\infty+
                  \sum_{x\in J}\eta_x\delta_x,\qquad
 J=S\setminus L,\quad |J|\le (e-1)/2,\quad \beta=-\alpha Z_S(0).
$$
Here $e$ is odd, and every displayed coefficient is nonzero. Any
two such representations use at most $2+e-1=e+1$ distinct
functionals together. Independence proves that $J,\alpha,\beta$
and the other coefficients are identical for all these members.

Write $H=G\setminus S$ for their agreement set of size $k+1$.
Since $\prod_{x\in G}x=-1$ and $e$ is odd,
$$
               Z_S(0)=-\prod_{x\in S}x=\frac1{\prod_{x\in H}x}.
$$
Thus all the $H$'s have the same product and avoid $J$.

If $J=\varnothing$, the centre modulo the code equals
$aX^k+b/X$ on $G$, with $a=\beta/n$, $b=\alpha/n$.
This follows by evaluating its moments in the basis $1,X,\ldots,X^e$.
The common product is $\gamma=-b/a\in G$.
Conversely, for such a centre the polynomial
$aX^{k+1}+b-Xf(X)$ has degree exactly $k+1$. Its roots must be
the entire agreement set whenever $f$ is in the list. Each
$(k+1)$-subset $H$ with product $\gamma$ yields one member
$(aX^{k+1}+b-aZ_H(X))/X$, since $k+1$ is odd and the numerator
has zero constant coefficient. Rotation is transitive on product
classes because $\gcd(k+1,n)=1$. Each class has exactly $P$ sets.

## 4. A punctured product class

If $J\ne\varnothing$, pick one $y\in J$. The number of $t=k+1$
element subsets avoiding $y$ with any fixed product is at most
$$
                 \frac1n\binom{n-1}t+\sqrt{\binom nt}.              \tag{4}
$$
For completeness, use the complex characters of the abstract cyclic
group $G$. Orthogonality expresses the count as the mean, over all
characters $\chi$, of the coefficient of $z^t$ in
$\prod_{x\ne y}(1+\chi(x)z)$, multiplied by the inverse character
of the prescribed product. The trivial character gives the first term.
For order $h>1$, the generating polynomial is
$$
              \frac{(1-(-z)^h)^{n/h}}{1+\chi(y)z}.
$$
The absolute value of its coefficient is
$\binom{n/h-1}{\lfloor t/h\rfloor}$, by the alternating partial
binomial sum and $\chi(y)^h=1$. It is at most
$\binom{n/2-1}{k/2}$. Indeed enlarge the upper index to $n/2-1$
and then increase the lower index to $k/2\le n/4$. At the last
step for half rate the two middle coefficients tie.
By Vandermonde and Pascal's identity,
$$
  \binom nt\ge \binom{n/2}{k/2}\binom{n/2}{k/2+1}
             \ge \binom{n/2-1}{k/2}^{\!2}.
$$
This proves (4). Relative to $P$, the bound in (4) is at most
$$
                 \frac en+\frac{n}{\sqrt{\binom nt}}
                 \le \frac en+\frac{4096}{n^3},
$$
using $\binom nt\ge\binom n8\ge(n/8)^8$.

## 5. Completing the maximum and passing to every width

Members with at least $k+2$ agreements use disjoint families of
$k$-subsets of their agreement sets. They therefore contribute at
most $\binom nk/\binom{k+2}2$, or
$2n/((n-k)(k+2))$ relative to $P$. A centre outside the claimed
family has total list size divided by $P$ bounded by
$$
            \frac en+\frac{4096}{n^3}
                 +D+\frac{2n}{(n-k)(k+2)}.                         \tag{5}
$$
Set $N=2^{24}$, $e_0=N-N/d-1$. Since $\nu/2^\nu$ decreases,
$$
 \frac cn\le a_d=\frac{384}N+\frac{18}{2560}(1/d+3/N)^2,\qquad
 D\le 4d^2 a_d\,\frac{e_0-1}{e_0-2}.
$$
The last term of (5) is at most $2d^2/((d-1)N)$.
Substituting these bounds and $e/n\le1-1/d$ gives the first
numeric column. The second uses (5) directly at $n=2^{30}$ with
$T=1\,571\,839$, $j=512$.

| $d$ | Uniform upper bound | Production upper bound |
|---|---:|---:|
| 2 | 0.529 | 0.508 |
| 4 | 0.780 | 0.758 |
| 8 | 0.909 | 0.883 |
| 16 | 0.990 | 0.946 |

For width $m$, pack $(w_i)_{i=0}^{m-1}$ as
$\sum_i w_i Z^i$ over $F(Z)$. The scalar argument applies there,
and packing preserves every agreement. If a vector list exceeds
$P$ times the bound in (5), its scalar list does too. The scalar centre then has
product form. Its moments at 0 and $e$ give $b,a\in F[Z]$ of
degree below $m$ with $b=-\gamma a$. Subtracting the corresponding
product centre leaves zero moments coefficient by coefficient, so the
remainder is a vector codeword. Conversely, multiplying each scalar
member by the same nonzero vector and translating by a codeword realizes
all $P$ members of every claimed vector centre. Normalization of the
original coset is valid because $X\mapsto sX$ preserves the degree
bound for any nonzero $s$.

## 6. The improved budget at $k+2$ agreements

Define $M(s)=\binom s2-\lfloor s/2\rfloor$ and
$$
 U_*=\max\left(1,\left\lfloor
    \frac{c\binom n{e-2}}{M(e-1)(k+1)}
                  \right\rfloor\right).
$$
At $k+2$ or more agreements every list has size at most $U_*$.
To see this, a member at distance at most two forces uniqueness by
minimum distance. For an error set $S$ of size $3\le s\le e-1$,
choose a nonantipodal error pair $x,y$. Take $R$ to consist of
the other errors and $e-s$ correct sites. Fix all but the last of
these correct sites, leaving $k+2$ possibilities for that last site
$z$. If $R_0=R\setminus\{z\}$, then
$$
 V=xb_x Z_{R_0}(x)(x-z)+yb_y Z_{R_0}(y)(y-z).
$$
This affine polynomial in $z$ is nonzero since evaluating at $x$
gives a nonzero second term. At most one choice is excluded. Averaging
over the choice of final site, the member contributes at least
$$
               M(s)\binom{n-s}{k+1}\frac{k+1}{k+2}
$$
distinct incidences to (2). Different chosen pairs correspond to
different $R$ for this member. The minimum lower bound occurs at
$s=e-1$ and equals $M(e-1)(k+1)$, as in
[the row bound](../../../ArkLib/Research/ProximityGap/Frontier/ReflectionListArithmetic.lean).
Indeed for $s\ge64$ the ratio of this expression at $s$ to that
at $s+1$ is at least
$(s-2)/(s+1)\cdot(n-s)/(e-s)\ge(62/65)(16/15)>1$.
For smaller $s$, $\binom{n-s}{k+1}\ge\binom{k+4}3$ and
$M(s)\ge2$, which suffice since $n\le16k$ and $k\ge 2^{20}$.
This proves the bound using (2).

At production length the unfloored expression divided by $P$ is
$$
        \frac{ne(e-1)c}{(k+2)(k+3)M(e-1)(k+1)} .
$$
It is less than $7,14,27,56$ times $10^{-12}$, respectively.
Compared to using $T$ in each column, the sufficient budget before
rounding decreases by factors exceeding $3.32,13.27,52.42,199.49$.

For any integer budget $B$ with $U_*\le B<P$, the first failing
error count is therefore **$n-k-1$**. For $P\le B<\binom nk$, the
exact maximum proved above gives **$n-k$**. In the latter case the
next list has size $\binom nk$, by interpolation on $k$-subsets
and the centre $X^k$ placed in one coordinate. In both intervals
the safe real radii for closed balls are precisely those below the
first failing count divided by $n$.

## Verification scope

[SurvivingPairs.lean](../../../ArkLib/Research/ProximityGap/Frontier/SurvivingPairs.lean)
proves the adaptive moment inequality and the $512$th-moment comparison.
The matching version takes a tuple enumeration and its endpoint sampling law
as inputs. [The arithmetic check](../../../scripts/probes/list_inverse_theorem/average_involution.py)
uses rational comparisons throughout and tests adaptive selection on
495 matchings over every seven-site sample from a twelve-site set.
The geometric incidence count, inverse classification and assembly into a
list bound remain written arguments.
