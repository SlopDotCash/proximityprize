# Two changes of representative determine the rank of the checks

The values of a received word can change substantially without moving
a single error. Add a codeword to either row, and add the corresponding
affine combination to each message. The masks and the genuine failures
of joint interpolation are unchanged. The derivatives of the messages
can look quite different.

It is useful to ask how many independent ways one can multiply the
derivatives site by site and still fit a message on every mask.
Two kinds are easy to see. A polynomial of low enough degree always
works. Also one can sometimes change the two received rows to absorb
the products. The point of this note is that, generically, the
**larger** of two numbers gives the entire answer. In particular one
should not add the two apparent sources of freedom.

## 1. Statement

Let $G$ be any $n=2k$ distinct elements of a field, $d=k-1$,
$R_s$ the evaluations of polynomials of degree at most $s$, and
$C=R_d$. Use distinct labels $t_i$ and masks $S_i$ of sizes $a_i>k$.
Write $b\sim_i0$ when $b|_{S_i}$ is a restriction of a codeword.
Assume scalar rigidity
$$
                 \{a:a\sim_i0\text{ for all }i\}=C .
$$
This holds at the [maximum of total hits](mca-moving-labels.md),
and is preserved by scalar extension. Define
$$
 Y=\{(a,b):a+t_i b\sim_i0\ \forall i\},\qquad \dim Y=2k+y .
$$
Here $0\le y\le k$, by projecting onto the second row with kernel
$C$. Fix $0\le j\le d$ and arbitrary polynomials $g_i$ of degree
at most $d-j$. Put
$$
 E=\{w:\exists a,b,\quad a+t_i b+w g_i\sim_i0\ \forall i\},
 \qquad c=\operatorname{codim}E .
$$
All products of words are coordinatewise. For generic $U,H\in R_{d-j}$
put $V=\{w:w(g_i+U+t_iH)\sim_i0\ \forall i\}$. Then
$$
                   \boxed{\dim V=\max(j+1,y-c).}                \tag{1}
$$
Generic here means on a nonempty Zariski open set after extension
to an infinite field. We give a finite-field version below.

For a concrete interpretation write $Z_D=\prod_{x\in D}(X-x)$,
$L_i=Z_{G\setminus S_i}$ and let $P$ run through $X^bL_i$,
$0\le b<a_i-k$. The ranks of the three collections
$$
      (P,t_iP),\qquad (P,t_iP,g_iP),\qquad (g_i+U+t_iH)P
$$
are respectively $n-y$, $n-y+c$ and $n-\max(j+1,y-c)$.
Indeed the dual interpolation checks on $S_i$ have coefficients
$P(x)/Z_G'(x)$, by factoring $Z_G$ and Lagrange interpolation.
Their independence on each mask follows from the degree bound.
All products above have degree below $n$, so evaluation with those
nonzero weights preserves rank. The rank increment in the middle
collection is the codimension of the projection of its annihilator
to the third word. The last collection spans **every** polynomial
of degree at most $n-j-2$ exactly when $y-c\le j+1$.

## 2. Move the slope first

Choose linear lifts $a(w),b(w)$ on $E$. Let $P_2$ be the second
projection of $Y$, of dimension $k+y$. Consider
$$
   T_H:E\longrightarrow K^G/P_2,\qquad
                  w\longmapsto [b(w)-Hw].
$$
Here $K$ is the coefficient field. Its kernel $W$ consists exactly
of multipliers for which $w(g_i+t_i H)$ can be corrected by a
single intercept on all masks. It contains $R_j$.

At a point $H$ of maximal rank one has
$$
                    [H'W]\subseteq\operatorname{im}T_H
                    \qquad(H'\in R_{d-j}).
$$
Indeed a nonzero maximal minor lets us lift any kernel vector to a
kernel vector along $H+\epsilon H'$ by fixing the free coordinates
and solving for the pivots. All other equations hold because larger
minors are identically zero. Extract the linear coefficient in
$\epsilon$. This works in arbitrary characteristic.

Let $w_0=\dim W$. The span of $W,XW,\ldots,X^lW$ has dimension
at least $\min(n,w_0+l)$. If a step gave no growth, this span
would be closed under $X$ and contain $1$, hence contain the
Vandermonde basis. Thus when $w_0\ge k+j+1$ the products above
fill the quotient. Rank-nullity now gives
$$
          w_0\ge k+y-c,\qquad
          w_0=k+y-c\quad\text{if } w_0\ge k+j+1.               \tag{2}
$$

## 3. Move the intercept last

On $W$ the remaining intercept class modulo $C$ is unique by scalar
rigidity. Denote it by $A(w)$, taking the sign for which $V$ is the
kernel of $A(w)-[Uw]$. Its dimension is at least
$\max(j+1,w_0-k)$. To attain the bound it suffices to do so for
$w\mapsto [Uw]$ alone. A nonzero minor then supplies the leading
coefficient on replacing $U$ by $\lambda U$.

Pick $D\subseteq G$ of size $d-j$ maximizing the rank of the
columns in $D$ of a check matrix for $W$. This rank is
$\min(d-j,n-w_0)$ by extending an independent set. Take $U=Z_D$.
If $Uw$ is a codeword, its polynomial vanishes on $D$, hence
is divisible by $Z_D$ with quotient of degree at most $j$.
Conversely one can change $w$ freely at the zeros of $Z_D$.
Thus
$$
 \{w:Uw\in C\}= R_j\oplus K^D ,
$$
where $K^D$ denotes words supported on $D$. Intersecting with $W$
gives dimension $j+1+(d-j-(n-w_0))_+=\max(j+1,w_0-k)$.
Together with (2) this proves (1).

If $g_i=f_i^{[j]}$ are Hasse derivatives, the same two changes of
the original messages work at **all** orders $0\le j\le d$.
Indeed in characteristic $p>d$ the order-$j$ Hasse operator from
$R_d$ onto $R_{d-j}$ is surjective. For each order pull back a
nonzero rank minor of the last collection in Section 1. Their
product has degree at most $kn$, so for $p>kn$ there is a choice
over the prime field itself when all the input data are rational
over that field.

## 4. At order zero all deformations are diagonal

Suppose $g_i=f_i$ are the original messages at the masks of
a received pair $(u,v)$ with at least one noncodeword row.
Then $c=0$ since $a=-wu,\ b=-wv$ works. In fact, for generic
$u'=u+U,\ v'=v+H$ with $U,H\in C$, the map
$$
  K^G\longrightarrow (K^G/C)^2,\qquad
              w\longmapsto ([wu'],[wv'])
$$
is an isomorphism. Consequently every element of $Y$ modulo
global pairs comes from a **unique** sitewise scaling of these
representatives. In particular the multipliers preserving the
masks have dimension $y$, and contain the constants.

To prove this, interchange rows if needed so $u\notin C$.
Choose $D$ of size $k-1$ and arrange $u'=0$ there by interpolation.
Adding a multiple of $Z_D$ ensures $u'$ is nonzero on $R=G\setminus D$.
On $R$ the ratio $u'/Z_D$ is nonconstant since $u\notin C$.
Also arrange $v'$ nonzero on $D$. If $wu'$ is a codeword then
$wu'=\lambda Z_D$. For $\lambda=0$ the codeword $wv'$ would
vanish on $k+1$ sites, forcing $w=0$. Otherwise normalize
$\lambda=1$. This fixes $w$ on $R$ to a nonconstant word.
The one check on $R$ for $wv'$ is
$$
                  \sum_{x\in R}w(x)v'(x)/Z_R'(x)=0 .
$$
Its linear part on $H\in C$ is nonzero. The annihilator of
$C|_R$ is generated by $(1/Z_R'(x))_{x\in R}$, and multiplication
by a nonconstant word does not preserve that line. Thus a generic
$H$ excludes this case. The map is injective in equal dimensions.

The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/McaShiftRank.lean)
checks the implication from a first-order lift to image inclusion,
cyclic growth, the surjectivity step and the elimination of $w_0$.
The lifts, interpolation and geometric applications are written.
The [finite tests](../../../scripts/probes/probe_mca_shift_rank.py)
include correlated labels and cases with positive obstruction
and extra multipliers. They do not establish the general formula.
Even $y=1$ allows all the positive-order checks to span everything
they can. Understanding why such a rigid family should be impossible
at the prize population is a separate problem.
