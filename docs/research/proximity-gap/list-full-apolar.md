# An over-budget list with maximum apolar degree

**Written theorem.** Let $2^{254}<p<2^{256}$ be prime with $n=2^{30}$
dividing $p-1$. Use a multiplicative coset of size $n$ over $\mathbb F_p$ and set
$$
 h=2^{21},\qquad n=512h,\qquad k=32h,\qquad s=34h,\qquad
 N=n-k=2d,\qquad d=240h.
$$
There exists a scalar received word with all the following properties.

* At **71,303,167** agreements ($s-1$), an exhibited list has
  **7,471,588,302,947,846,213,109,645,396,204,918,836,509** distinct
  messages, exceeding $2^{132}$ and hence $\lfloor p/2^{128}\rfloor$.
  Every site is hit by more than a thousandth of this exhibited list.
* The syndrome has shortest homogeneous annihilator degree **503,316,480**,
  the maximum possible. The shortest form is unique up to scale and
  nonvanishing at zero, infinity and every evaluation site.
* Any message with at least $s$ hits has between **1 and 1,261,999**
  hits in the less occupied of two specified sectors, excluding their
  common zero sites. It misses at least **17,395** sites in every
  collection of 32 ordinary fibres defined below.

Thus for this centre, among messages with at least $k-17,394=67,091,470$
hits on some 32 ordinary fibres, the first budget failure occurs at
**1,002,438,657 errors**. The [unrestricted first failure](grand-list-experiments.md)
remains open. Appending zero rows extends the example to every positive
width. Any extra message row with at least $s-1$ joint hits must vanish
identically by its degree.

## Two families at one centre

Scale the coset to $\mu_n$. Scaling acts by an invertible variable
change on messages and syndrome tests, preserving the root statements.
Write $Y=X^h$, take $\zeta$ of order 512, and use ordinary labels
$$
 I=\{\zeta^j:239\le j\le511\},\qquad J=\{\zeta^j:1\le j\le238\}.
$$
Each label has $h$ preimages. In the reserved fibre $Y=1$ choose
distinct $a,b$. Let $A_1$ consist of the fibres over $I$ and the site
$a$, and $A_2$ of those over $J$ and the site $b$. Write $C$ for
the other $h-2$ reserved sites. Put
$$
 H_0=\frac{X^h-1}{(X-a)(X-b)},\quad H_1=(X-a)H_0,\quad H_2=(X-b)H_0,
 \qquad W(Y)=Y^{32}-Y^{-1}.
$$
Take $U$ uniformly among polynomials of degree below $K=31h+2$,
and set $F_1=0$, $F_2=H_0U$. Both have degree below $k$.
Use $w_i=F_i+H_iW(Y)$ on $A_i$ and zero on $C$, where both vanish.

For a product-one 33-subset $T$ of sector $i$'s ordinary labels put
$$
 L_T(Y)=\prod_{t\in T}(Y-t),\qquad Q_T(Y)=\frac{Y^{33}-1-L_T(Y)}Y,
 \qquad f_{i,T}=F_i+H_iQ_T(X^h).
$$
Cancellation at both ends gives a polynomial of degree at most 31
for $Q_T$, hence $\deg f_{i,T}<k$. Distinct locators within a sector
give distinct messages. The difference from $w_i$ is $H_iL_T(Y)/Y$
up to sign, yielding 33 fibres and the $h-1$ roots of $H_i$.
We exclude additional opposite-sector hits below, which also proves
distinctness between sectors.

| Labels | Product-one subsets | Minimum count through a label |
|---|---:|---:|
| $I$ | 7412909276002621102019281563743398687963 | 896064922070035335321123724488021539025 |
| $J$ | 58679026945225111090363832461520148546 | 8135808696498682495479245674293036172 |

These are coefficients of $t^{33}Z^0$ in the product of $1+tZ^j$
over the label exponents modulo $Z^{512}-1$, multiplying additionally
by $tZ^j/(1+tZ^j)$ to require a label. The counts also give the claimed
coverage since all messages in the respective families hit $a$ or $b$
and all hit $C$.

## The unique shortest form

On homogeneous binary forms of degree $N-1$, use the affine chart and
write $\lambda(P)=\sum_{x\in\mu_n}xw(x)P(x)$. This is the syndrome
functional up to normalization since the sum of each power from 1 to
$n-1$ vanishes on the grid. A form $G$ of degree $e$ annihilates it
when $\lambda(GQ)=0$ for all forms $Q$ of degree $N-1-e$. Degree $d$
always suffices by $d$ equations on $d+1$ coefficients.

For the baseline $w_1=H_1(X)(X^{32h}-X^{-h})$, summing powers gives
nonzero moments only possibly at indices $0\le i<h$ and $N-h\le i<N$.
At $h-1$ and $N-h$ the moments are $-nH_1(0)$ and $n$, both nonzero.
The changes occur on $E=A_2$ and contribute evaluation weights
$$
 \lambda_x=xH_0(x)\ell_x,\qquad
 \ell_x=U(x)+(a-b)W(x^h).
$$
Require every $\ell_x$ nonzero, charging at most $|E|/p$ in probability.

Use the product algebra $R$ of length-$h$ jets at zero and infinity
and simple values at $E$. At infinity take the first $h$ coefficients
of $z^eP(1/z)$ for a degree-$e$ form. These evaluations respect
products and $\dim R=2h+|E|=d+1$. The moments just computed express
$\lambda$ through a functional $L$ on $R$ nonzero on each factor's
highest surviving power. Thus $(v,u)\mapsto L(vu)$ is nondegenerate.
In a nonzero component of $v$, multiply its lowest nonzero term up
to the highest power and set the other components of $u$ to zero.

Degree-$d$ evaluation is an isomorphism by the root count with
multiplicities. Degree $d-1$ has image a hyperplane. Fix a defining
functional $\eta$ independent of $U$. It too is nonzero on each
highest power, since deleting any last jet coefficient or simple
value gives an isomorphism in degree $d-1$ by the same root count.
Hence there is a unique degree-$d$ form $G$ with
$L(\operatorname{ev}(G)u)=\eta(u)$ for all $u\in R$. This spans the
annihilator in degree $d$. Its two jets are fixed independently of
$U$ and have nonzero constant terms, by testing on the highest powers.
At each $x\in E$ it takes the value $\eta_x/\lambda_x\ne0$ with
$\eta_x$ the corresponding coefficient. A nonzero lower annihilator
could be multiplied up to degree $d$ by a power of the homogenizing
variable, contradicting nonvanishing at infinity.

Set $D(X)=X^h\prod_{x\in E}(X-x)$. The cardinal polynomial
$D(X)/((X-x)D'(x))$ has degree $d-h$ so its degree-$d$ jet at
infinity vanishes. It is nonzero at every $z\in\mu_n\setminus E$.
Interpolation therefore gives
$$
 G(z)=c_z+\sum_{x\in E} c_{z,x}/\ell_x,\qquad c_{z,x}\ne0
$$
with fixed coefficients. The affine linear denominators are pairwise
nonproportional by the coefficients of $U_0,U_1$ in the monomial
basis. Clearing denominators produces a nonzero polynomial of degree
at most $|E|$, as reduction modulo any $\ell_x$ shows. By the polynomial
zero bound, the total apolar exception including vanishing changes is
at most $(n+1)|E|/p$.

## Excluding mixed supports at the adjacent count

For any $k+v$ proposed hits with $v>0$, let $j$ be the smaller of
their two counts in $A_1,A_2$. If $j\le K$, compatibility has
probability at most $p^{-\min(j,v)}$. Indeed, when $A_1$ is smaller,
subtract the codeword $F_2$ throughout. Either way only the smaller
sector varies and its $j$ values are independent uniform by interpolation
and nonvanishing of $H_0$. The other $k+v-j$ conditions leave at most
$(j-v)_+$ dimensions of messages if consistent.

For $s$ hits, $j\le s/2<K$. If $j\ge2h$, charge at most
$\binom ns p^{-2h}$, using $\binom ns\le16^s(17/16)^n$ and
$17^{11}<2\cdot16^{11}$. For $m=1,262,000\le j<2h$, each sector
and its complement have size at most $274h$. For each orientation,
the number of choices is at most
$$
 \binom{274h}j\binom{274h}{s-j}
 \le 7^s(449/392)^{274h}64^j
$$
by the binomial theorem at $1/448$ and $1/7$. Summing gives at most
$4h\cdot7^s(449/392)^{274h}2^{-248m}$ in probability. More than $s$
hits with both counts at least $m$ would allow an $s$-subset retaining
both lower bounds. Conversely a single sector together with $C$
cannot give $s$ hits, since
$$
 H_i(Y^{33}-1)-Y(f-F_i)
$$
has degree exactly $s-1$ and vanishes on all such hits.

## Excluding nearly complete fibres

Put $J_0=17,394$ and $r=2h-241J_0=2,350$. Suppose a message with
at least $s$ hits hits at least $k-J_0$ sites in some 32 ordinary
fibres. It has at least $s-|C|=k+h+2$ noncommon hits.

If both sectors supply at least $r$ hits, select $k-J_0$ hits in
those fibres and add $J_0+r$ noncommon hits to retain at least $r$
in each sector. This is possible since at most one count initially
falls short. The smaller count is at most $(k+r)/2<K$. The preceding
rank estimate charges at most
$$
 \binom{511}{32}\binom{k}{J_0}\binom n{J_0+r}p^{-r}.
$$

Otherwise all 32 labels must belong to the majority sector $i$, as
each selected fibre contributes at least $h-J_0>r$ hits. If all
$k$ sites hit, add a single minority hit. The resulting mixed
$k+1$ tests cost at most $\binom{511}{32}n/p$ in total.

It remains to treat a true deficit $1\le z\le J_0$. Let $L(Y)$ be
the monic locator of the 32 labels and $Q$ the degree-at-most-31
interpolant of $W$ there. Then $f_0=F_i+H_iQ(X^h)$ has degree below
$k$ and hits all selected fibres. Let $R(X)$ be the monic locator
of the $z$ missed sites. Dividing by the locator of the other $k-z$
sites gives
$$
 f-f_0=L(X^h)B(X)/R(X),\qquad B\ne0,\quad\deg B<z.
$$
Write $H_i=(X^h-1)/(X-b_i)$ with $b_1=b,b_2=a$. On any additional
ordinary majority fibre $y$, hits require
$$
 L(y)(X-b_i)B(X)-(y-1)(W(y)-Q(y))R(X)=0.
$$
This polynomial of degree at most $z$ is nonzero. If $W(y)\ne Q(y)$,
evaluate at $b_i$ where $R(b_i)\ne0$. Otherwise use $L(y)B\ne0$.
There are at most $273-32=241$ such fibres. A hit in $C$ requires
$B$ to vanish there, giving at most $z-1$ hits, plus at most one
reserved majority hit outside $C$. Thus the total is bounded by
$$
 k-z+241z+z+(r-1)\le s-1.
$$
This proves the exclusion. Every exhibited message already fills
33 fibres, so one extra hit would contradict it. A collision between
families would also give extra hits.

## Checks and scope

Run [the exact verifier](../../../scripts/probes/list_full_apolar.py)
with `python3 -B scripts/probes/list_full_apolar.py`. It recomputes the
table and bounds the five exceptional probabilities in order by
$2^{-b}$ for $b=195,682527650,174012,25355,55$ respectively, using
$7^{10000}<2^{28074}$ and $449^{10000}<2^{1960}392^{10000}$.
Their sum is below $2^{-50}$. This proves simultaneous existence
without specifying $U$.

Each family separately has the [BLS Laurent](bls-laurent-512.md)
form at $m=33$, $P=Y^{33}-1$, $a=c=c_0=1$ in that notation. Their
union uses two choices of multiplier and translation at the same size.
The exclusion here allows arbitrary messages meeting the fibre condition
at this centre. The BLS bound allows arbitrary centres for its fixed
family. The [off-grid obstruction](list-volume-obstruction.md) uses
short generators, and [short apolar resampling](short-apolar-resampling.md)
assumes small degree and a different characteristic range. Here even
maximum degree and absence of grid roots coexist with an over-budget
list covering the grid. The coverage fraction concerns the displayed
sublist only.

This also limits [compatible deformation rigidity](list-deformation-line.md)
at lower hit counts. On the exhibited hit sets assign polynomial zero
to each first-family message and $H_0$ to each second-family message.
A compatible second word is zero on $A_1\cup C$ and $H_0$ on $A_2$.
The pairs are noncollinear over $\mathbb F_p(X)$ since two distinct
first-family messages force the line of second coordinate zero.
Thus the higher-agreement rigidity theorem cannot extend down to
$s-1$ hits even with deformation degree below $k$.
