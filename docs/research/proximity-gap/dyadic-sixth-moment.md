# Recovering gradient rank with a sixth moment

**Update.** Applying a [large-value estimate](dyadic-character-values.md)
to the completed sums improves the asymptotic exponent to every
$\beta<5/23$. The proof on this page gives explicit constants and
does not depend on that external input.

Let $n$ be dyadic, $p$ a prime with $n\mid p-1$, $k=n/d$ for
$d\in\{2,4,8,16\}$. Work over any multiplicative coset of size $n$
in $\mathbb F_p$, at any positive interleaving width. Write $L(t)$
for the largest list at $t$ or more joint agreements,
$P=\binom n{k+1}/n$ and $J=\min(n,\log_2p)$.

**Written theorem.** For any integer $s\ge2^{32}$ put
$\ell=\lceil\log_2 s\rceil$. Then
\[
  2^{52}s^{14/3}\ell^3\le J
  \quad\Longrightarrow\quad L(k+2)\le P\,2^{-s/8}.             \tag{1}
\]
In particular the saving in the exponent is
$\Omega(J^{3/14}/(\log J)^{9/14})$. For all sufficiently large $n$
the first failure of the list budget $B=\lfloor p/2^{128}\rfloor$
is exactly $n-k-1$ throughout
\[
   P\,2^{-c\,n^{3/14}/(\log n)^{9/14}}\le B<P                  \tag{2}
\]
for a sufficiently small absolute $c>0$. The parameters lie above
the named length-$2^{30}$ benchmarks.

The [coefficient box argument](dyadic-boxes.md) gives exponent
$1/5$. It needs a subgroup of order roughly $s^3$ because of the
number of small powers required to recover gradient rank. Here we
use order $s^{8/3}$ times a logarithmic factor. The idea is to
measure correlations among conjugate blocks in the multiplicative
character group. A triangular weight on the powers allows us to
estimate a sixth moment by counting ordinary products of three
integers. This argument uses no estimate on individual short
character sums beyond the finite Fourier transform.

## 1. An inequality for conjugate blocks

Let $M=2D\ge4$ be dyadic, $\zeta$ a primitive complex $M$th root
and $\Gamma=(\mathbb Z/M)^\times$ of order $D$. Take any finite
matrix over $\mathbb Q(\zeta)$ with $s$ columns. Stack its conjugates
under $\sigma_a:\zeta\mapsto\zeta^a$, one block per $a\in\Gamma$.
Write $m$ for the rank of the whole stack. For a probability $\mu$
on $\Gamma$, let $z$ be the rank on the blocks in its support, and
write $\widehat\mu(\chi)=\sum_a\mu(a)\chi(a)$.

We claim that
\[
           s^2\sum_{\chi\ne1}|\widehat\mu(\chi)|^6\le1
           \quad\Longrightarrow\quad 2z\ge m .               \tag{3}
\]
There is no assumption that the coordinate space of the original
rows is Galois invariant.

Assume $m>0$. Apply the [block balancing argument](dyadic-gradient.md#short-powers-and-jacobian-rank).
It gives positive semidefinite $m\times m$ matrices $P_g$ with
$\sum_g P_g=I_m$ and $\operatorname{tr}P_g=m/D$. For each translate
of the support their sum has rank at most $z$. To recall why,
select $m$ independent columns, scale block $g$ by $e^{x_g/2}$,
and normalize the columns to be orthonormal. The log determinant
of the scaled Gram matrix minus $(m/D)\sum_g x_g$ is bounded below
because the translates of a full row basis are bases with uniform
average block counts. Minimizing after adding a vanishing quadratic
penalty gives a sequence on which the gradient tends to zero.
Thus the normalized block Gram traces tend to $m/D$. Pass to a
limit. Right multiplication by an invertible matrix preserves every
restricted rank and vanishing of minors persists in the limit.

For $t\in\Gamma$ put
\[
 C_t=\sum_g\operatorname{tr}(P_g P_{gt}),\qquad
 w_\chi=m^{-1}\sum_t C_t\chi(t).
\]
Then $C_t\ge0$, $\sum_t C_t=m$, and $C_1\le m^2/D$ by the trace
bounds. Also $mw_\chi$ is the squared Frobenius norm of
$\sum_g\chi(g)P_g$. Hence $0\le w_\chi\le1$, $w_1=1$ and
$\sum_\chi w_\chi=DC_1/m\le m\le s$ by character orthogonality.

Set $B_g=\sum_a\mu(a)P_{ga}$. Its trace is $m/D$ and its rank is
at most $z$. Cauchy–Schwarz on the eigenvalues, followed by
orthogonality, gives
\[
 \frac{m^2}{Dz}\le\sum_g\operatorname{tr}(B_g^2)
 =\sum_{a,b}\mu(a)\mu(b) C_{b/a}
 =\frac mD\sum_\chi w_\chi|\widehat\mu(\chi)|^2.              \tag{4}
\]
For $x\ge0$, $0\le w\le1$, the inequality
$3wsx\le2w+s^3 x^3$ follows from
$(sx-1)^2(sx+2)\ge0$. Take $x=|\widehat\mu(\chi)|^2$ and sum over
the nonprincipal characters. The premise of (3) makes their total
contribution to the last sum in (4) at most one. The principal term
is one. This proves (3).

## 2. A triangular distribution on short odd powers

Fix a positive **even** $H$ with $2H\le M$. Draw independent
integers $u,v$ uniformly in $[0,H-1]$, and use $1+u+v$ conditioned
to be odd. The conditioning event has probability $1/2$. Thus the
support is the odd integers from 1 to $2H-1$. We prove
\[
 \sum_{\chi\ne1}|\widehat\mu(\chi)|^6
 \le 2^{19}(1+3\log M)^8
            \left(\frac M{H^3}+\frac{M^3}{H^6}\right),       \tag{5}
\]
where $\log$ without a subscript denotes the natural logarithm.

### Complete separately at each conductor

Every nonprincipal character is induced by a primitive character
at one dyadic conductor $4\le q\le M$. Use the same letter $\chi$
at that conductor and extend by zero on even arguments. Then
\[
 \widehat\mu(\chi)=\frac2{H^2}\sum_{u,v=0}^{H-1}\chi(1+u+v).
\]
For $e_q(x)=\exp(2\pi i x/q)$ we have
\[
 \chi(a)=\frac1{G}\sum_{t\bmod q}\overline{\chi(t)}e_q(at),
 \qquad G=\sum_{t\bmod q}\overline{\chi(t)}e_q(t),\quad
 |G|=\sqrt q.
\]
Indeed for odd $a$ this follows by substitution. For even $a$,
multiplication by $1+q/2$ leaves the exponential fixed and negates
the character, since triviality there would lower the conductor.
Parseval then gives $|G|^2=q$. Consequently
\[
 \widehat\mu(\chi)=\frac2G\sum_{0<|t|\le q/2}
 \overline{\chi(t)}\,b_q(t),\qquad
 b_q(t)=e_q(t)\left(\frac1H\sum_{u=0}^{H-1}e_q(tu)\right)^2.
\]
Both boundary terms at $|t|=q/2$ are zero. Put $K=q/H$. The
geometric sum and $|\sin(\pi t/q)|\ge2|t|/q$ give
\[
                     |b_q(t)|\le\min(1,K^2/(4t^2)).          \tag{6}
\]

### Count products

Suppose $|a_t|\le1$ are supported on positive integers up to
$L\le q$. For **all** characters modulo $q$ we have
\[
 \sum_\chi\left|\sum_t a_t\chi(t)\right|^6
 \le (q L^3+L^6)(1+3\log q)^8.                              \tag{7}
\]
For $L<1$ there are no terms. Otherwise cube the polynomial.
The coefficient at $n\le L^3$ is bounded by $d_3(n)$, the number
of ordered factorizations into three positive integers. Group
by invertible residues modulo $q$ and use orthogonality.
Cauchy–Schwarz within each residue costs at most $1+L^3/q$,
and there are at most $q$ characters. Finally,
\[
 \sum_{n\le X}d_3(n)^2\le\sum_{n\le X}d_9(n)
 \le X(1+\log X)^8 .
\]
For the first inequality, the two ordered factorizations specify
row and column sums for a three-by-three nonnegative exponent
matrix at each prime. Such a matrix exists by filling the margins
successively. A fixed choice gives an injection because the margins
recover the original pair. For the second inequality, sum over
the first eight factors and bound the remaining choices by division.

### Sum the pieces

On the positive side use $0<t\le K$ and the intervals
$2^{j-1}K<t\le2^jK$ for $j\ge1$, always truncating at $q/2$.
For $j\ge0$ the coefficient bound is $4^{-j}$ and the upper
endpoint is at most $2^jK$. By (7) the sixth norm over primitive
characters of each piece before multiplication by $2/G$ is at most
\[
    2^{-j}\big((qK^3+K^6)(1+3\log q)^8\big)^{1/6}.
\]
Here $q(2^j K)^3+(2^j K)^6\le2^{6j}(qK^3+K^6)$.
The estimate works also for $K<1$ since the first intervals
can be empty. The negative side has the same bound. The triangle
inequality, two signs, and $2/|G|$ give a sixth norm at most
$8/\sqrt q$ times the displayed sixth root without $2^{-j}$.
The sixth power at conductor $q$ is therefore at most
\[
       8^6(1+3\log q)^8\left(q/H^3+q^3/H^6\right).
\]
Summing over dyadic $q$ gives (5).

## 3. The rank at the required degree

Let $M$ be the least power of two at least
$2^{48}s^{8/3}\ell^3$. Set
\[
       H=2\left\lfloor\frac{M}{8192s}\right\rfloor,\qquad h=2H .
\]
In particular $M/(8192s)\le H\le M/(4096s)$.
For $\ell\ge32$, $\log_2 M<49+(8/3)\ell+3\log_2\ell\le5\ell$,
so $1+3\log M\le16\ell$. By (5),
\[
\begin{aligned}
 s^2\sum_{\chi\ne1}|\widehat\mu(\chi)|^6
 &\le 2^{19}(16\ell)^8
         \left(\frac{2^{39}s^5}{M^2}+
               \frac{2^{78}s^8}{M^3}\right)\\
 &\le 2^{-6}\ell^2 s^{-1/3}+2^{-15}/\ell <1 .
\end{aligned}
\]
Indeed $\ell^2\le 2^{(\ell-1)/3}$ at 32 and the right side grows
faster at each subsequent integer. Thus (3) applies to this $h$.
For a gradient matrix with full expansion rank $m\ge s/4$ the
odd powers through $h$ already give rank at least
$r=\lceil s/8\rceil$.

## 4. Counting lists

Since $s\ge2^{32}$ we have $M<2^{49}s^{8/3}\ell^3$ and the
assumption of (1) implies $M\mid n$. For the
[coefficient box parameters](dyadic-boxes.md#3-plug-the-estimate-into-the-gradient-proof)
$D=M/2$, $R=(s+1)!\prod_{j=0}^s\binom sj$ and
$Q=\max(4sR,3D^3)$, we have $\log_2(DQ)\le4s^2$ by
$\log_2 M\le5\ell$ and $\binom sj\le2^s$. Consequently
$D\log_2(DQ)<2^{50}s^{14/3}\ell^3<J$, as required.

In (8) of that proof keep
$\eta=M(n-k-s-1)/n-24s^2$ and replace the short-power parameters
by $h=2H$ and $r=\lceil s/8\rceil$ above. To see this directly,
the two-omission argument gives expansion rank at least $s/4$
on the counted columns. This equals the rank of the full stack
because the embedding matrix of the power basis is invertible.
For every odd $a$ in our support, a locator equation $F$ yields
the equation $(\sigma_a F)(Z_1^a,\ldots,Z_s^a)=0$ at the lifted
tuple. Its degree is at most $sh$ and its logarithmic gradient
is $a$ times the conjugate block. The rank just proved supplies
$r$ independent columns. The same [isolated-root count](dyadic-gradient.md#short-powers-and-jacobian-rank)
and the same incidence count give (8) with these two changes.

For $\rho=k/n$ we now have
\[
 x=1-\frac{\eta}{(1-\rho)M}
 \le\frac{2(s+1)}n+\frac{48s^2}M\le1/128,\qquad s/n\le1/128.
\]
In particular $\eta>0$. We allow the two reciprocal powers to
grow with $s$. By Bernoulli's inequality
$(1-1/128)^{32}\ge3/4>1/2$, so
$(1-x)^{-s}(1-s/n)^{-s}\le2^{s/16}$. The second term of the list
bound divided by $P$ is at most
\[
 \frac{n}{k+1}(1-x)^{-s}(1-s/n)^{-s}
    \binom sr\left(\frac{sh}{\rho M}\right)^r
 \le 16\cdot 2^{s/16}\left(\frac{768}{4096}\right)^r
 \le 16\cdot2^{-3s/16}.
\]
Here $\binom sr\le(3s/r)^r$ and $r\ge s/8$. The first term divided
by $P$ remains at most $2^{-s}$ since $n\ge512(s+2)^2$. Their
sum is at most $2^{-s/8}$, proving (1).

Take $s$ of order $J^{3/14}/(\log J)^{9/14}$ with a sufficiently
small constant. This gives the stated asymptotic saving. In (2)
the lower endpoint implies $J\ge n/64$ for large $n$ by the
[same binomial lower bound](dyadic-boxes.md#4-explicit-scales).
Thus (1) gives safety at $k+2$ hits. The common constant coefficient
construction on $(k+1)$-sets gives at least $P$ words one step
later and proves (2).

## 5. Checks and scope

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/DyadicSpectralRank.lean)
proves the implication from the weight bounds, trace comparison and
sixth moment to half the rank, as well as the dyadic shell inequality.
The construction of those inputs, the character estimates and the
list argument remain written.

The [integer verifier](../../../scripts/probes/probe_dyadic_sixth_moment.py)
checks the sixth moment in finite examples without evaluating
complex roots. Let $w(a)$ count the ordered pairs yielding the odd
integer $a$ in Section 2, $N=H^2/2$, and let $c$ be the threefold
multiplicative convolution of $w$ modulo $M$. By orthogonality,
\[
       \sum_{\chi\ne1}|\widehat\mu(\chi)|^6
                   =\frac{D\sum_a c(a)^2}{N^6}-1 .
\]
The check separates the primitive contributions by differences of
counts at opposite lifts modulo each $q$, and tests 127 choices
of $M,H$. For example, for $M=4096$ and $H=256$, (3) holds through
$s=36$ and its premise fails at 37. This example concerns block
rank only. It does not meet the parameters for (1).

~~~sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/DyadicSpectralRank.lean
python3 -B -O scripts/probes/probe_dyadic_sixth_moment.py
~~~
