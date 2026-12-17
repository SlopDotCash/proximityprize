# Large values of short character polynomials and dyadic lists

Fix any $0<\beta<5/23$. Use the notation of the
[sixth-moment argument](dyadic-sixth-moment.md). In particular
$n$ is dyadic, $p$ prime with $n\mid p-1$, $k=n/d$ with
$d\in\{2,4,8,16\}$, $P=\binom n{k+1}/n$ and $J=\min(n,\log_2 p)$.

**Result using an external theorem.** On every coset at every positive
width, for sufficiently large $J$ depending only on $\beta$,
\[
                    L(k+2)\le P\,2^{-\lfloor J^\beta\rfloor/8}.
                                                                    \tag{1}
\]
Consequently for all sufficiently large $n$ the list first failure
is exactly $n-k-1$ when
\[
           P\,2^{-c_\beta n^\beta}\le
              \lfloor p/2^{128}\rfloor<P                       \tag{2}
\]
for some $c_\beta>0$. This improves the exponent $3/14$ when
$3/14<\beta<5/23$. The proof uses
[Chen, Gupta and Li, Theorem 1.1, version 2](https://arxiv.org/pdf/2507.08296v2).
The [explicit elementary estimate](dyadic-sixth-moment.md) is
independent of this input. Neither result evaluates the named
length-$2^{30}$ instances.

## 1. A weighted estimate is enough

Take a fixed $\alpha>13/5$ and let $s$ tend to infinity. Use the
least dyadic $M\ge s^\alpha$, $D=M/2$ and
$H=2\lfloor M/(8192s)\rfloor$. Let $\mu$ be the triangular law on
odd exponents through $2H-1$ from
[the completion argument](dyadic-sixth-moment.md#2-a-triangular-distribution-on-short-odd-powers).
We show uniformly in all weights
$0\le w_\chi\le1$ with $\sum_\chi w_\chi\le s$ that
\[
                  \sum_{\chi\ne1} w_\chi |\widehat\mu(\chi)|^2=o(1).
                                                                    \tag{3}
\]
In (4) of the sixth-moment proof the weights of the normalized
blocks have exactly these bounds and the principal term is 1.
Hence the short powers give restricted rank at least $m/(1+o(1))$
for any full rank $m\le s$. In particular they give at least $m/2$
for all sufficiently large $s$.

Handle each primitive conductor $q\mid M$, $q\ge4$, separately.
There are $O(\log s)$ possibilities. If $q\le H^{3/2}$, the
sixth-power estimate at this conductor gives
\[
 s^2\sum_{\chi\ \mathrm{primitive}\bmod q}|\widehat\mu(\chi)|^6
 \ll s^2 (\log M)^8 H^{-3/2}
       =s^{7/2-3\alpha/2+o(1)}.
\]
The exponent is negative. By Hölder the contribution to (3) is
at most the cube root of this bound, since
$\sum w_\chi^{3/2}\le s$. We now assume $q>H^{3/2}$ and write
$K=q/H$. Thus $K^2>q^{2/3}$. Also
\[
                K^{12/5}\le q                                   \tag{4}
\]
for sufficiently large $s$, since
$q^{7/5}/H^{12/5}\le M^{7/5}/H^{12/5}\ll s^{12/5}/M$.

## 2. Squaring and positioning the polynomial

On the positive side of the completed sum separate the intervals
$0<t\le K$ and $2^{j-1}K<t\le 2^jK$ for $j\ge1$, truncated at
$q/2$. The negative side is identical for bounds, the sign giving
a character factor of modulus one. By (6) of the sixth-moment
proof the shell before the common factor $2/G$ has the form
\[
           4^{-j} S_j(\chi),\qquad
           S_j(\chi)=\sum_{t\le L} a_t\overline{\chi(t)},\qquad
           |a_t|\le1,\quad L=\min(2^jK,q/2).
\]
Its coefficients are independent of $\chi$ at this conductor.
The ordinary square $S_j(\chi)^2$ has length at most $L^2$
and coefficients bounded by $d_2(n)\le q^{o(1)}$. To see the
last bound, for each $\varepsilon>0$ use $e+1\le 2^e\le
\ell^{\varepsilon e}$ at primes $\ell\ge2^{1/\varepsilon}$,
and absorb the finitely many smaller primes into a constant times
$n^\varepsilon$.

Split the square into $O(\log q)$ blocks $N_0<n\le2N_0$ of dyadic
lengths, counting $n=1$ separately. A block starting below
$q^{2/3}$ must be moved before using the external theorem.
Multiply every index by the smallest positive odd integer $b$
with $bN_0\ge q^{2/3}$. This multiplies the value by
$\overline{\chi(b)}$, which has modulus one **for every character**
since $q$ is dyadic. For integral $N_0$ take $N=bN_0$ and insert zero coefficients
at the unused positions. For the singleton at $n=1$, use
$N=\lceil q^{2/3}\rceil$ and move the term to any odd index in
$(N,2N]$ instead. Hence in every case the same fixed coefficients
give a polynomial of length parameter
\[
                 q^{2/3}\le N\le 3(2^jK)^2.                    \tag{5}
\]
There is no character-dependent choice of indices.

## 3. Count large values

Here is precisely the external input. For a coefficient-bounded
polynomial on $(N,2N]$ with $N\ge q^{2/3}$, take one pair at time
zero for each primitive character at which its magnitude exceeds
$V$. Apply [Chen, Gupta and Li, Theorem 1.1](https://arxiv.org/pdf/2507.08296v2)
with $T=1$. The character distinctness gives the required separation.
For any divisor $q_1\mid q$ their bound in this specialization is
\[
 q^{o(1)}\left(
 N^2 V^{-2}
 +q(q_1^{-1/2}N^3+q_1^{1/3}N^2+N^{12/5})V^{-4}\right).
\]
Conjugating the primitive characters permutes them. Dividing by the
coefficient bound $q^{o(1)}$ and allowing a factor $O(\log q)$ in
the threshold only changes the prefactor to another $q^{o(1)}$.

By (4) take $q_1$ the largest power of two at most $K^{12/5}$,
so it divides $q$. By (5) all three terms inside the parenthesis
multiplying $q$ are $O(2^{6j}K^{24/5})$. Since
$|S_j(\chi)|^2=|S_j(\chi)^2|$, if this exceeds $V$ one block
must exceed $V/O(\log q)$. A union bound gives
\[
 \#\{\chi\text{ primitive}\bmod q: |S_j(\chi)|^2>V\}
 \ \le q^{o(1)}
 \left(2^{4j}K^4 V^{-2}+q\,2^{6j}K^{24/5} V^{-4}\right).       \tag{6}
\]
All lengths considered are polynomial in $q$.

For the weighted sum integrate the minimum of $s$ and this bound
over $V>0$. For $a>1$,
$\int_0^\infty\min(s,A V^{-a})\,dV=
(a/(a-1))s^{1-1/a} A^{1/a}$ by splitting at $(A/s)^{1/a}$.
Applying this separately to the two terms gives
\[
 \sum_{\chi\ \mathrm{primitive}\bmod q} w_\chi |S_j(\chi)|^2
 \ll q^{o(1)}
  \left(s^{1/2}2^{2j}K^2+
        s^{3/4}q^{1/4}2^{3j/2}K^{6/5}\right).
\]
Return to the completed sum by the triangle inequality in weighted
$\ell^2$. Both geometric series after multiplying the norms by
$4^{-j}$ converge. Including the two signs and $2/|G|=2/\sqrt q$,
the weighted second moment at this conductor is at most
\[
\begin{aligned}
 q^{o(1)}
 \left(s^{1/2}K^2/q+s^{3/4}K^{6/5}/q^{3/4}\right)
 &\ll s^{o(1)}
 \left(s^{5/2}/M+s^{39/20}/M^{3/4}\right).
\end{aligned}
\]
Indeed the two powers of $q$ after inserting $K=q/H$ are $1$
and $9/20$, so $q\le M$ suffices. The exponents of $s$ on the
right are $5/2-\alpha$ and $39/20-3\alpha/4$, both strictly
negative. Summing over conductors proves (3).

## 4. Return to the list

Given $\beta$ as in (1), choose $\alpha>13/5$ with
$(\alpha+2)\beta<1$ and take $s=\lfloor J^\beta\rfloor$.
Now $M\mid n$ for large $J$, since $M\le2s^\alpha=o(J)$.
With the [box parameters](dyadic-boxes.md#3-plug-the-estimate-into-the-gradient-proof)
we have $D\log_2(DQ)=O_\alpha(Ms^2)=o(J)$. This gives the
characteristic condition. Also $s^2/M=o(1)$, so the
[final list count](dyadic-sixth-moment.md#4-counting-lists)
applies with $h=2H$ and $r=\lceil s/8\rceil$.
This proves (1). In (2) the lower budget implies $J\ge n/64$ for
large $n$. Take, for example, $c_\beta=64^{-\beta}/16$.
Then (1) gives safety and the common constant coefficient
construction gives failure at the next error.

## Verification scope

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/DyadicCharacterExponents.lean)
checks the scale choice and the exponent comparisons, including the
balance of the three large-value terms and both conductor ranges.
The [exact probe](../../../scripts/probes/probe_dyadic_character_values.py)
checks 4,221 block placements, 987 divisor choices and 123 scale
examples. Neither check proves the external theorem, the character
analysis or the list reduction. The gain is asymptotic and does
not include the endpoint exponent $5/23$.

~~~sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/DyadicCharacterExponents.lean
python3 -B -O scripts/probes/probe_dyadic_character_values.py
~~~
