# Stabilizer punctures over all prime fields admitting the grid

Take $n=2^l$, $k=n/a$ with $a\in\{2,4,8,16\}$, and any prime
$p\equiv1\pmod n$. Write
$$
 P=\binom n{k+1}/n,\qquad J=\min\{n,\log_2 p\},\qquad
 L=\log_2 J .
$$
On every multiplicative coset of size $n$, uniformly over all centres
and positive interleaving widths, the largest joint list satisfies
$$
              L_{\rm list}(k+2)
          \le 1+P\,2^{-\Omega(L^2/\log_2 L)} .              \tag{1}
$$
This is an asymptotic written result as $n$ grows. It includes every
admissible prime since $J\ge l$. When $p$ grows polynomially in
$n$ the saving over $P$ exceeds every power of $\log n$, though
the bound remains much larger than the prize budget. For
$\log_2 p\ge n^\delta$ with fixed $\delta>0$ it recovers the
$\Omega_\delta(l^2/\log_2 l)$ exponent.

Use [stabilizer descent](dyadic-stabilizer-punctures.md) with
$s\ge2$, $M=2^v\mid n$, $v\ge3$, $b=n/M$, and
$$
 R=(s+1)!\prod_{i=0}^s\binom si,\quad
 V=(4s+1)^s,\quad h=\lfloor(s-1)/2\rfloor,\quad
 Q=(v+1)2^s s^{3s}.
$$
Take $m=M/8$. If $p>R^{M/4}$, $k+2>V$ and $m\ge s+V$, then
$$
 L_{\rm list}(k+2)\le 1+
 \frac{8 Q^{s+1} M^h\binom n{k+s+1}}
      {(k+2-V)(m)_{s-1}(m-s+1-V)}.                           \tag{2}
$$
Here $(m)_i$ is the falling factorial.

Indeed, set aside at most one candidate with fewer than $(n-k)/2$
errors. Each other candidate has at least $n/4$ errors. If $u$ of
the $b$ small cosets have at least $m$ errors, then
$$
               n/4\le u M+(b-u)M/8,
$$
so $u\ge b/7\ge b/8$. In each of these cosets fix a separate pool
of $m$ errors. The omitted-hit argument in the linked proof gives
at least $(k+2-V)(m)_{s-1}(m-s+1-V)$ incidences per pool. These
counts add since the coset is part of the column label. Each of
the $b\binom n{k+s+1}$ columns has at most $Q^{s+1}M^h$ retained
tuples by the same determinant lift and dyadic count. The factor
$b$ cancels, giving (2).

For large $n$ put $s=\lfloor L/(100\log_2 L)\rfloor$ and let $M$
be the largest power of two at most $J/(3s^2)$. It divides $n$ and
$L-\log_2(6s^2)<v\le L$. Since $\log_2 R\le3s^2$, we have
$\log_2(R^{M/4})\le J/4<\log_2 p$. Eventually
$V\le J^{1/8}$, $k+2-V\ge n/32$ and $m-s+1-V\ge M/16$.
Using $\binom n{k+s+1}/\binom n{k+1}\le16^s$, the ratio to $P$
of the second term in (2) is at most
$$
                256 Q^{s+1} 256^s M^{h-s}.
$$
Its base-two logarithm is at most
$(3/100-1/2+o(1))sL$, by $v/L\to1$ and
$\log_2 Q=\log_2(v+1)+s+3s\log_2 s$. This proves (1).
