# Equality in the prime-length binary quadratic residue bound

Let $p\equiv\pm1\bmod8$ be prime and let $s$ be the minimum distance of either binary quadratic residue code of dimension $(p+1)/2$. The [projection bound](paley-local-degree.md) gives $(s+1)^2\ge2p+2$. Here we prove
$$
   (s+1)^2=2p+2\quad\Longleftrightarrow\quad p\in\{7,17,31,71\}.
$$
Consequently for $p>71$,
$$
   (s+1)^2\ge
   \begin{cases}
     2p+14 & (p\equiv1\bmod8),\\
     2p+18 & (p\equiv7\bmod8).
   \end{cases}                                                       \tag{1}
$$

The proof uses the first coefficients **after** the gap in the projection polynomial. Two terms that can cancel at every nonsquare slope must have the same coefficient. This gives restrictions on ordinary moments in every affine chart. A fourth-order differential identity then rules out large equality cases. The argument below is a written proof. The [finite checks](../../../scripts/probes/probe_paley_odd_directions.py) include the equality witnesses.

## All occupied charts

Use the notation of the [binary code argument](paley-local-degree.md#the-binary-codes-and-their-odd-minimum-words). We may take a minimum support $S$ of odd size $s$ with $A\mathbf1_S=\epsilon\mathbf1$, where $\epsilon=(p-1)/2\bmod2$. In particular for every nonsquare $t$ and every $b$, the number of pairs $x,y\in S$ with $x+ty=b$ is odd.

The same property holds after sending any point of $S\cup\{\infty\}$ to infinity. Indeed for $a\in S$ the new finite set is
$$
                 S_a=\{0\}\cup\{1/(a-x):x\in S,\ x\ne a\}.
$$
Put $q=\mathbf1_Q$, $n=\mathbf1_N$, and $g(x)=1/(a-x)$. For $u\ne a$ sum $q(g(u)-g(x))=q(u-x)+n(u-a)+n(x-a)$ over $x\in S\setminus\{a\}$. This identity also holds at $u=x$ in characteristic two. The $n(u-a)$ contributions cancel in pairs. Adding $q(g(u))=q(u-a)+\epsilon$ gives $\sum_{x\ne a,\ x\in S}n(x-a)$, independent of $u$. At zero the answer is $\sum_{x\ne a,\ x\in S}q(x-a)$, the same by even cardinality. Hence the new indicator again has constant image under $A$. Translations preserve the property as well.

Assume equality. The case $s\ge13$ will lead to a contradiction. All subsequent polynomial calculations are in $\mathbb F_p$. Write
$$
   h=(p-1)/2,\qquad r=(s^2-p)/2=h-s+1,\qquad \alpha=s/2\in\mathbb F_p .
$$

## What survives beyond the interpolation interval

For any of the finite sets above, still called $S$, let
$$
 H(U,V)=\prod_{x,y\in S}(1-xU-yV)^{1/2}=\sum_{i,j\ge0}c_{ij}U^iV^j .
$$
Use the unique formal square root with constant term one. At a nonsquare $t$, $H(Z,tZ)^2=(1-Z^{p-1})Q_t(Z)^2$ with $Q_t(0)=1$ and $\deg Q_t\le r$. Therefore in each total degree $r<n<2h$ the coefficient polynomial $\sum_j c_{n-j,j}T^j$ is divisible by $T^h+1$. Reducing modulo this polynomial and using symmetry gives
$$
 \begin{aligned}
   c_{ij}&=0 &&(i,j<h,\ i+j>r),\\
   c_{h+k,0}&=c_{k,h}=c_{h,k} &&(0\le k<h).
 \end{aligned}                                                       \tag{2}
$$

Define $L(z)=\prod_{x\in S}(z-x)$, $f(z)=z^rH(1/z,0)$, and let $R$ be the polynomial part of $f$ at infinity. The first line in (2) gives
$$
             f=R+c z^{1-s}+O(z^{-s}),\qquad c=c_{h,0}.
$$
Since $r=\alpha s$ in the field, $Lf'-\alpha L'f=0$. Comparing polynomial parts yields
$$
              LR'-\alpha L'R=hc.                                    \tag{3}
$$
If $c=0$, comparing logarithmic residues at any root of $L$ forces its multiplicity in $R$ to be $s/2\bmod p$, of least nonnegative representative $(p+s)/2>r$. Thus $c\ne0$. Evaluating (3) and its derivative at $x\in S$ gives
$$
             R(x)L'(x)=c/s,\qquad
             R'(x)L'(x)=\frac{\alpha}{1-\alpha}\frac{L''(x)}{L'(x)}
                           \frac cs .                                \tag{4}
$$

## Two centered moments

Translate $S$ so $m_1=0$ where $m_i=\sum_{x\in S}x^i$. Take $k=2$ and then $3$, assuming all preceding positive moments vanish. Then
$$
 L=z^s-(m_k/k)z^{s-k}+\cdots,\qquad
 c_{h+k,0}=c\,m_k\frac{h/k-\alpha}{h+k}.                               \tag{5}
$$
The first expansion follows by Newton's identities. For the second, compare the coefficient of $z^{-k}$ in $L(f-R)'-\alpha L'(f-R)=-hc$. The two contributions are $-(h+k)c_{h+k,0}$ and $(h/k-\alpha)m_k c$.

Suppose $m_k\ne0$. Expanding to order $k$ in $T$ gives
$$
 [T^k]z^rH(1/z,T/z)=-\frac{m_k}{2k} f(z) S_k(z),\qquad
 S_k(z)=\sum_{x\in S}(z-x)^{-k}.
$$
Indeed the ratio to $f$ is the product of $(1-Ty/(z-x))^{1/2}$, whose formal logarithm through degree $k<p$ has zero lower coefficients. By (2) the coefficients of $z^{-j}$ for $1\le j<s+k-1$ in $f S_k$ vanish. They also vanish in $R S_k$, since $(f-R)S_k$ starts at $sc z^{1-s-k}$.

Thus for any monic $P$ of degree $s+k-2$, the coefficient of $z^{1-s-k}$ in $R S_k$ equals $[z^{-1}]P R S_k$. By partial fractions this is $\sum_{x\in S}(PR)^{(k-1)}(x)/(k-1)!$. Restoring the contribution $sc$ and using $c_{h,k}=c_{h+k,0}$ in (5) yields
$$
        s+\frac1c\sum_{x\in S}\frac{(PR)^{(k-1)}(x)}{(k-1)!}
                      =\frac{2(ks+1)}{2k-1}.                         \tag{6}
$$

For $k=2$ take $P=L$. By (4) the left side is $s+1$, forcing $s=1$ in the field, impossible. Hence $m_2=0$.

For $k=3$ take $P=zL$. Put $\ell_x=L''(x)/(2L'(x))=\sum_{y\ne x,\ y\in S}1/(x-y)$. Pairing terms gives $\sum_x x\ell_x=s(s-1)/2$. From (4),
$$
 \frac{(zLR)''(x)}2=\frac cs\left(1+\frac{s+2}{2-s}x\ell_x\right).
$$
Thus (6) gives $s+1+(s+2)(s-1)/(2(2-s))=2(3s+1)/5$. Clearing denominators gives $7s^2-5s+2=0$. Since $s^2+2s-1=0$ in the field, we get $19s=9$. But $19^2(s^2+2s-1)-(19s-9)(19s+47)=62$, impossible for our prime. Hence $m_3=0$.

## The fourth derivative

At each $a\in S$ let $b_a$ be the mean of $S_a$. Its second and third centered moments vanish by the preceding argument. Newton's identities in degrees one through three now give
$$
        \frac{L(a+t)}{t L'(a)}
            =\prod_{y\in S_a}(1+yt)=(1+b_a t)^s+O(t^4).
$$
Consider
$$
 J=LL^{(4)}-\frac{4(s-2)}{s+1}L'L'''
                     +\frac{3(s-1)(s-2)}{s(s+1)}(L'')^2.
$$
Substituting $L(a+t)/L'(a)=t+sb_at^2+\binom{s}{2}b_a^2t^3+\binom{s}{3}b_a^3t^4+O(t^5)$ cancels both the constant and the linear coefficient of $J(a+t)$. Consequently $L^2\mid J$, and $\deg J\le2s-4$ forces $J=0$.

In the centered original chart write $L=z^s+u z^{s-k}+\cdots$ with $u\ne0$ and $4\le k\le s$. This term exists since $L$ has distinct roots. The coefficient of $z^{2s-4-k}$ in $J$, obtained by differentiating these two terms, is
$$
               u(k+1)k(k-1)\left(k-2-\frac{4(s-2)}{s+1}\right).
$$
Thus $k=6-12/(s+1)=-6s$ in the field, using $(s+1)^2=2$ there. But $0<6s+k\le7s<(s^2+2s-1)/2=p$ for $s\ge13$. This contradiction completes the exclusion.

## Sharp examples and rounding

For smaller odd $s$ the formula $p=(s^2+2s-1)/2$ leaves only the four primes below. The candidate $s=9$ gives $49$. In the notation of [the two binary codes](paley-local-degree.md#the-binary-codes-and-their-odd-minimum-words), evaluating the binary convolution gives the indicated membership. The lower bound then certifies minimality.

| $p$ | $s$ | Finite support | Code |
|---|---|---|---|
| 7 | 3 | $1,2,4$ | $\mathcal D'$ |
| 17 | 5 | $0,1,4,13,16$ | $\mathcal D'$ |
| 31 | 7 | $0,1,3,5,13,15,25$ | $\mathcal D'$ |
| 71 | 11 | $0,1,5,7,23,25,33,35,44,54,57$ | $\mathcal D$ |

For $p\equiv1\bmod8$, $2p+2\equiv4\bmod16$, and an even square is zero or four modulo sixteen. For $p\equiv7\bmod8$ the direction $-1$ is nonsquare. The difference counts at $b$ and $-b$ coincide and are odd. Summing over one representative of each nonzero pair gives $s(s-1)/2\equiv(p-1)/2\equiv1\bmod2$. Thus $s\equiv3\bmod4$, so $(s+1)^2$ and $2p+2$ are both divisible by sixteen. These observations prove (1).

## An application to unrestricted sets of roots

Let $E\subset\mathbb F_p$ have $1\le k=|E|<s$, and $f=\mathbf1_E$. Then
$$
       \left|\sum_{t\in\mathbb F_p}\chi\left(\prod_{x\in E}(t-x)\right)\right|
                   \le p-2s-(k\bmod2).                                \tag{7}
$$
For either binary constant $c$, put $g=Af+c\mathbf1$. Since $A^2=A$, $g$ belongs to $\mathcal D'$ and $g+f$ belongs to $\mathcal D$. Both are nonzero, as otherwise $f$ belongs to one of the codes. Both extended words have weight at least $s+1$, since every minimum word has odd weight. Let $e_c$ count the sites outside $E$ where $Af\ne c$. The sum of the two finite weights is $k+2e_c$, while the two infinity positions contribute at most $2-(k\bmod2)$. Hence $e_c\ge s-\lfloor k/2\rfloor$ for both $c$. Off $E$ the two parities of $Af$ are precisely the two signs of the product, up to a fixed exchange. This proves (7).

The bound gives information even for some $k$ where $(k-1)\sqrt p$ exceeds $p$. It still allows either sign on a prescribed small set of rows. The uniform [Paley discrepancy problem](paley-discrepancy-strategy.md) asks for cancellation there as well.
