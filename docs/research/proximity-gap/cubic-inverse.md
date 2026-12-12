# Which locators have the same cubic remainder?

The [negative-doubling construction](new-quotient.md) fixes the number
of selected ancestors of each leaf. The [size bounds](new-quotient-limits.md)
suggest pooling many different path vectors. In characteristic zero
this is impossible at fixed size. In finite fields the obstruction
can fail even at sixteen sites.

## Statement

Let $N=2^d$ with $d\ge2$, $m=N/2$, $\zeta$ of order $N$, and
$T\subseteq\{1,\ldots,N-1\}$. Write $v_T(i)$ for the number of
selected ancestors of odd $i$, counting the leaf itself. Put
$V_T=\sum_{i\ {\rm odd}}v_T(i)$ and $S_T$ equal to the sum of
the exponents of all expanded parents with multiplicity, modulo $N$.
For two sets of the same size in characteristic zero the following
conditions are equivalent.

1. Their locators agree modulo $Y(Y^3-1)$.
2. Their locators agree modulo $Y^3-1$.
3. Their path vectors and phases $(v_T,S_T)$ are equal.

This is a written result. Its only analytic input is classical
Dirichlet character theory.

## Why the primitive cube root distinguishes the paths

Use the complex embedding of the cyclotomic field, with $\omega$
a primitive cube root of unity. Put $G=(\mathbf Z/N\mathbf Z)^\times$
and $f(i)=\log|\omega-\zeta^i|$. The matrix $(f(ai))_{a,i\in G}$ has
kernel exactly the constant vectors. To see this, it sends the column
of a character $\chi$ to the column of $\chi^{-1}$ multiplied by
$F_\chi=\sum_i\chi(i) f(i)$. We check the multipliers.

The principal multiplier vanishes since
$\prod_i(\omega-\zeta^i)=\omega^m+1$ has absolute value one.
For the other characters we use the
[primitive character formula](https://people.math.harvard.edu/~elkies/M229.22/l1x.pdf)
and [nonvanishing at one](https://kskedlaya.org/ant/chap-lfunc.html).
For a primitive nonprincipal even character $\psi$ of conductor $r$,
$$
 \sum_{a\bmod r} \psi(a)\log|1-\exp(2\pi i a/r)|
      =-\tau(\psi)L(1,\overline{\psi})\ne0,
$$
where the sum is over units. Indeed expand the logarithm with
a radial parameter below one, sum its cosine series using the
primitive Gauss sum identity and evenness, then let the parameter
increase to one. The Gauss sum has absolute value $\sqrt r$.
Changing the primitive root multiplies the sum by a nonzero
character value. Inflating the modulus by a power of two when
$r$ is even preserves nonvanishing. The two lifts of every unit
from level $r$ to $2r$ contribute factors with product
$1-\exp(2\pi i a/r)$, and iteration gives the claim.

For a nonprincipal even character $\chi$ on $G$, let
$g(i)=\log|1-\zeta^i|$. Multiplication gives
$f(i)+f(-i)=g(3i)-g(i)$. Thus
$$
 2F_\chi=(\chi(3)^{-1}-1)\sum_i\chi(i)g(i).
$$
The sum is nonzero by the preceding formula and descent to the
conductor. Also $3$ generates $G/\{\pm1\}$. Indeed for $d\ge3$
the identity $v_2(3^{2^j}-1)=j+2$ for $j\ge1$ follows by squaring
from $j=1$, and no power of $3$ is $-1$ modulo eight. This gives
order $2^{d-2}$ modulo sign. At $d=2$ there is no nonprincipal
even character. Hence $F_\chi\ne0$.

For odd $\chi$, multiply by the nonprincipal character modulo three
using the Chinese remainder theorem. The result is even and has
conductor $3\cdot 2^s$ with $s\ge2$. Choose $\zeta/\omega$ as the
primitive root of order $3N$. The logarithmic character sum over
units modulo $3N$, partitioned by residues $1,-1$ modulo three,
equals $\sum_i\chi(i)(f(i)-f(-i))=2F_\chi$. This too is nonzero
by descent. The character columns span, proving the kernel claim.

## Recovering the phase

Let $t=|T|$. The expansion identity now reads
$$
 L_T(Y)\equiv(-Y)^{V_T-t}\zeta^{S_T}
 \prod_{i\ {\rm odd}}(Y-\zeta^i)^{v_T(i)}\pmod{Y^3-1}.
$$
Equality at $\omega$ makes the product of primitive factors to the
powers $v_T-v_U$ a root of unity. Apply all automorphisms fixing
$\omega$ and mapping $\zeta$ to $\zeta^a$, then take logarithms of
absolute values. The kernel calculation gives $v_T-v_U=c\mathbf1$.
At $1$ the ratio of absolute values is $2^c$, forcing $c=0$.
At fixed size this also fixes the number of expansions. Cancellation
at $1$ then recovers the phase. Conversely matching size, paths and
phase give the same cubic remainder by the expansion identity.
Tracking the sum of exponents in each replacement yields
$$
 L_T(0)=(-1)^{V_T}\zeta^{2S_T+\sum_i i v_T(i)}.
$$
This proves the equivalence. The implication from matching signatures
to equal joint remainders works in every characteristic admitting
$\zeta$.

## Why the inverse needs a field hypothesis

In $\mathbf F_{17}$ take $N=16,\ \zeta=3$ and
$T=\{6,7,9,10,11\}$, $U=\{3,5,8,12,15\}$. In increasing odd-leaf
order the vectors are $(0,1,1,1,1,2,1,0)$ and $(1,3,2,2,1,2,1,3)$.
Yet $L_T-L_U=3(Y^4-Y)$. The
[exact verifier](../../../scripts/probes/sponsor_ceilings/cubic_inverse.py)
enumerates every subset at $N=8,16$ using $\mathbf Z[Z]/(Z^{N/2}+1)$.
At $N=16$ it finds 32,658 classes indexed by size and joint remainder,
with largest population three. Reduction to $\mathbf F_{17}$ gives
32,370 classes. For the tested primitive roots over $\mathbf F_{97}$,
$\mathbf F_{257}$ and $\mathbf F_{65537}$ the 32,658 classes survive.

For fixed size $t$, if a nonzero remainder coefficient of a difference
becomes zero after reduction, the prime divides its nonzero algebraic
norm. Each conjugate has absolute value at most $2^{t+1}$ by the
coefficient sum of the two products. Hence $p>2^{(t+1)N/2}$
suffices for transfer. There is a small unconditional improvement
when the joint remainder agrees. Inverting $\zeta$ sends
$L_T(Y)$ to $L_T(0)^{-1}Y^t L_T(1/Y)$, so equality at zero and
modulo $Y^3-1$ survives inversion. Thus the nonzero coefficient
vanishes at both reduced roots $\zeta,\zeta^{-1}$. These are
distinct roots of the separable dyadic cyclotomic polynomial modulo
the odd prime. Multiplication by the coefficient on the integral
cyclotomic ring has nullity at least two modulo $p$, by the Chinese
remainder theorem. Its determinant is divisible by $p^2$.
Consequently $p>2^{(t+1)N/4}$ already suffices. Even the improved
exponent is $17,024$ for $N=512,t=132$. This does not settle
the inverse question on the sponsor fields.
