# The full phase on the second named prime

At $n=2^{30}, k=2^{29}$ over
$p_2=730750818665451459101842416358141509841924915201$, every
multiplicative coset of order $n$ admits a received word with at
least **2,147,508,716** messages at **494,927,054 errors** or fewer.
This exceeds the budget $2^{31}$ by 25,068 and lowers the
[previous first-failure ceiling](named-cubic-opposite.md) by one.
It works at every positive interleaving width.

The question of which data survive a change of nodes was motivated
by [rational transport in OpenAI's *The abc conjecture*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L2638-L2652).
Here an odd change of generator acts exactly on exponents modulo
128. We retain that action throughout the count. No result from the
preprint is used. In particular the dyadic substitution $X\mapsto X^h$
has nonzero derivative at every grid site and supplies no extra
multiplicity.

## Fix the phase before selecting labels

Normalize to $\mu_n$, put $h=2^{23}$ and fix a primitive 128th root
$\zeta$. Use the [paired negative-doubling tree](named-cubic-opposite.md#two-trees-on-the-same-support)
with 68 selected exponents $T$ outside $0,64$ and three selections
on every path to an odd leaf. Write $L_T(Y)=\prod_{j\in T}(Y-\zeta^j)$.
If $S$ is the sum modulo 128 of expanded exponents with multiplicity,
the 124 expansions give
$$
 L_T(Y)\equiv(-Y)^{124}\zeta^S(Y^{64}+1)^3\pmod{Y^3-1},
 \qquad L_T(0)=\zeta^{2S}.
$$
In particular fixing $S=64$ fixes the entire remainder modulo
$D(Y)=Y(Y^3-1)$. The earlier count sorted labels by their combined
populations at $S=0,64$ before choosing a phase. Sorting at $S=64$
alone changes which labels receive sites.

Number heights from one at the leaves to six at the pair $(32,-32)$.
For first exponent $c2^{i-1}$ with $c$ odd, use child multipliers
$-1$ and $2^{8-i}-1$ on $c$. The resulting exponents differ by
64 and have parent $c2^{i-1}$ under negative doubling. The phase
contribution of selecting the first exponent, divided by two,
equals $cw_i\bmod64$, where
$$
 w_i=\begin{cases}
 0&i=1,\\
 2^{i-2}&i\text{ even},\\
 32&i>1\text{ odd}.
 \end{cases}
$$
Indeed the full expansion weight is zero at leaves. At an internal
node add its exponent to the two child weights. At even heights
this gives the exponent itself modulo 128. At odd internal heights
the two child exponents sum to 64 minus the parent exponent.
Odd $c$ preserves 32 modulo 64. This term disappeared when the
half phase was reduced modulo 32.

For each ordered difference vector keep counts indexed by both
oriented path sums, size, root occupancy, normalized half phase
$e$ and sign $\sigma$. The phase is normalized by dividing out
the subtree's odd factor $c$. At a leaf with bits $a,b$ the state
is $(a,b,a+b,a+b,0,b)$. Join children with equal path sums in each
orientation. Add the new bits $a,b$ to those sums, add $a+b$ to
the combined size and record occupancy $a+b$. For child occupancies
$r,s$ the new entries are
$$
 \Delta=r-s,\qquad
 e=(a-b)w_i-e_L+(2^{8-i}-1)e_R\pmod{64},\qquad
 \sigma=\sigma_L+\sigma_R+b+r\pmod2.
$$
Multiply populations for each choice and add contributions to the
same state. The [opposite-value identity](named-cubic-opposite.md#the-sign-at-the-opposite-site)
then fixes $L_T(-1)$ for each signed label $(\Delta,\sigma)$ at the
chosen phase, with $\Delta$ denoting the whole ordered vector.
Different labels need not give distinct values.

Discard costs $\sum|\Delta_v|>4$, sizes above 68 and path targets
that cannot reach three with the remaining ancestors. Identical
subtree tables at equal cost can be stored with the number of
vectors giving the table. At the root match the prescribed size
and phase using $e_L=(a-b)16+3e_R-32\bmod64$. At least one child
has cost at most two. The [integer verifier](../../../scripts/probes/named_pole_transport.py)
keeps these smaller-cost tables and checks both orders of unequal
children. A grouped table paired with itself contributes the square
of its multiplicity, since the two positions are independent.

At path sums $(3,3)$, size 68 and $e=32$, there are 38,170 nonempty
signed labels of total population 4,507,587,942. The largest contains
1,431,388 supports. Taking the 10,237 largest labels gives the
claimed 2,147,508,716 supports.

## One word for every selected label

Choose one representative locator $R$ and a monic polynomial $H$
vanishing simply on all but one of the $h$ sites above $1$, of degree
$h-1$. For each retained support put
$$
 Q_T=(R-L_T)/D,\qquad P_T(X)=H(X)Q_T(X^h).
$$
The common remainder ensures divisibility. Monicity gives
$\deg Q_T\le63$, so $\deg P_T\le64h-1$. Distinct supports give
distinct messages.

Off the fibres above $1,-1$ receive $H(x)R(x^h)/D(x^h)$, defined
because the only cube root of unity in $\mu_{128}$ is $1$.
Receive zero on the common roots of $H$ and any value at the
remaining pole site. Above $-1$ give each selected label 819
disjoint sites, possible since $10237\cdot819=8384103\le8388608$.
At each assigned site receive the common value
$H(x)(R(-1)-L_T(-1))/D(-1)$ for that label. Fill unused sites
arbitrarily. Each message has at least
$68h+(h-1)+819=578814770$ agreements. Scaling the input variable
transfers the result to every coset and repeating the row suffices
for any positive width.

Run the verifier with assertions enabled.

    python3 -B scripts/probes/named_pole_transport.py

It compares the full-phase histograms against 3,853 explicit supports
at order 32 before computing the production count. This is a written
construction with exact counts. The earlier Lean budget check
covers the coarser phase. Optimality and the unrestricted first
failure remain open here.
