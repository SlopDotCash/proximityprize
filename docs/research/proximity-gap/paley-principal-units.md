# Progression offsets and principal units

The [common-frequency argument](paley-common-frequency.md) bounds
an operator using the sum over all residue classes. The required
classes actually have a fixed residue modulo one denominator.
Keeping that restriction through the rational approximation step
removes a factor of $v^{1/4}$ from the norm bound.

Assume the [same all-modulus Dirichlet nonvanishing input](paley-short-twisted-intervals.md#analytic-input-and-verification-scope).
It is also implied in the open critical strip by the
[finite-order corollary in the December Dedekind manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex).
This is a written conditional argument. The external proofs have
not been kernel-checked here.

## The improved estimate

For positive $v,a,b<p$, $(a,b)=1$, $|c|\le p/2$ integral,
$1\le m,n\le p$ and $X=\max(|c|,vam,vbn)$, we have for every
fixed $\xi>0$
$$
 \|(\chi_p(c+vai-vbj))_{0\le i<m,\ 0\le j<n}\|
                      \ll_\xi p^\xi(Xmn)^{1/4}.                     \tag{1}
$$
This is the Euclidean operator norm at the original prime.
Divide $c,v$ by their common divisor first. This costs a constant
sign and only decreases $X$. We may assume $X<mn$, since otherwise
the bound is trivial.

### A character for the rational phase

For $v\mid N$ and $(c,v)=1$, write $N=N_0N_1$ where $N_0$ is
the largest divisor supported on primes of $v$. In particular
$v\mid N_0$, $(v,N_1)=1$. For every integer $A$ there is a
Dirichlet character $\eta$ modulo $vN_0$ such that, whenever
$k\equiv c\bmod v$,
$$
           \eta(k+Nh)/\eta(k)=e(Ah/v),\qquad h\in\mathbb Z.          \tag{2}
$$
For $v=1$ use the trivial character. Otherwise the principal units
$1+N_0t\bmod vN_0$ form a subgroup isomorphic to the additive
group modulo $v$, since $N_0^2=0$ in the residue ring. On them set
$$
          \eta(1+N_0t)=e(Ac\,\overline{N_1}t/v),
$$
where the inverse is modulo $v$. Extend this character to the whole
unit group by finite abelian duality. Both $k$ and $k+Nh$ are
units and their quotient in the order of (2) is
$1+N_0N_1h\overline c\bmod vN_0$. This proves (2). Consequently
$e(Ak/(vN))/\eta(k)$ is constant on each class modulo $N$ above
$c\bmod v$. The same character works on all those classes, even
when $v$ and $N/v$ have prime factors in common.

### Choosing the denominator

Use the notation of the [local second moment](paley-common-frequency.md#the-local-second-moment),
$$
 T=vab,\quad W=2v\max(am,bn),\quad Y=\max(W,|c|),\quad
 L=\lceil\min(m/b,n/a)\rceil .
$$
We still have $m>b$, $n>a$, $TL\le W$ and $2vmn\le WL\le4vmn$.
Now $Y\le2X<2mn\le WL/v$. The required symbols $F_z$ all have
$z\equiv c\bmod v$. We prove for every interval $I$ of length $1/L$
$$
        L\int_I\sum_{z\bmod T,\ z\equiv c\bmod v}|F_z(\theta)|^2\,d\theta
                            \ll_\xi p^\xi\sqrt{YWL/v}.               \tag{3}
$$
Apply Dirichlet approximation to $v$ times the center of $I$ with
$Q=\sqrt{WL/(vY)}\ge1$. Thus the center has the form
$$
   A/(vq)+\beta,\qquad 1\le q\le Q\le\sqrt L<p,\quad
                       q|\beta|\le 1/(vQ).
$$
Refine each class into $q$ classes modulo $N=Tq$. The rational phase
is $e(Ak/(vN))$, so (2) absorbs it into $\eta(k)$ up to a constant
of modulus one on each refined class. Cauchy–Schwarz costs $q$ in
the squared norm. **Only now** enlarge the refined sum of squares
to all classes modulo $Tq$, retaining $\eta$.

Split signs and group by $g=(k,Tq)$ as in the
[Parseval step](paley-common-frequency.md#refining-all-the-residue-classes-together).
Writing $k=\pm gj$, a vanishing character factor on $g$ contributes
nothing. Otherwise the characters on $j$ are
$\chi_p\eta\psi$ with $\psi$ modulo $Tq/g$. They are nonprincipal
by the Chinese remainder theorem, since $p\nmid vTq$. Their moduli
are polynomial in $p$. The localized Mellin bound (4) there and
$\sum_{g\mid Tq}1/g\ll\log(2Tq)$ give the bound in (3) with the
scale
$$
       qY+q|\beta|WL\le QY+WL/(vQ)=2\sqrt{YWL/v}.
$$
Apply the [same vector estimate](paley-common-frequency.md#recovering-the-operator)
to just the required symbols. The squared norm is
$O_\xi(p^\xi\sqrt{YWL/v})=O_\xi(p^\xi\sqrt{Xmn})$, proving (1).

## How many shifts does this give?

Consider the kernel $\chi_p(s+i-\lambda j)$ at equal lengths $H$.
Write $|u|_p$ for least absolute residue and take a reduced
$\lambda=a/b$ of minimum $r=\max(|a|,b)$, with $b>0$. In the
range $p^\epsilon\le H\le p^{1/4}$ take $H\le Z\le H^2$.
The arithmetic test is that some multiplier $t\ne0$ satisfies
$$
             \max(|ts|_p,H|t|_p,H|t\lambda|_p)\le Z .               \tag{4}
$$
Such a multiplier gives relative norm $O_\xi(p^\xi(Z/H^2)^{1/4})$.
Indeed the two signed steps are, up to a common sign, $vb,va$
for an integer $1\le v\le Z/(rH)$. To see this take signed
representatives $u,w$ of $t,t\lambda$, so $r\le Z/H$. Since
$au-bw\equiv0\bmod p$ and $|au-bw|\le2H^2<p$ for large $p$,
the integer is zero and coprimality gives the claim. Reversing
indices to make steps positive can increase the offset bound to
$3Z$, which is harmless in (1).

Conversely each such $v$ with $|vbs|_p\le Z$ supplies a multiplier.
Put $V=\lfloor Z/(rH)\rfloor$, $D=\lfloor Z\rfloor$. If $V=0$
no offsets pass. Otherwise the exact count is
$$
           1+2\sum_{v=1}^V\#\{1\le d\le D:(d,v)=1\}.
$$
Indeed multiplication by $b$ permutes offsets, and different reduced
signed fractions in the box remain different modulo $p$ since
$2DV\le2H^3<p$ for large $p$. This count is $\asymp DV$.
The fraction of pairs sharing a prime divisor is at most
$\sum_{j\ge2}j^{-2}<1$.

At slope one and $Z=H^{2-\kappa}$, $0<\kappa<1/2$, this yields
$\asymp H^{3-2\kappa}$ offsets with a power saving. The previous
$vX\le H^2$ test covers at most $O(H^2\log(2H))$ offsets.
For odd $v\asymp V$, take the least positive $d$ congruent to
$-(v-1)p/2\bmod v$. Then $d\le V\le D$ and $(d,v)=1$. The
representative $((v-1)p/2+d)/v$ approaches $p/2$ in relative size.
Its reduced denominator exceeds $\sqrt H$ for large $p$, so it
cannot pass the previous test via any other lift. A competing
fraction would have denominator at most $\sqrt H$ and numerator
at most $H^2$, again forcing rational equality.

## Two centers chosen before the slope

Suppose $p^{1/6+\epsilon}\le H\le p^{1/4}$ and $0<\sigma<\epsilon$.
Take
$$
 Z=H^2p^{-\sigma},\qquad R=\lceil p^{1/2+\sigma}/H^2\rceil .
$$
For any $x=X_0/d$, $y=Y_0/d$ modulo $p$ with integers satisfying
$$
       1\le d\le Z/(RH),\qquad |X_0|+|Y_0|\le Z/R,
$$
the relative norm on $x+i-\lambda(y+j)$ saves a power for **every**
nonzero slope. For $r\le R$ put $t=db$ in (4) and use
$|bX_0-aY_0|\le Z$. For $r>R$ use the
[large difference-set estimate](paley-optimized-steps.md) since
$H^2\min(H,r)\ge p^{1/2+\sigma}$ and $H\le\sqrt p/3$ for large $p$.
This allows the centers to be fixed independently of the slope.

Even the enlarged test at slope one reaches only $O(H^3)$ offsets
in this range. It leaves arbitrary translations of short intervals
and unrestricted Paley discrepancy open.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPrincipalUnits.lean)
checks extension of the principal-unit phase on a finite unit group,
the translate identity and parameter balance. The
[exact probe](../../../scripts/probes/probe_paley_principal_units.py)
constructs 448 characters by extension one generator at a time and
checks 65,690 phase identities. At $p=65537$ and $H=8,16,32$ with
$Z=H^2/2$, the old and new offset counts are respectively
$(81,173),(321,1325),(1637,10097)$. These are counts of certificates.
The analytic estimate is written.
