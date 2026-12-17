# Quadratically many conjugate-anchor pair products

Let $n=2^{30}$, $k=n/q$ and $D=k-1$. Use the
[packed message setting](list-power-classes.md#setting-and-bounds)
on any injective grid over a sponsor prime field, at every positive
interleaving width. Choose a common translation $b$ of degree at most
$D$ over $K=\mathbf F_p$ or $\mathbf F_p(T)$ and any conjugate anchors
$\alpha,\bar\alpha\in\mathbf F_{p^2}\setminus\mathbf F_p$. For distinct
messages with at least $A$ hits each on one arbitrary centre write
$$
 v_f=\frac{f-b-\alpha}{f-b-\bar\alpha},\qquad
 s_f=\operatorname{div}(v_f),\qquad d_f=\deg(f-b).
$$
Remove the messages with constant $f-b$, at most $\lfloor n/A\rfloor$
by disjointness of their hits. Let $S$ be the remaining set of geometric
divisors and $N$ the remaining number of messages. Assume $N>0$.
Since $v_f(\infty)=1$, equal divisors imply equal functions and hence
equal messages. Thus $|S|=N$ and $|S+S|$ counts products $v_fv_g$
modulo constants, allowing repetitions.

| Rate | Agreements $A$ | $\lvert S+S\rvert/N^2$ strictly above | Expansion bits |
|---:|---:|---:|---:|
| 1/2 | 549453857 | 0.15249 | 124 |
| 1/4 | 278921215 | 0.05240 | 122 |
| 1/8 | 142606335 | 0.006049 | 119 |
| 1/16 | 71303167 | 0.000081 | 113 |

These quadratic bounds hold for every such translation and anchor
pair, without a list-size hypothesis. The last column means
$|S+S|>2^t N$ when the original list exceeds $\lfloor p/2^{128}\rfloor$.
Each $A$ is one below the corresponding
[square-class test](list-square-classes.md). These are necessary
conditions, compatible even with the [quarter-rate over-budget
construction](new-quotient.md) at its actual agreement count. They
leave the unrestricted first-failure intervals open.

## Resampling at fixed product

Consider a nonempty sublist of size $M$ with divisor set $S_0$.
Draw two independent uniform messages $F,G$ from it. Conditional
on $Z=s_F+s_G$, draw a second independent representation $(F',G')$
with the same conditional law. Then
$$
 v_Fv_G=v_{F'}v_{G'},\qquad
 \Pr(F=F')=\frac{|S_0+S_0|}{M^2}.
$$
The equality of functions follows by evaluation at infinity.
A sum with $r$ ordered representations has probability $r/M^2$,
and its conditional coincidence probability is $1/r$ because the
first member determines the second.

Choose exactly $A$ hits for each message. At site $x$ let $h_x$ be
the fraction selecting it. Let $E_x$ mean that $F,F'$ both select
it or $G,G'$ both select it. Either event forces $F(x)=F'(x)$.
For the second, cancel the equal second factors in the product
identity and invert the fractional linear map. The two anchors
outside $K$ ensure that all grid values are finite and nonzero.

Conditional on $Z$, let $H$ be the selection probability for
$F$ and $C$ the probability that both $F,G$ select $x$.
Symmetry and independent resampling give
$\Pr(E_x\mid Z)=2H^2-C^2$. For $0\le C\le H$ the chord bound
$$
 \sqrt{2H^2-C^2}\ge\sqrt2 H-(\sqrt2-1)C
$$
follows by squaring. As $\mathbb EH=h_x$ and $\mathbb EC=h_x^2$,
Cauchy–Schwarz gives
$$
 \Pr(E_x)\ge(\sqrt2 h_x-(\sqrt2-1)h_x^2)^2
          \ge\beta(h_x),\qquad
 \beta(t)=2(t-\rho t^2)^2,\quad \rho=0.2929>1-1/\sqrt2 .
$$
Put $z=A/n$. The difference between $\beta(t)$ and its tangent at
$z$ is
$$
 2(t-z)^2\big((1-\rho(t+z))^2-2\rho z(1-\rho z)\big).
$$
The bracket decreases on $[0,1]$ and is nonnegative at one for
each row. Summing the tangent and using $\sum_x h_x=A$ proves
$$
 \mathbb E\sum_x\mathbf1_{E_x}\ge n\beta(z).                 \tag{1}
$$

## A fourth-moment estimate for each divisor coordinate

Let $X,Y$ be independent identically distributed real random
variables of finite support. Suppose $Z$ determines $X+Y$ and
$X'$ independently resamples $X$ conditional on $Z$. We prove
$$
 \mathbb E|X-X'|\le\gamma\,\mathbb E|X|,\qquad
 \gamma=1+\epsilon,\quad\epsilon=0.13096.                   \tag{2}
$$

It suffices to condition on $S_*=X+Y$ alone. Indeed the distance
is the integral of disagreement of the indicators above each real
threshold. Its conditional expectation there is twice the conditional
variance, whose mean can only decrease under refinement.

Draw $(X',Y')$ independently given $S_*$ with the same conditional
law as $(X,Y)$. Write $L$ for $\min(|X|,|Y|)$ on $XY>0$ and zero
elsewhere. Define $R$ similarly on $XY<0$. Use primes for the new
pair and put $d=\mathbb E|X|$, $J=\mathbb E R$.
Conditional exchangeability gives
$$
 \mathbb E|X-X'|=\tfrac12\mathbb E\max(|X-Y|,|X'-Y'|).
$$
Indeed after fixing the common midpoint and both absolute
displacements, averaging over the signs gives the larger displacement.
Now $|X-Y|=|S_*|+2(R-L)$ and $\mathbb E|S_*|/2=d-J$.
Since $LR=L'R'=0$,
$\max(R-L,R'-L')=R+R'-\min(R,R')-\min(L,L')$. Thus
$$
 \mathbb E|X-X'|-d=J-\mathbb E\min(R,R')-\mathbb E\min(L,L').
                                                               \tag{3}
$$

For $t\ge0$ let $v_t=(\Pr(X>t),\Pr(X<-t))$, $p_t=\Pr(|X|>t)$,
$i_t=\Pr(L>t)$ and $j_t=\Pr(R>t)$. Then
$i_t=\|v_t\|^2$, $i_t+j_t=p_t^2$ and $j_t\le p_t^2/2$ by
independence. In particular
$$
 \mathbb E\min(R,R')=\int_0^\infty\mathbb E\Pr(R>t\mid S_*)^2\,dt
 \ge \int_0^\infty j_t^2\,dt.
$$

### Pairing two thresholds

Put $w_t=\Pr(|S_*|>2t)$. Since $L>t$ implies $|S_*|>2t$,
apply $x^2\ge2\lambda x-\lambda^2$ to $\Pr(L>t\mid S_*)$ on
that event. This gives
$$
 \mathbb E\min(L,L')\ge\int_0^\infty(2\lambda_t i_t-\lambda_t^2w_t)\,dt.
$$
Choose $T\ge0$ so $p_t\ge\theta=0.182$ for $0\le t<T$ and
$p_t\le\theta$ for $t>T$. A cutoff of zero is allowed.
Set $a=0.282$, $b_0=0.05$, $c=(a+b_0)^2-a^2$ and
$\lambda_t=a+b_0\mathbf1_{t\ge T/2}$.

The full integral of $w_t$ is $d-J$. For the extra cost above
$T/2$ use
$$
 2\int_{T/2}^\infty w_t\,dt=\mathbb E(|S_*|-T)_+
 \le 2\int_T^\infty p_t\,dt +\int_0^T v_t\cdot v_{T-t}\,dt .
$$
To see this, first pay $(|X|-T)_++(|Y|-T)_+$ for the portions
above $T$. Opposite signs cost nothing more. On equal signs the
remaining excess is at most
$(\min(|X|,T)+\min(|Y|,T)-T)_+$. Its expectation on this event
equals the dot-product integral by measuring the overlap of the two
truncated lengths from opposite ends of $[0,T]$.

Pairing $t$ with $T-t$ now gives
$$
 \int_0^T v_t\cdot v_{T-t}\,dt
 =\int_0^T i_t\,dt-\int_0^{T/2}\|v_t-v_{T-t}\|^2\,dt
 \le\int_0^T i_t\,dt-\tfrac12\int_0^{T/2}(p_t-p_{T-t})^2\,dt .
$$
Consequently (3) minus $\epsilon d$ is at most the integral over
$t\ge0$ of
$$
 (a^2-\epsilon+c\mathbf1_{t\ge T})p_t+(1-a^2)j_t-j_t^2
 -(2\lambda_t-\tfrac c2\mathbf1_{t<T})i_t
$$
less $\frac c4\int_0^{T/2}(p_t-p_{T-t})^2\,dt$.
With $i_t=p_t^2-j_t$ the integrand increases in $j_t$ because
$2a-c/2>a^2$ and $2j_t\le1$. Substitute $i_t=j_t=p_t^2/2$.

Set $C=(1-a^2-2a+c/2)/2$,
$H(x)=(a^2-\epsilon)x+Cx^2-x^4/4$ and $\kappa=0.0026$.
For the paired part write $x=p_t$, $y=p_{T-t}$. The integrand
including the saving is bounded by
$$
 H(x)+H(y)-b_0y^2-\tfrac c4(x-y)^2
 \le H(x)-\kappa x+H(y)-b_0y^2+\kappa y+\kappa^2/c.
$$
On $[\theta,1]$ the verifier proves
$H(x)-\kappa x\le0.003900$ and
$H(y)-b_0y^2+\kappa y\le-0.004130$. Their sum absorbs
$\kappa^2/c$. For $0\le x\le\theta$ it proves
$H(x)+cx-(b_0+c/2)x^2\le0$ by removing a factor $x$.
This handles the remaining tail and proves (2).

The constant cannot be replaced by one. For masses
$(1,2,8,2,1)/14$ on $-2,-1,0,1,2$, conditioning on the sum gives
$\mathbb E|X-X'|/\mathbb E|X|=48329/46620$. The verifier also
checks a symmetric law on $[-24,24]\cap\mathbf Z$ with ratio
strictly between 1.095856 and 1.095857. These are scalar examples
and need not arise from geometric divisors.

## Anchor multiplicities and the order at infinity

Apply (2) to every coordinate of $s_F$ with $Z$ still the whole
divisor sum. The two anchor fibres are disjoint and each has degree
$d_F$, giving
$$
 \mathbb E\|s_F-s_{F'}\|_1/2\le\gamma\mathbb E d_F .
$$
Let $I(f,f')$ sum the common multiplicities of matching anchor
fibres, using the minimum at each point for each sign. Then
$\|s_f-s_{f'}\|_1/2=d_f+d_{f'}-I(f,f')$.
For $F\ne F'$ each common multiplicity forces at least that
multiplicity of a zero of $F-F'$ off the grid. Each $E_x$ gives
another distinct zero. Thus
$I(F,F')+\sum_x\mathbf1_{E_x}\le\max(d_F,d_{F'})$.
On the diagonal also $G=G'$, so at most $\min(n,2A)$ sites
contribute to the union. For sublist degrees in $[l,u]$, (1)
and the diagonal probability now imply
$$
 (u+\min(n,2A))\frac{|S_0+S_0|}{M^2}
 \ge n\beta(z)+\mathbb E\min(d_F,d_{F'})-\gamma\mathbb E d_F. \tag{4}
$$

At infinity write $v_f=1+c_f X^{-d_f}+\cdots$ with $c_f\ne0$.
The sum $Z$ determines $r=\operatorname{ord}_\infty(v_Fv_G-1)$,
possibly infinite. At threshold $t$ put $x=\Pr(d_F\ge t)$,
$H=\Pr(d_F\ge t\mid Z)$ and $P=\Pr(r\ge t)$.
Two degrees at least $t$ guarantee $r\ge t$, whereas just one
cannot. Two lower degrees require an equal degree with opposite
leading coefficients. For each opposite pair of masses $a,b$,
$2ab\le(a+b)^2/2$. Summing gives
$$
 x^2\le P\le P_*=x^2+(1-x)^2/2,\qquad
 \mathbb E[H\mathbf1_{r\ge t}]=x^2.
$$
Cauchy–Schwarz on the covariance with the indicator gives
$$
 \mathbb EH^2\ge x^2+\frac{x^2(x-P)^2}{P(1-P)} \qquad (0<P<1).
$$
For $x\le1/3$ use just $x^2$. For $1/3\le x<1$, $P_*\le x$,
and the correction decreases with $P$ up to $x$ since both
$(x-P)/P$ and $(x-P)/(1-P)$ do. Use $P_*$ there. These bounds
give $\mathbb EH^2-\gamma x\ge-0.2995$ by the polynomial checks
below, with $x=1$ immediate.

Alternatively, within each degree and opposite coefficient pair,
keep only the more populous side. This retains at least half and
forces $r=\min(d_F,d_G)$ on the retained set. Reapply the argument
to this sublist. Now $P=x^2$ gives $\mathbb EH^2\ge2x^2/(1+x)$,
so $\mathbb EH^2-\gamma x\ge-0.2324$.

The joint degree tail of $F,F'$ is $\mathbb EH^2$ by conditional
independence. Integrating and applying (4) gives
$$
 \frac{|S_0+S_0|}{M^2}\ge
 C(l,u;\eta)=\frac{n\beta(z)-\epsilon l-\eta(u-l)}{u+\min(n,2A)}
$$
with $\eta=0.2995$ generally or $0.2324$ after selection.

## Combining degree intervals

Use the following endpoints in thousandths of $D$. Take consecutive
half-open intervals, including the last right endpoint, and write
$C_i$ for the positive coefficient on each.

| Rate | Endpoints | Selection |
|---:|---|---|
| 1/2 and 1/4 | 0, 1000 | none |
| 1/8 | 0, 578, 1000 | none |
| 1/16 | 0, 279, 506, 673, 790, 870, 924, 960, 984, 1000 | opposite coefficients |

Without selection each bin of size $M_i$ gives $|S+S|\ge C_iM_i^2$.
Sum the resulting bounds on $M_i$ to get
$|S+S|\ge N^2/(\sum_i C_i^{-1/2})^2$.
With selection, products within different bins are disjoint since
their orders at infinity lie in their respective bins. Therefore
$$
 |S+S|\ge\tfrac14\sum_i C_iM_i^2\ge\frac{N^2}{4\sum_i C_i^{-1}} .
$$
The expansion bits follow from
$N\ge\lfloor P_{\rm BLS}/2^{128}\rfloor+1-\lfloor n/A\rfloor$.

### A stronger special case

At sixteenth rate, on a nonempty sublist of size $M$ whose translated
messages have both anchor fibres squarefree, the products of that
sublist alone number more than $0.002087 M^2$. Here every divisor
coordinate lies in $\{-1,0,1\}$. Conditioning just on the sum as
before, write $b_+,b_-$ for the masses at $1,-1$ and $a=b_++b_-$.
The sums $\pm2$ contribute zero to expected resampling distance,
and $\pm1$ together contribute $a(1-a)$. The contribution from
sum zero is
$$
 \frac{4b_+b_-((1-a)^2+b_+b_-)}{(1-a)^2+2b_+b_-}
 \le4b_+b_-\le a^2
$$
with zero contribution if the denominator vanishes. Thus (2) holds
with constant one here. Using $\mathbb EH^2-x\ge x^2-x\ge-1/4$
in (4) gives the coefficient with $\epsilon=0$ and $\eta=1/4$.
Use the calculation without selection with endpoints
$0,330,660,1000$.

## One nonidentity product

There is a separate bound on representations of a fixed product
$z_0\ne1$. Write $v_f=(U-1)/(U+1)$ and $v_g=(V-1)/(V+1)$ using
the [normalized anchor coordinates](list-square-classes.md#scope).
In lowest terms put
$$
 \frac{1-z_0}{1+z_0}=\frac{U+V}{UV+1}=\frac PQ .
$$
The product has value one at infinity, so the denominator is
nonzero as a rational function. Coprimality gives a unique
polynomial multiplier $H$ with $U+V=HP$, $UV+1=HQ$. It determines
the unordered representation and satisfies
$$
 \deg H\le J_*=\min(D-\deg P,2D-\deg Q),\qquad
 H^2P^2-4HQ+4=(U-V)^2.
$$
At any selected hit of either message the centre and product fix
the unordered pair of values by cancellation and inversion.
Since $P,Q$ cannot both vanish there, they determine a common
received value of $H$ at that site. Fill unused sites arbitrarily.
Distinct members share at most $D$ hits, so every distinct-member
representation yields at least $U_*=2A-D$ hits for $H$.

When $U_*^2>nJ_*$ the number of these unordered representations
is at most $\lfloor n(U_*-J_*)/(U_*^2-nJ_*)\rfloor$.
Indeed choose $U_*$ hits each and apply Cauchy–Schwarz to the site
occupancies, using at most $J_*$ common hits per distinct pair of
multipliers. At most one repeated-member representation is possible
by normalization at infinity. In rate order the largest eligible
$J_*$ are 294191174, 78004223, 21233663 and 5308415.

## Verification

The [verifier](../../../scripts/probes/list_pair_products.py)
uses rational arithmetic. For each polynomial inequality it checks
the Bernstein coefficients on 128 equal panels. On rescaling a panel
to $[0,1]$, the coefficient of index $i$ for $\sum_{j=0}^d a_jx^j$
is $\sum_{j\le i}a_j\binom ij/\binom dj$. Nonnegativity suffices
since the Bernstein basis is nonnegative. For the degree-tail tests
clear the positive denominators $P_*(1-P_*)$ or $1+x$ on the
respective interiors. The expansion calculation rounds reciprocal
square roots upward. Run with assertions enabled.

    python3 -B scripts/probes/list_pair_products.py
