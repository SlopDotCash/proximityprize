# Projecting the first round at rate one eighth

For every prime at least the BLS12-381 scalar prime, every injective
grid of length $n=2^{30}$, degree bound $k=2^{27}$ (exclusive), and
every positive width, **751,767,824 errors are MCA safe** at tolerance
$2^{-128}$. First failure is at least **751,767,825**. This gains
1,000 errors over the [retained cascade](retained-cascade.md).
This is a written proof with exact computation. The exact threshold
and an end-to-end Lean proof remain open.

Keep the full nonjoint agreement sets, the scalar projection, and the
regular and exceptional decomposition of the
[sparse cascade](pp26-cascade.md). Put $A=321974000$ and $D=k-1$.
A marked set of size $A$ is used only for interpolation.
We change how we count the first round of removals and where we switch
between three of the signed tests. The change in the first round moves
the last directly affordable height from 217 to 219 at degree eleven
and from 246 to 249 at degree ten in the linear index-six class with
combined maximum three. These are the two expensive tests.

## Project before taking the price envelope

Fix the final survivor triple $s=(s_h,s_d,s_w)$. Use zero for the empty
or two-factor end. For a singleton we have $s_h\le560$, $s_d\le32$
and $s_w\le7$. Use the entry and auxiliary triples from the preceding
proof, in height, jet degree and derivative index.

| Round | Entry | Auxiliary |
|---|---|---|
| Early | $(3500,160,64)$ | $(5150,290,119)$ |
| Middle | $(1170,57,16)$ | $(42750,2878,1200)$ |
| Peel | $(560,32,10)$ | $(330000,5277,2112)$ |

Each removed factor in Early has actual triple $v$ bounded by the
entry minus $s$, by additivity. For computing unit prices use the
larger common body
$$
b=(3500-20\lfloor s_h/20\rfloor,160-s_d,64-s_w).
$$
The binning saves computation. The residual degree allowance used in
the sum remains the exact entry minus $s$. Both kinds of Early
auxiliaries fit $U=(5150,290,119)$ and neither uses the fourth jet.

Apply the **three-grade** case of the
[two derivative products](mca-derivative-products.md) to each regular
irreducible factor $f$ separately, with this same $b,U$. The geometry
in §§2–3 there takes as input a proper auxiliary and upper bounds for
the base grades. It works on the open where the third-jet partial of
$f$ is nonzero. Here the original exceptional estimate already charges
the lower-order and singular assignments. We need only that open.

In detail, set $u=(1,1,3)$, $\sigma=(0,0,1)$,
$\rho=u+\sigma$, $G=b+\sigma$, $G_0=G-\rho$,
$E=G-u$, and $L=E-u$. If $R$ is the fourth jet, adjoin
$R f_{33}$ and $R f_{333}$ too. Their defining equations remain
proper graph cuts even if these products vanish. On this graph
$f_3 R=-D_0 f$. The numerator recurrence from §2 gives weight growth
at most one per derivative when the two products and $R$ have weights
$1,2,3$ respectively. Each numerator through order $k+3$ belongs to
the terminal body dilated by $k+4$. The argument takes derivatives
before restricting to the auxiliary. It requires no derivative of that
auxiliary and no smoothness assumption on the auxiliary intersection.

The coordinates of $b$ lie respectively in $[2940,3500]$, $[128,160]$
and $[57,64]$. Hence $U,G,G_0,E,E-\rho,L,L-\rho,E-\rho/3,E-L/2$
are all in the closed chamber $h\ge d\ge w\ge0$. The terminal scalar
segment pays at least $kE_h\ge n-A+1$. The
[fixed-scalar rank and persistence argument](mca-hilbert-cuts.md#3-the-final-cuts)
therefore applies on the graph with the added products. The projection
back to the original regular chart is an isomorphism there, preserving
the tangent calculation and the nonjoint supports. The original
characteristic guards hold, in particular $67A<p$ and $7b_h<k$.

Write $[v,U,X,Y,Z]$ for the symmetric polarization of
$$
P_5(h,d,w)=w^3(360(2hd-d^2)-330hw+85w^2)/216.
$$
By the mixed-degree projection in §3, each proper removal costs at
most $(k+4)^3$ times
$$
[v,U,E,E,E]+[v,U,G_0,E,E]
+\frac{[v,U,G_0,E-\rho,2E+G]}4
+\frac{[v,U,G_0,E-\rho,L-\rho]}6 .
$$
Only the first direction is arbitrary. Its actual maxima bound the
support on each upper facet, exactly as in the first-variation argument
there. Thus the formula applies even if $v$ itself is outside the
chamber. We impose no lower bound of 32 on its index. That split in
the half-rate application chose which factors received an individual
section. Here the Early removal already supplies the proper section.

The expression is linear in $v$. Evaluate it at the three unit vectors.
Use these as the first-round prices in
[survivor-conditioned partial summation](pp26-eighth.md#1-a-partial-summation-inequality-for-additive-degrees).
The other two rounds keep their old unit prices. The verifier checks
positivity, takes the coordinatewise running maxima and rounds up only
after the sum. In particular different factors may use different
auxiliaries. The sum of all subsequent removals still fits the same
entry allowance because no removed factor returns.

As a check, at $s=(219,11,6)$ the new Early price vector is

    (204164643561913682550107212608568,
     5012526908512169290614310668204840,
     91881627213013952526671673815019584 / 3).

The full bill drops from 155281866643328810264118736717708257354
to 153463625525791031912723705933216027253, below the integer budget
154095187621958656428822154526901524485. Height 220 is still above
budget for that direct test.

## Keeping the signed comparisons strict

In E5 use the bound $j+2\ell\le218954$ on the auxiliary. Restrict
the test to actual combined maximum three, and subtract three units
from the inner source, including the local rank calculation. At
index five and last degree one the only other class has maximum two.
The sparse direct price covers it throughout E5's degree range 14–17.
The coverage test enumerates that class independently.

At degree ten switch E2b and E2c to E2d at weighted degree
$Q=1448000000$. Both sides include $Q$. In E3 use auxiliary height
105000000000. E3x keeps its separate height. The degree-eight height
remains $27000h$. All other parameters and the determinant and
adaptive-excess formulas are those of the retained cascade. At
$(h,d,\delta,g)=(220,11,11D,5)$ the normalized E3 margin is
$$
\frac{292494894622904690957878657683235749}{96196477832407553054060982683000000}>3.
$$
Every nonzero local cutoff and the zero tail are checked. A negative
control with a different auxiliary at $A=321950000$ passes the short
contact search but fails at contact fifteen. This rules out truncating
the test at eleven.

## Exact replay

The [verifier](../../../scripts/probes/probe_retained_cascade.py) checks
16 uniform cuts and 10,864 signed comparisons. Of 183,828 singleton
shapes, 98,921 pass directly and 84,907 use the interval cover. Empty
and two-factor remnants are charged separately. The unreserved prefix
is 8702179305732770962196017758848797829. The maximum bill occurs at
$(h,d,w,\ell,z)=(522,21,5,1,2)$ and leaves
232567260025303309930183189035688 labels spare. For fifteen unit
prices the controls also polarize the full quintic independently of
the cubic shortcut.

```sh
python3 -B scripts/probes/probe_retained_cascade.py
python3 -BO scripts/probes/probe_retained_cascade.py --only controls
python3 -B scripts/probes/probe_retained_cascade.py --profile clipped
python3 -B scripts/probes/probe_retained_cascade.py --profile retained
```

The last two commands reproduce the intermediate E5-only result
($A=321974982$, eighteen more safe errors than the preceding note)
and the original retained proof ($A=321975000$). The 1,000-error gain
includes those eighteen.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ProjectedEighth.lean)
checks the chamber bounds, binning, cubic polarization, accounting and
selected numerical consequences. The mixed intersection theorem,
its use in the operational proof and the full finite computation
remain written or computational.
