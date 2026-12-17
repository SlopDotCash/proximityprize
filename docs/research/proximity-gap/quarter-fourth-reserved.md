# Fourth-power elimination with the final factor reserved

**Written MCA theorem with an exact arithmetic replay.** At length
$n=2^{30}$, dimension $k=2^{28}$, every injective domain over a prime
field $p\ge P_{\mathrm{BLS}}$, every positive interleaving width, and
tolerance $2^{-128}$, **588,103,061 errors are safe**. A first failure,
if one exists, is at least **588,103,062**. This improves the safety
statement in [pp26-fourth.md](pp26-fourth.md) by **57 errors**.

This combines its fourth-power argument with
[the final-factor reservation](quarter-mca-reserved.md). It introduces no
new rank formula or geometric discount. The MCA assembly remains written.
The earlier Lean results prove the local algebra and degree-allocation
inequality. This changes no list bound, other
rate, or smaller named-prime benchmark. The exact prize threshold is open.

## The combination

Write $D=k-1$, $A_0=485643202$, and set
$$
 A=485638763=A_0-4439,\qquad
 B_0=\lfloor P_{\mathrm{BLS}}/2^{128}\rfloor
 =154095187621958656428822154526901524485.
$$
As in both source proofs, retain one message per bad scalar and its original
nonjoint witness set. Mark any $A$ hits only for contact accounting. All
projection and persistent-curve arguments retain the original support.

For each actual final factor $s=(h,d,w)$, reserve that same factor in
Bridge, Early, and Middle. Compute the prefix $F_A(s)$ by formula (2)
of the reservation note, with the new $A$. The following rules determine the new bill.

* The primary exceptional bill is charged in full.
* Each later removed factor is charged once using the nested allowances
  $s+\sum_{i\ge j}r_i\le E_j$.
* The positive unit prices use the padded embedding of the residual
  allowance $E_j-s$. The running maximum accounts for all three cuts.
* Auxiliary degree caps are recomputed as $\lfloor(mA-1)/D\rfloor$.

The exhaustive terminal traversal still covers degree-eleven index-four
factors directly through height 170. The adjacent complete bills are
$$
 F_A(170,11,4)+C(170,11)
 =153695776357612594552154350423924281234\le B_0,
$$
$$
 F_A(171,11,4)+C(171,11)
 =154592133864508726339625248937275197496>B_0.
$$
Thus the fourth-power argument only needs **$171\le h\le214$**.
It is not necessary to solve or exclude the height-171 branch to obtain
this gain.

Use exactly the Base, Shift, Two and Three rows of `pp26-fourth.md`.
There are no changes to their caps, slopes, local counts, or fourth-power
coefficient argument. In its notation, replace the comparison
$\sum_x T_{g_x}>4382n$ by
$$
                     \sum_x T_{g_x}>4439n.
$$
Both height endpoints are checked at every contact order through the first
zero rank pair. Positivity of the weighted-degree slope reduces the weighted
interval to $\delta=11D$. Cross-multiplication leaves an affine expression
in height. The constants $E=2400000$, $O=3000000$, and
$b>2(D+E+O)=547670910$ remain valid. In particular the exact forcing
inequalities are checked again with 4439 in place of 4382. The rational
case therefore still costs at most $214k+n$ bad labels.

If the fourth-power coefficient vanishes, the actual positive-jet degree is
two or three. The appropriate restricted row is strictly positive throughout
$171\le h\le214$. The limiting comparison is Three at
$(h,g,\delta)=(171,7,11D)$, where the surplus per agreement at the new
$A$ is exactly
$$
 \frac{368108181167295780275518964609054473}
      {390958702686453596076546758099962560}\in(0,1).
$$
Consequently the same sufficient comparison fails at $A-1$. This is
only a boundary of these fixed rows, not an unsafe received word or an
optimality theorem over other auxiliary choices.

Conservatively price all four rows by their largest caps. After eliminating
the third jet these are
$$
 (125094603950,7618500,1986030),
$$
with terminal charge
$$
 131248348595358858291390173234222400000.
$$
This also exceeds the rational count. The four alternatives concern the
same final factor, so their charges are not added. All other terminal rows
retain their old costs. Every selected final charge is added to the prefix
for that **actual** surviving factor. The empty final case uses $F_A(0)$.

The exact traversal covers all **64,360** triples: **17,520** directly and
**46,840** by section intervals, at both required values of the joint
second/third-jet cap. Every weighted interval is covered without a gap.
The largest selected complete bill is
$$
 154089183120281963807756925108416314380
$$
at $(h,d,w)=(241,7,4)$. It leaves
$$
 6004501676692621065229418485210105
$$
below $B_0$. Monotonicity and the inherited scalar projection finish the
claimed safety statement for every positive width.

## Reproduction and verification scope

From the repository root, with assertions enabled:

```sh
python3 -B scripts/probes/probe_quarter_fourth_reserved.py
python3 -B scripts/probes/probe_quarter_fourth_reserved_checks.py
python3 -B scripts/probes/probe_pp26_fourth_checks.py
```

The first program checks all six uniform rounds, their division strips,
521 local-order entries in the eight other signed rows, both endpoints of
all four critical profiles, fourth-power forcing, and every terminal triple.
The independent checker uses the factored polar form and backward suffix
sums for all 64,360 reservation profiles, exact vertices for 18 allocation
coordinates, and a shifted lattice finite difference for the cleared cost.
It also recomputes the critical endpoint populations, moments and ranks
using Brion specialization 103, independently of specialization 101.
The last command replays the inherited direct Taylor elimination, compressed
bands, finite-field substitution matrices, and small boxes. These finite
checks test formulas. The written source proves the characteristic-uniform
algebra. Both new programs inherit an
8 GiB address-space cap and never use floating-point arithmetic.
