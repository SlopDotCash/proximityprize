# The circle walk: an archimedean necessary condition for grid fibres in characteristic 0

Lane 08 (fewhead-cells), 2026-12-17. Labels: [P] written proof, [C] exact computation with the
script named, [H] heuristic. Everything here is over $\mathbb C$; nothing is a statement about the
production fields $\mathbb F_{P_1},\mathbb F_{P_2}$, and nothing here moves a production endpoint.

## Summary

Let $n=2^\nu$, $\zeta=e^{2\pi i/n}$, $K=\mathbb Q(\zeta)$. For disjoint exponent sets
$A,B,C\subset\mathbb Z/n$ and a degree bound $m$, ask whether coprime $P,Q\in\mathbb C[x]$ with
$\max(\deg P,\deg Q)\le m$ exist with $P=0$ on $\zeta^A$, $Q=0$ on $\zeta^B$ and $P=Q$ on $\zeta^C$.
This is the three-fibre question behind the P1 quarter-rate root score $S$
([quarter-three-head-root-score.md](quarter-three-head-root-score.md)) and the P2 eighth-rate pencil
bound (PB) of [p2-mca-eighth-window.md](p2-mca-eighth-window.md). The open core of the cubic benefit
bound over $\mathbb C$ is the set of profiles with at most one full fibre
([survey](surveys/2026-11-29-cubic-benefit-char0.md), section 0 item 7).

1. **Circle-walk lemma [P].** For every odd unit $u$, the cyclic word obtained by reading the labels
   in the order $j\mapsto uj$ must be accepted by an explicit finite automaton (section 1). The
   lemma combines the survey's reality lemma (4.1) with Rolle's theorem on the unit circle,
   the cyclic order of $0,1,\infty$ on $\mathbb R\mathbb P^1$, and the Galois action of $K$. It
   uses the archimedean place, so it fails over $\mathbb F_p$. It therefore escapes the
   survey's meta-argument (9.7) against abc, Mason-Stothers and Wronskian proofs.
2. **Sign form [P].** Without extra fibre points the condition says that, after correcting by the
   parity of the number of repeated letters so far, every letter change in the word has the same
   sign (section 1.3). Each unit of extra fibre multiplicity repairs at most two sign changes.
3. **Not sharp alone [C].** On $\mu_{16}$ the condition admits $r=|A|+|B|+|C|=14$ at $m=5$ and
   $r=16$ at $m=6$, against true maxima $12$ and $15$. This persists together with the twist
   inequality (survey 4.2). Up to $m=4$ it gives the true maxima.
4. **Exact method [C].** Walk-feasible labellings can be enumerated by SAT and each decided by one
   rank computation modulo a prime. A full-rank set of $2m+2$ rows also blocks every labelling that
   agrees with it there. Exact results so far are in section 3; the open $\mu_{64}$ profiles are
   not yet decided, because the SAT enumeration is too slow at that size (section 4).

## 1. The lemma [P]

### 1.1 Reduction to a real map over $K$

Suppose $(A,B,C)$ is realised by a coprime complex pair of degree at most $m$, and let $m_0$ be the
least such degree. Let $V$ be the space of pairs $(P,Q)$ of degree at most $m_0$ with the three
vanishing conditions; it is defined over $K$. The map $(P,Q)\mapsto(P^\#,Q^\#)$ with
$P^\#(x)=x^{m_0}\overline{P}(1/x)$ preserves $V$ (grid points satisfy $1/\bar x=x$). It is
semilinear for complex conjugation, which acts on $K$ as $\sigma_{-1}$. The formal resultant
$\mathrm{Res}_{m_0}$ is a polynomial function on $V$ defined over $K$. It is nonzero at the
realising pair, which is coprime with one member of exact degree $m_0$, and
$\mathrm{Res}_{m_0}(P^\#,Q^\#)=\pm\overline{\mathrm{Res}_{m_0}(P,Q)}$. The $\#$-fixed vectors of $V(K)$
form a $K^+$-structure of $V$, hence are Zariski dense. So some $(P,Q)\in V(K)$ has $P^\#=P$,
$Q^\#=Q$, $P,Q,P-Q\ne0$ and $\mathrm{Res}_{m_0}\ne0$: it is coprime of exact degree $m_0$. On the
circle, $p(\theta)=e^{-im_0\theta/2}P(e^{i\theta})$ and $q(\theta)=e^{-im_0\theta/2}Q(e^{i\theta})$
are real, never vanish together, and change sign by $(-1)^{m_0}$ after one turn.

For odd $v$ and $\sigma_v:\zeta\mapsto\zeta^v$, the pair $(\sigma_vP,\sigma_vQ)$ has the same
properties for $(vA,vB,vC)$: the resultant stays nonzero, and $\sigma_v$ commutes with
$\sigma_{-1}$, so the pair stays $\#$-fixed.

### 1.2 The walk

Fix $v$ and put $F(\theta)=\sigma_vP/\sigma_vQ\,(e^{i\theta})\in\mathbb R\mathbb P^1$. A point is
*special* if $F\in\{0,1,\infty\}$. Order $\mathbb R\mathbb P^1$ cyclically $0\to1\to\infty$ (letters
$A,C,B$, values $0,1,2\in\mathbb Z/3$).

1. Between consecutive special points $F$ stays in one open arc of
   $\mathbb R\mathbb P^1\setminus\{0,1,\infty\}$. Leaving value $Y$ into the arc on side
   $d\in\{\pm1\}$, the next special point has value $Y+d$, or $Y$ again. In the second case the arc
   contains a critical point of $F$ (Rolle on a lift), which is a critical point of the map on the
   circle.
2. A special point of multiplicity $e$ (its order as a root of $P$, $Q$ or $P-Q$, equal to the
   order of $F-Y$ in $\theta$) is crossed if $e$ is odd and touched if $e$ is even. It uses $e$ of
   the $m_0$ points of its fibre and $e-1$ of the $2m_0-2$ critical points.
3. The grid points $\zeta^{vA},\zeta^{vB},\zeta^{vC}$ are special with values $0,\infty,1$. All other
   special points are *extras*.
4. **Winding.** Lift the walk to the six signed directions of $(p,q)$. One lap of
   $\mathbb R\mathbb P^1$ is three steps, and anti-periodicity forces displacement
   $\equiv3m_0\pmod6$ after one turn, i.e. topological degree $\equiv m_0\pmod2$.
5. **Reflection pairs.** $x\mapsto1/\bar x$ preserves each fibre and the critical set with
   multiplicities. So the on-circle multiplicity of each fibre is $\equiv m_0\pmod2$, and the
   on-circle critical count is even.

**Lemma (circle walk).** Suppose $(A,B,C)$ is realised with least degree $m_0$. Then for every odd
$u$ the cyclic word of labels read in the order of $uj$ is accepted by the walk automaton with
parameters $m_0$ and $(|A|,|B|,|C|)$: some cyclic walk obeys 1–5, has the labelled letters as its
grid points in order, has extra multiplicity at most $m_0-|X|$ and $\equiv m_0-|X|\pmod2$ in fibre
$X$, and has an even number, at most $2m_0-2$, of critical points. (The word for $\sigma_v$ is the
labelling composed with multiplication by $u=v^{-1}$. Multiplicities above two never help, so the
automaton uses $e\in\{1,2\}$.)

Because the lemma is stated at the least realising degree, excluding a profile at degree at most
$m$ requires running it at each $m_0$ from the largest fibre size to $m$; for profiles with a fibre
of size $m$ only $m_0=m$ occurs.

### 1.3 Sign form

Write the cyclic word as $w_1,\dots,w_L$ in $\mathbb Z/3$, the steps $e_i=w_{i+1}-w_i\in\{0,\pm1\}$,
and $R(i)$ for the number of repeats ($e_j=0$, $j<i$). With no extras and all multiplicities one,
items 1–2 say the direction flips exactly at repeats and every non-repeat step goes in the current
direction. That is, $\sigma_i=e_i(-1)^{R(i)}$ is the same for every non-repeat step, and the total
number of repeats is even. Inserting one extra point, or doubling one grid point, changes one step
locally (one step is replaced by two, or one turn is added). It therefore repairs at most two sign
changes of $\sigma$. Two consequences:

* a pattern $X\,Y\,X$ ($X\ne Y$) of consecutive labelled points costs an extra;
* between two consecutive points of a full fibre without extras, the other letters have even
  length and the form $x\,(yy)(yy)\cdots z$.

For three full fibres every Galois order therefore reads as a single signed-monotone zig-zag with
at most $2m-2$ turns.

## 2. Encoding and validation [C]

Scripts in [`scripts/probes/fewhead_circle_walk/`](../../../scripts/probes/fewhead_circle_walk/README.md).
`cw_cnf.py` builds the automaton (states: lifted position mod 6, side, extra multiplicity per
fibre, critical count or its parity, start data) and prunes dead states. `cw_dfa.py` determinises
and minimises it and encodes "every unit word is accepted" with exactly-one state variables per
position (sequential counters for the fibre sizes). Affine normalisation: after
$j\mapsto w^{-1}(j-a)$ one may assume $0,2^s\in A$ and $A\subset2^s\mathbb Z$, where $s$ is the least
2-adic valuation of a difference in $A$; each $s$ is a separate instance. `cw_dfa.py --enum`
enumerates walk-feasible labellings and decides each by the rank of its
$(|A|+|B|+|C|)\times(2m+2)$ system over $\mathbb F_p$, $p=2013265921$. Nullity $0$ modulo $p$ gives
nullity $0$ over $K$ (reduce at a prime above $p$). The labelling is then not realised over
$\mathbb C$ at any degree $\le m$, nor is any labelling sharing a full-rank set of $2m+2$ rows with it,
nor any affine image of those (Galois conjugation and rotation preserve rank over $K$).

**Validation.**

* All configurations known to exist pass under all six assignments of the fibres to the values
  (`test_known.py`): the $\mu_{16}$ cubic and its $x^4$ pullback on $\mu_{64}$, the $(5,5,4)$ class
  and three $(5,4,4)$ classes on $\mu_{32}$, the two $(9,9,5)$ classes on $\mu_{64}$, and $x$, $x^2$ on
  $\mu_8$.
* An independent depth-first implementation (`circwalk2.py`) agrees with the automaton on 9,500
  random and periodic labellings: 3,000 at $(16,3)$, 3,000 at $(16,4)$, 2,000 at $(16,5)$, 1,000 at
  $(16,6)$, 300 at $(32,5)$, 200 at $(32,7)$, with no disagreement. A first version of the depth-first
  code skipped extras just before closing the cycle; the cross-check found this, and it was fixed.
* `certify.sh` reproduces UNSAT verdicts with CaDiCaL and a DRAT proof checked by drat-trim
  (example: $\mu_{32}$, profile $(5,5,5)$, $s=2$, VERIFIED).
* The earlier sign-change condition left on the lane box (`rolle_sat.py`) is implied by the walk.
  Its $(7,7,6)$ labelling `A.AB.BC..CB.BB.AA.AC..CA.AB.BC.C` on $\mu_{32}$ fails the walk at
  units $1,7,9,15$.

## 3. Exact results [C]

| Grid, degree | Question | Result |
|---|---|---|
| $\mu_{16}$, $m=1..7$ | largest $r$ admitted by the walk alone (`cw_rmax.py`) | $3,6,9,12,14,16,16$; true maxima $3,6,9,12,12,15,16$ (survey). Sharp for $m\le4$ only |
| $\mu_{16}$, $m=5,6$ | walk + twist inequality (`cw_cegar.py`) | still admits $(5,5,4)$ and $(6,5,5)$; the twist inequality adds no sharpness |
| $\mu_{16}$, $m=3$ | walk-feasible labellings, $s=0$, then rank | 10 orbits, 4 with a kernel (the cubic under fibre relabellings) |
| $\mu_{16}$, $m=5$, $(5,5,4)$ | same | 25 walk-feasible orbits at $s=0$, all of nullity 0 |
| $\mu_{32}$, $m=5$, $(5,5,5)$ | walk alone, $s=1,2$ | infeasible ($s=2$ DRAT-certified) |
| $\mu_{32}$, $m=7$, $(7,7,6)$ | walk alone (no critical counter), $s=1,2$ | infeasible; $s=0$ has walk-feasible labellings, every one found so far has nullity 0 mod $p$ |
| $\mu_{32}$, full $(5,5,5),(7,7,7),(9,9,9),(10,10,10)$ | walk alone, every $s$ | infeasible (no walk-feasible labelling at all) |
| $\mu_{32}$, full $(3,3,3),(6,6,6),(8,8,8)$ | walk alone, $s=0$ | feasible, as they must be |

These $\mu_{32}$ facts were already known (survey 2.2, 2.4; the full-fibre classification); here
they validate the method. The full-profile rows say more: on $\mu_{32}$ the walk alone, with no
arithmetic input, reproduces the classification "odd part 1 or 3".

### 3.1 Why the walk is strong for full fibres [P + C]

For two full fibres $A,B$ and test fibre $C$, the parity content of the walk at $c,c'\in C$ is that
the real cyclotomic unit $\rho(c)/\rho(c')$, $\rho=Z_A/Z_B$ normalised to be real on the circle, is
totally positive (it equals $p(c)/q(c)\cdot q(c')/p(c')$ and $p=q$ on $C$). `signature_rank.py`
checks that the group generated by $-1$ and the units $\sin(\pi t/n)/\sin(\pi/n)$ ($t$ odd) has full
signature rank $n/4$ for every $n=2^\nu\le2048$. So inside that group, total positivity is the same
as being a square. The walk's parity content for full fibres is then exactly the mod-2 reduction
of the survey's exact cyclotomic linearisation (4.3): $e_c(h)\equiv e_{c'}(h)\pmod2$. The walk's
directional content goes beyond parity, but for full fibres the exact linearisation already
decides everything. The walk adds information only for partial fibres, where it stays valid and
the linearisation does not.

## 4. What this does not do, and what is open

* The condition is necessary only. It is not sharp on $\mu_{16}$ above $m=n/4$, and so it cannot by
  itself prove the cubic benefit bound. The arithmetic information has to come from the rank test.
* On $\mu_{32}$ at $s=0$ the SAT enumeration of walk-feasible labellings costs about a minute per
  labelling. A complete run of the four open $\mu_{64}$ profiles of the survey — $(14,13,13)$ at
  degree 14 and $(15,14,12)$, $(15,13,13)$, $(14,14,13)$ at degree 15, which together would settle
  the rate-1/4 form of the bound at $n_0=64$ — was started and stopped as infeasible in this form.
  The sign form of 1.3 is local on runs of known positions in each Galois order. That suggests a
  dedicated depth-first search with segment pruning and incremental rank pruning, which is the
  next step.
* Transfer: nothing here applies to $\mathbb F_p$, by design.
