# Swarm lane 12 (paley): running log

Lane goal: establish what the Paley / geometric-progression programme can deliver for the
prize, close an open end of it if that matters, or redirect to a sign-sensitive statistic of
actual lists. Evidence labels: [L] Lean, [P] written proof, [C] computation, [H] heuristic.
Nothing in this log is a closure of a prize statement.

## State (2026-12-17)

| Step | Verdict | Evidence |
|---|---|---|
| (a) dictionary Paley -> prize | **None exists, and none of the three possible chain shapes can be completed with on-record estimates.** Every Paley-RS link runs list -> Paley, or uses a non-smooth grid or the whole projective line, or works at `k+1`, `k+2` agreements; the sponsor windows sit at `r/n` in `[0.004, 0.20]`. | [paley-prize-bridge.md](paley-prize-bridge.md) |
| Window floors at rational centres | Field-independent: every list floor has `r/n >= 0.1366 > 0.0611`, inside the norm-descent band, so the lists there are the characteristic-0 lists. Field arithmetic can matter at rational centres only for `0.008 <= r/n <= 0.061` (upper part of the windows). | [P] from `LowDegreeCenterListRigidity`; [C] probe |
| Fourier form of rational-centre lists | Exact fibre count of the power-sum map; additive phases of degree `<= r` only, no quadratic character. Parseval forces some nonzero coefficient above `2^{1.89e8}` at every window end, so the list bound is the full signed sum. | [P]; [C] `scripts/probes/probe_paley_prize_bridge.py` |
| Scale | Subsets of the domain have size `<= q^{0.1182}`; every on-record Paley estimate needs `>= p^{1/6}`; all are ineffective asymptotics. | [P] |
| Correction to (a): the one linear-regime chain | The four-fiber binary character test (P1 half-rate MCA successor, `e = h + 1`, budget `n`) uses the Paley matrix `[s - u]` over `F_2` with diagonal terms that are themselves sums of Paley rows at the marked sites. It is the 2-descent of the elliptic surface of `four-fiber-elliptic-height.md`; the Paley matrix is the Redei-type matrix. What this chain needs is an `F_2` statement (no balanced solution for any marking), not a discrepancy bound. | [paley-prize-bridge.md section 6](paley-prize-bridge.md) |
| (b) open December ends | Not pursued: by (a), closing them would not move any prize interval. | - |
| (c) sign-sensitive statistic = the marked `F_2` Paley systems | **The binary layer is a random filter.** 64,200 sampled markings at `n = 32, 64, 128, 256` over 20 primes: balanced solutions 0.76 to 1.21 times the uniform-colouring prediction; heuristic `2^138` binary survivors at production. So no `F_2`-rank / 2-Selmer statement can decide the P1 half-rate successor. Quartic test removed all 3,984 balanced survivors (and 281,954 at the degenerate prime 65537, where `mu_32 = <2>`). Admissible markings are dominated by the reciprocal involution `x -> ad/x` (about `n^3` with `a = 1`, independent of `p`), so production has about `2^180` markings. At `n = 16`, `p = 17` full censuses: quartic survivors = genuine configurations (198,720 complete, 8,208 triple). | [paley-four-fiber-descent.md](paley-four-fiber-descent.md); [C] `scripts/probes/probe_paley_four_fiber_f2.py` |
| Exhaustive `n = 32` censuses of genuine punctured four-head lists | Complete shape done at `p = 1153, 4129, 786433, 7340033`: 22.9 to 29.1 million markings each, 1.6 to 2.0 million balanced binary solutions, **0 quartic survivors, 0 genuine lists**. Triple shape at the same four primes and missing edge at 7,340,033: also 0. So over `F_7340033` no punctured four-head list exists on `mu_32` at all (all three patterns). Still queued on the box: complete at 641, 257, 193, 97 (`census32.sh`), then `census_b.sh` (triple at 8 primes, missing edge at 4). | [paley-four-fiber-descent.md section 5](paley-four-fiber-descent.md); logs `~/l12/c32/*.log` |

## What died and why (do not repeat)

- "A Paley bound on subsets of `mu_n` gives a list or MCA bound": no such implication on
  record; subsets of `mu_n` are below every proved Paley range at sponsor primes, and the window
  floors at rational centres are characteristic-0 statements.
- "Bound the Fourier coefficients of the rational-centre list count": false by Parseval by more
  than `10^8` bits at every window end.
- "Decide the P1 half-rate successor from the `F_2`-rank (2-Selmer rank) of the marked Paley
  systems": the binary layer behaves as a random filter on 64,200 markings; about `2^138`
  survivors are expected at production.

## For other lanes

- Lane 01 (list-inverse): Step A is the only thing between the list floors and the rational-centre
  answer in the band `r/n > 0.061`; no character-sum input is needed or available there.
- Lane 14 (recon-contract): the characteristic-0 table governs every list floor at rational centres
  in the sponsor regime.
- Lanes 07 / 08 (P1 MCA few-head cells): `scripts/probes/probe_paley_four_fiber_f2.py` solves
  the four-fiber binary systems by elimination (milliseconds per marking at `n = 32`) and runs
  exhaustive censuses of genuine punctured four-head lists for all three overlap shapes. The
  binary test alone cannot decide the cell; the quartic layer is where any decision lives.

## Jobs on the box

- `~/l12/census32.sh` (complete shape, `n = 32`, 8 primes) then `~/l12/census_b.sh` (triple, missing
  edge). Logs `~/l12/c32/`; completion markers `~/l12/census32.rc`, `~/l12/census_b.rc`.
