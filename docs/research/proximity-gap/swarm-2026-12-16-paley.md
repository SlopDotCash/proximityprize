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
| (c) sign-sensitive statistic = the marked `F_2` Paley systems | In progress: linear-algebra solver for the marked systems (validated against the 2,520-partition census at `p = 17`), sweeping `n = 32, 64` over 28 primes. First data (`n = 32`, `p = 97`, 50 random markings): affine solution dimension 0 to 4 per twist (pure circulant has 6), balanced survivors at about the rate of a random filter. | [C] `~/l12/fourfiber_f2.py` on the box (to be moved into `scripts/probes/`) |

## What died and why (do not repeat)

- "A Paley bound on subsets of `mu_n` gives a list or MCA bound": no such implication on
  record; subsets of `mu_n` are below every proved Paley range at sponsor primes, and the window
  floors at rational centres are characteristic-0 statements.
- "Bound the Fourier coefficients of the rational-centre list count": false by Parseval by more
  than `10^8` bits at every window end.

## For other lanes

- Lane 01 (list-inverse): Step A is the only thing between the list floors and the rational-centre
  answer in the band `r/n > 0.061`; no character-sum input is needed or available there.
- Lane 14 (recon-contract): the characteristic-0 table governs every list floor at rational centres
  in the sponsor regime.

## Jobs on the box

None running.
