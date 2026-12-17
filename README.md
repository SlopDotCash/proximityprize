# Proximity Prize Formalization

New original contributions accepted under policy revision `2026-08-23.1` are
MIT and Apache-2.0 dual-licensed and remain owned by their contributors.
Historical ArkLib work and notices remain Apache-2.0; see [LICENSE](LICENSE),
[LICENSE-MIT](LICENSE-MIT), and [CONTRIBUTING.md](CONTRIBUTING.md).

This repository is the standalone, canonical home of the machine-checked
Reed–Solomon proximity-gap campaign for the
[Ethereum Foundation Proximity Prize](https://proximityprize.org/). Start with
the [δ* programme guide](docs/wiki/deltastar-programme.md), the
[live issues](https://github.com/SlopDotCash/proximityprize/issues), and the
[Proximity Gap agent guide](docs/research/proximity-gap/AGENTS.md).

For human review of the two grand challenges, start with the
[threshold manuscript](docs/research/proximity-gap/support-rank-thresholds.tex) and
[Lean reproduction guide](docs/research/proximity-gap/full-prize-review.md).
The [research log](docs/research/proximity-gap/PROGRESS.md) tracks new bounds and
the assumptions behind them.

## How close are the two prize solutions?

**Both exact thresholds remain open in the general case.** At half rate,
the [17 December 2026 update](https://github.com/SlopDotCash/proximityprize/tree/26417dee1900e8a6147c92b216705d99e27ec2a5)
leaves **174,041,852** unresolved error counts for mutual correlated
agreement (MCA) and **172,796,142** for list decoding in the written proofs.
These bounds apply at length $2^{30}$ and tolerance $2^{-128}$ for all positive widths and smooth domains over
prime fields from the BLS12-381 scalar prime up to, but excluding, $2^{256}$.

| Challenge | First failure in Lean | First failure in written proofs |
|---|---:|---:|
| [MCA](docs/research/proximity-gap/full-prize-review.md#mca-progress-at-length-230) | 339,297,732–520,093,677 | 346,051,825–520,093,677 |
| [List decoding](docs/research/proximity-gap/grand-list-experiments.md#what-still-needs-a-proof) | 347,782,882–524,287,996 | 351,491,825–524,287,967 |

The intervals include both endpoints. The [Lean bounds](docs/research/proximity-gap/full-prize-review.md#specific-domain-bounds)
cover the same parameters. The written proofs use additional geometric
and counting arguments that still need formalization.

Lean gives an [exact finite rank test](ArkLib/Research/ProximityGap/RankReview.lean)
for both challenges on any supplied smooth code. Evaluating it at prize scale
can be prohibitively expensive. We still need to locate the **first failing
error count** for each input. A solution must prove safety at the preceding
count and exhibit failure at the next one.

### Progress across all four rates

The following tables and chart use the earlier [revision `278c9380`](https://github.com/SlopDotCash/proximityprize/tree/278c9380dee009a882b67124dddc95d3d516b366).
The [compressed polar comparison](docs/research/proximity-gap/mca-polar-terminal.md)
used in the opening table adds 200,000 safe MCA errors at half rate
beyond that snapshot. The [retained coefficient calculation](docs/research/proximity-gap/retained-boundary-list.md)
adds **29,157** safe list errors at half rate over the previous high-contact
bound. The [independent calculation](docs/research/proximity-gap/graded-source-half.md)
checks all 46 prices at degree 25 in Lean for a separate bound that reaches
351,463,824 errors. Both proofs still use written geometric arguments.

| Challenge | Gap closed in Lean | Gap closed with written proofs | Gap still open | Proof infrastructure (est.) | Full solution (est.) |
|---|---:|---:|---:|---:|---:|
| Mutual correlated agreement (MCA) | 22.98% | 26.00% | **74.00%** | 75–85% | 20–30% |
| List decoding | 26.41% | 28.64% | **71.36%** | 80–90% | 25–35% |

![Share of the four-rate gap closed in Lean, covered by additional written bounds and still open](docs/research/proximity-gap/prize-gaps-2026-12-17.svg)

The gap columns measure uncertainty between the Johnson radius and capacity.
The open share uses the written bounds at this snapshot, which include
arguments with finite computations or geometric steps still to formalize.
The last two columns are judgment calls. Infrastructure covers definitions,
reductions, constructions and verification tools. The solution estimate
reflects the difficulty of the remaining mathematics. Neither estimate predicts
time to completion.

Since the [14 December snapshot](https://github.com/SlopDotCash/proximityprize/tree/ba61d48da9204a869ffad3d4d20d8e8d58d082c0),
the four Lean intervals have narrowed by **26,526,590** error counts for
MCA and **11,817,832** for lists. The corresponding written intervals
have narrowed by **2,170,939** and **101,293**. The Lean gains largely bring
previously written results into the formal proofs. These counts include
all contributors and overlap, so they should not be added together.

#### Bounds by rate and comparison with prior work

The benchmark uses $n=2^{30}$ sites, tolerance $2^{-128}$, every positive
interleaving width and every smooth domain over a prime field from the
BLS12-381 scalar prime up to, but excluding, $2^{256}$. Each safe radius is
the fraction of sites that can be in error while the written bound still holds.

| Rate | First-order reference | MCA safe (relative gain) | MCA gap open | List safe (relative gain) | List gap open |
|---|---:|---:|---:|---:|---:|
| 1/2 | 31.010% | 32.210% (+3.87%) | 78.35% | 32.735% (+5.56%) | 77.70% |
| 1/4 | 53.121% | 54.782% (+3.13%) | 76.18% | 55.848% (+5.13%) | 72.70% |
| 1/8 | 68.094% | 70.039% (+2.86%) | 71.27% | 71.066% (+4.37%) | 68.48% |
| 1/16 | 78.189% | 80.110% (+2.46%) | 69.62% | 80.973% (+3.56%) | 66.06% |

The reference is the [Dao–Kominers–Thaler first-order curve](https://opencryptology.org/2026/2056),
evaluated at each rate in the [literature survey](docs/research/proximity-gap/surveys/2026-11-27-contract-and-literature.md).
At half rate the written bounds exceed that curve by **1.200 percentage points
for MCA** and **1.725 points for lists**. Lean alone certifies **31.5996%**
for MCA (+1.90% relative) and **32.3898%** for lists (+4.45% relative).

Across the four rates, the reference accounts for **13.15%** of the
Johnson-to-capacity interval. Written safety bounds cover another
**7.70 percentage points for MCA** and **11.69 for lists**. Failure examples
exclude **5.14** and **3.80** points respectively at the capacity end.
These figures compare with one published curve. They do not establish
a percentage lead over all prior work. For instance, [results up to
capacity](https://arxiv.org/abs/2609.05870) with fixed positive slack
do not give an exact cutoff for this finite budget.

On the failure side, the [Al Kindi construction](https://opencryptology.org/2026/2245)
gives a half-rate list ceiling of 528,482,305 errors at this length using
the $2^{128}$ budget cap. The [list construction](docs/research/proximity-gap/grand-list-experiments.md#what-still-needs-a-proof)
lowers that ceiling by **4,194,338 errors** to 524,287,967.

<details>
<summary>How the gaps are calculated</summary>

Let $[L,U]$ contain the first failing count. Safety holds through $L-1$ errors
and failure occurs by $U$. The $U-L$ unresolved tests run from $L$ through
$U-1$, leaving $U-L+1$ possible first failures. At rate $R$, the
reference width in errors is $n(\sqrt R-R)$, the distance from $1-\sqrt R$
to $1-R$ times $n$. Divide the unresolved count by that width to get the open
share. The four-rate totals divide the sum of the unresolved counts by the
sum of the widths. The relative gain is the safe radius $(L-1)/n$ divided by
the first-order reference, minus one.

| Rate | MCA first failure | Unresolved MCA tests | List first failure | Unresolved list tests |
|---|---:|---:|---:|---:|
| 1/2 | 345,851,825–520,093,677 | 174,241,852 | 351,491,825–524,287,967 | 172,796,142 |
| 1/4 | 588,218,623–792,723,457 | 204,504,834 | 599,662,225–794,820,609 | 195,158,384 |
| 1/8 | 752,041,825–926,941,185 | 174,899,360 | 763,069,706–931,135,489 | 168,065,783 |
| 1/16 | 860,170,825–1,000,341,505 | 140,170,680 | 869,444,372–1,002,438,657 | 132,994,285 |

See the [written MCA bounds](docs/research/proximity-gap/full-prize-review.md#mca-progress-at-length-230),
[written list bounds](docs/research/proximity-gap/grand-list-experiments.md#what-still-needs-a-proof)
and [Lean bounds for both challenges](docs/research/proximity-gap/full-prize-review.md#specific-domain-bounds).
The [comparison script](scripts/probes/probe_prize_gap_summary.py) checks the
tables and chart against the two dated revisions. To see the numbers
at another local revision without changing the chart, run
`python3 -B scripts/probes/probe_prize_gap_summary.py --compare HEAD`.

The [two designated benchmark primes](docs/research/proximity-gap/full-prize-review.md#earlier-joint-lean-bracket-and-named-benchmark-fields)
have three exact MCA cutoffs between them. Those separate field-specific
results do not enter the percentages above. The [earlier 17 December
chart](docs/research/proximity-gap/bounds-2026-12-17.md) shows the changes
since the start of the comparison, using its own pinned revision.

</details>

### What to tackle next

1. **MCA safety.** Prove the interpolation ranks and intersection counts
   for arbitrary received words in Lean. Formalizing the [moving intersection argument](docs/research/proximity-gap/mca-clipped-rank.md)
   and the [polar order](docs/research/proximity-gap/mca-polar-orders.md)
   and [compression arguments](docs/research/proximity-gap/mca-polar-terminal.md)
   together with their prerequisites would add **6,754,093** certified safe errors at half rate. The
   [root multiplicity estimate](docs/research/proximity-gap/mca-root-discriminant.md)
   handles one local step. Quarter rate has the widest unresolved interval
   for both challenges.
2. **List safety.** The [retained coefficient argument](docs/research/proximity-gap/retained-boundary-list.md)
   reaches **351,491,824** safe errors, **3,708,943** beyond the
   [tapered Lean bound](docs/research/proximity-gap/graded-list-layers.md).
   The [Lean comparison](ArkLib/Research/ProximityGap/Frontier/RetainedBoundaryList.lean)
   checks local estimates and the supplied tables.
   Derive the chart ranks from an over-budget list, then handle singular
   intersections and count the candidates on
   each surviving component. The [one-fraction estimate](docs/research/proximity-gap/section-interpolation.md)
   handles proper intersections given smooth local coordinates.
3. **List sizes within classes.** For a fixed grouping of sites and
   exponent, the [scalar class bound](docs/research/proximity-gap/fibre-class-separation.md)
   allows at most 15 classes of size ten or more at 722,350,000 hits.
   At 722,283,000 hits, Lean permits 17, and at most one class can
   contain 16 or more candidates. A [separate Lean argument](docs/research/proximity-gap/list-pair-projection.md)
   shows that any fixed three eighths of the grid contain all the
   common hits of at most **one pair** once each word has 721,420,288
   hits. At 722 million hits, a list exceeding the benchmark budget
   would contain [a sublist with separated pairs](docs/research/proximity-gap/list-separated.md).
   Test whether a single received word can support this many differences
   while satisfying the polynomial constraints.
4. **Earlier failures.** At half rate, extending the
   [two-anchor MCA construction](docs/research/proximity-gap/mca-dual-prime.md)
   to its exceptional primes at 3,777 shifts would lower the uniform
   ceiling by **1,090** errors. [Two specific primes](docs/research/proximity-gap/mca-derivative-fields.md)
   admit stronger bounds from previously checked derivative lattices.
   The [131-root construction](docs/research/proximity-gap/mca-pole-obstruction.md)
   already attains its limit under the stated restrictions. At the BLS
   prime, beating the list example at 524,287,870 errors requires
   going beyond the
   [three locator models studied so far](docs/research/proximity-gap/arbitrary-pole-centres.md).

### Paley graph conjecture

Estimated completion is **40–55%** for proof infrastructure and **5–10%**
for the solution. The coding-theory interval has no direct analogue
here. We need a power saving in the [quadratic character sum](docs/research/proximity-gap/paley-discrepancy-strategy.md)
for **every** pair of sufficiently large sets.

For $L=\lceil p^\epsilon\rceil$, $d=p^{-\epsilon/200}$ and
$0<\epsilon\le1/4$, let $P$ be the probability that two random disjoint
$L$-sets have signed cut bias at least $d$. Measure $-\log P$ in units
of $L\sqrt d\log p$. The [new written estimate](docs/research/proximity-gap/paley-sharp-tail.md)
raises the lower bound from $1/2$ to $1-\epsilon/200-o(1)$ and improves
the next term over square fields. The [Paley criterion](docs/research/proximity-gap/paley-rare-tail.md)
requires a factor $p^\eta$ for some $\eta>0$. A constant improvement
does not give a percentage of that gap.

One direction is to prove a lower bound on the [cost of selecting
labels](docs/research/proximity-gap/paley-inclusion-cost.md) that holds
even for highly unequal sets. The [two-direction proof](docs/research/proximity-gap/paley-two-directions.md)
treats a restricted class of slowly expanding columns. For arbitrary
columns, the [short-stride example](docs/research/proximity-gap/paley-stride-obstruction.md)
shows why moment bounds alone leave room for large bias.

## Library foundation and build

The campaign uses the complete upstream ArkLib library as its canonical foundation,
including the original library overview below. Lean module and package names remain
`ArkLib` for compatibility. Upstream implementations and dependency versions take
precedence; downstream additions extend those APIs rather than supplying competing
implementations. See the [integration guide](docs/wiki/upstream-integration.md).

The default build includes `ArkLib`, `ArkLibExtensions`, `ProximityPrizeExtensions`,
and `ResearchProximityPrize`. The research root imports
`ArkLib.Research.ProximityGap.PROXIMITY_PRIZE_WORKBENCH`, which includes its generated
research module index. `ArkLib.lean` separately re-exports the complete canonical
library. Research and downstream extensions may import canonical ArkLib; canonical
ArkLib must not import either downstream layer. The December canonical pin has no inherited
source admissions. Some results require explicit hypotheses, including the supply of primes
for near-capacity codes. See the [integration record](docs/wiki/upstream-integration.md).

## Repository layout

- `ArkLib/`: library sources, downstream extensions, research and acceptance tests,
  with separate Lake ownership and import boundaries.
- `docs/`: project guides, research records, design documents and the knowledge base.
- `scripts/`: tooling and reproducible computational probes.
- `website/`: static library assets, blueprint sources and research websites.

The [repository map](docs/wiki/repo-map.md) explains the build surfaces; the
[layout guide](docs/wiki/repository-layout.md) records moved paths. Generated
website output belongs in ignored `build/site/`.

## Formal verification library foundation

ArkLib is a Lean 4 library for formally verifying **succinct non-interactive arguments of
knowledge** (SNARKs). It specifies interactive (oracle) reductions and proves their completeness
and security properties in Lean, from generic theorems about composition and lifting. ArkLib is part of the [verified-zkEVM effort](https://verified-zkevm.org/).

Upstream API documentation and the blueprint are published at
[verified-zkevm.github.io/ArkLib](https://verified-zkevm.github.io/ArkLib/).

## Library structure

The core of our library is a mechanized theory of **interactive oracle reductions**. The concepts
below describe the IOR theory shared by ArkLib's [two layers](#two-layers); their implemented
interfaces and results differ.

1. An **IOR** (interactive oracle reduction) is an interactive protocol between a prover and a
   verifier that reduces a relation $R_1$ on a public statement and a private witness to another
   relation $R_2$.
2. The verifier need not see the messages sent by the prover in the clear. It can instead make
   oracle queries to these messages through a specified oracle interface.
   - For example, one can view a message as a vector and query entries of that vector.
     Alternatively, one can view the message as a polynomial and query its evaluation at given
     points.
3. **Sequential composition** combines IORs with compatible relations (for example
   $R_1 \implies R_2$ and $R_2 \implies R_3$), preserving their security properties under the
   hypotheses of the relevant composition theorem. **Lifting** places an IOR's input and output
   statements and witnesses in a larger context, creating a **virtual** oracle reduction.
   - Sequential composition and lifting let us build existing protocols (for example Plonk) from
     common sub-protocols (for example zero check, permutation check and quotienting), and derive
     the security of the constructed protocol from that of its components.
4. Once we have specified the desired IOR, the next step is to turn it into a **non-interactive**
   argument of knowledge. This is often done in two steps:
   - We first apply the **(interactive) BCS transform**, which materializes the message oracles of
     an IOR using **(functional) commitment schemes**. A functional commitment scheme consists of
     a commitment algorithm and an opening argument for the correctness of the specified oracle
     interface. The transform replaces every oracle message from the prover with a commitment to
     that message, and runs an opening argument for each oracle query that the verifier makes to
     the prover's messages. These opening arguments may be batched.
   - We then apply the **Fiat-Shamir transform**, which removes interaction: the prover derives
     the verifier's random challenges by querying a hash function, modeled as a random oracle.

   [docs/project/roadmap.md](docs/project/roadmap.md) records which composition, lifting and transform interfaces are
   formalized in each layer.
5. Our formalization follows the view of IORs as the central information-theoretic object
   underlying modern SNARKs, and the current abstractions of the interactive BCS and Fiat-Shamir
   transforms. The scope also includes interactive arguments and commitment schemes whose security
   is computational: it rests on discrete-logarithm or pairing assumptions, on lattice assumptions
   such as Module-SIS, or on collision resistance of a hash function, or on an idealized model such
   as a hash function modeled as a random oracle.
   [docs/project/background.md](docs/project/background.md) surveys both the information-theoretic proof models and these
   computational arguments and commitments, with their security notions, the compilers that combine
   them into SNARKs, and the planned post-quantum and universally composable security results. It
   also compares ArkLib's interactive oracle reductions with the definitions in the literature.

Using this theory, we formalize proof systems in [`ArkLib/ProofSystem/`](ArkLib/ProofSystem/) and
commitment schemes in [`ArkLib/Commitments/`](ArkLib/Commitments/).

## Two layers

ArkLib has two layers that formalize the objects above. They coexist, and a theorem in one layer
does not by itself prove a theorem about the other.

- The **legacy layer**, [`ArkLib/OracleReduction/`](ArkLib/OracleReduction/), is the original
  formalization, in which an IOR is an `OracleReduction`.
- The **interaction layer**, [`ArkLib/Interactive/`](ArkLib/Interactive/), represents
  a protocol as an interaction tree, built on the polynomial functors and interaction trees of
  [PolyFun](https://github.com/Verified-zkEVM/PolyFun). It avoids the legacy layer's limitations
  and can express more protocols, in particular protocols whose protocol spec depends on earlier
  messages. It is meant to replace the legacy layer.

[docs/project/roadmap.md](docs/project/roadmap.md#priority-replace-the-legacy-layer) records what each layer formalizes and
how far the migration has progressed. [Current status](docs/design/00-current-status.md) records the
interaction layer's implemented interfaces and remaining gaps, and the
[design documents](docs/design/README.md) specify it.

The legacy layer has structural limits that the interaction layer removes: the protocol spec is
fixed in advance, provers are round-indexed state machines composed with casts, oracles must be
concrete data, and composition needs a bound from every oracle state. Two limits remain in part:
the interaction layer's verifier also decides only after the interaction, and its verdict is also
an `Option`, though rejection stays separate from a failure of the oracle computation.
[Limitations of the legacy layer](docs/design/legacy-layer-limitations.md) explains each one and
what the interaction layer does instead.

Developing the interaction layer is the project's priority. The migration proceeds in three
stages: feature parity, then porting protocols one at a time with a proved equivalence to the
legacy version, then deleting the legacy layer. The
[roadmap](docs/project/roadmap.md#priority-replace-the-legacy-layer) details the plan and its progress. Until
the port is complete, ArkLib makes no backward-compatibility guarantees and does not promise
deprecation periods.

## The δ* Programme

The library hosts an active research programme on the mutual-correlated-agreement
threshold `δ*` for smooth-domain Reed–Solomon codes — exact machine-checked
thresholds, the production-regime bracket, and the isolated open core. Start at
[`docs/wiki/deltastar-programme.md`](docs/wiki/deltastar-programme.md).

The research website at <https://proximityprize.pages.dev> summarizes current
results, their limitations, and the remaining proof obligations. Source lives in
[`website/deltastar-paper/`](website/deltastar-paper/); publishing is documented in
[`docs/wiki/research-site.md`](docs/wiki/research-site.md).

## Repository layout

Around the core:

- [`ArkLib/OracleReduction/`](ArkLib/OracleReduction/) and
  [`ArkLib/Interactive/`](ArkLib/Interactive/)
  hold the [two layers](#two-layers).
- [`ArkLib/ProofSystem/`](ArkLib/ProofSystem/) holds protocols and reusable protocol components.
- [`ArkLib/OracleReduction/InteractiveProof/`](ArkLib/OracleReduction/InteractiveProof/) holds public-coin interactive-proof
  security, currently using the legacy protocol representation.
- [`ArkLib/NonInteractiveArgument/`](ArkLib/NonInteractiveArgument/) holds protocol-independent NARG interfaces and security games.
  [`ArkLib/OracleReduction/NARG/`](ArkLib/OracleReduction/NARG/) connects them to legacy non-interactive reductions
  (`Adapter.lean`) and holds the canonical Fiat–Shamir transform (`FiatShamir/`).
- [`ArkLib/Security/`](ArkLib/Security/) holds shared game execution and private-coin operations that depend on neither interaction layer.
- [`ArkLib/Commitments/`](ArkLib/Commitments/) holds commitment schemes and opening arguments.
- [`ArkLib/Data/`](ArkLib/Data/) holds supporting mathematics: coding theory, proximity gaps,
  polynomials and probability.
- [`ArkLib/ToCompPoly/`](ArkLib/ToCompPoly/) and [`ArkLib/ToMathlib/`](ArkLib/ToMathlib/) hold
  local bridges to, and extensions of, ArkLib's dependencies.
- [`ArkLib/Tests/`](ArkLib/Tests/) holds compile-time acceptance tests.

ArkLib depends on [Mathlib](https://github.com/leanprover-community/mathlib4),
[VCVio](https://github.com/Verified-zkEVM/VCVio) (oracle computations, probability, resource
accounting and cryptographic games), [CompPoly](https://github.com/Verified-zkEVM/CompPoly) (computable
polynomials and fields) and, through VCVio, PolyFun. [`lake-manifest.json`](lake-manifest.json)
records the exact revisions.

## What is formalized

[docs/project/roadmap.md](docs/project/roadmap.md) is the status catalog. It lists each formalized protocol and commitment
scheme (Sum-check, FRI, batched FRI, Binary Basefold, ring switching, FRI-Binius, Spartan, Plonk,
KZG, Hachi and STIR components) with its headline theorems, error bounds and known limitations,
says which implementations are executable, and lists the work in progress and planned directions.

## Build and check

Use [elan](https://github.com/leanprover/elan) to install the pinned Lean toolchain and
[uv](https://docs.astral.sh/uv/) to run the Python validation tools.

1. Clone the repository and enter it.
2. Fetch the precompiled Mathlib cache:

   ```bash
   ./scripts/lake-locked.sh exe cache get
   ```

3. Build the library:

   ```bash
   ./scripts/lake-locked.sh build
   ```

4. Run the full local validation, which is what CI runs:

   ```bash
   ./scripts/validate.sh
   ```

   It builds all four libraries and the acceptance tests, checks the canonical and test
   warning budgets, and runs the source-policy and compiled runtime checks.

[`docs/wiki/quickstart.md`](docs/wiki/quickstart.md) explains each check and which one to run for
which change.

## Where to go next

- Learn the legacy API from the
  [interactive oracle reductions concept page](docs/kb/concepts/interactive-oracle-proofs.md).
- Learn the interaction layer from the [design documents](docs/design/README.md).
- Find where a topic lives with the [repository map](docs/wiki/repo-map.md).
- Look up a paper's formalization status in the [knowledge base](docs/kb/README.md).
- Read the [agent and contributor wiki](docs/wiki/README.md) for conventions and workflows.

## Contributing

Contributions are welcome. Start with [CONTRIBUTING.md](CONTRIBUTING.md) for the review process,
style and naming, and [AGENTS.md](AGENTS.md) for the one-screen guide to the repository. Open
downstream tasks are in the [issue tracker](https://github.com/SlopDotCash/proximityprize/issues).

No admitted proof may merge into `main`: every declaration in the library depends only on
`propext`, `Classical.choice` and `Quot.sound`. A result whose proof is still open is tracked as
an issue until it is proved.

To discuss larger contributions, open an issue or contact
[the maintainers](mailto:qvd@andrew.cmu.edu).

## Releases

Releases follow the Lean and Mathlib stable release cycles. A tag is created when the Lean
toolchain changes on `main`.

## License

ArkLib is licensed under the [Apache License 2.0](LICENSE).
Contributors keep the copyright in their contributions. "ArkLib Contributors" in file headers
means the people and organizations recorded in the Git history; see
[contribution policy](CONTRIBUTING.md).
