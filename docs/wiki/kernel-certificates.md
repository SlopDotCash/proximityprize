# Large numeric kernel proofs

Use ordinary kernel-checked certificates for finite arithmetic and explicit prime witnesses.
Mathlib's `norm_num` primality extension can produce very deep proof terms above 25 bits.
Increasing a global recursion limit can hide the shape of the problem without making the
certificate shallower.

For a closed natural-number primality goal, use:

```lean
import ArkLib.ToMathlib.NatPrimeCheckpoint

example : Nat.Prime 4294968833 := by
  prime_checkpoint
```

The tactic uses Mathlib's `MinFacHelper` steps and stores a proved checkpoint every 128 steps.
The kernel checks every auxiliary theorem, including its divisibility and remainder evidence.
Meta-level factor search supplies candidate certificates; it does not supply an axiom or invoke
`native_decide`. Composite candidates are rejected. Arithmetic expressions supported by
`norm_num`, such as `2 ^ 8 + 1`, are accepted as well as numeral literals.

When one theorem contains many large prime witnesses, prove their primality as separate private
theorems and reuse those proofs in the finite-set argument. This keeps each declaration's
elaboration budget bounded. The numerical witnesses and mathematical conclusion stay explicit.
For modular congruences, `norm_num [Nat.ModEq]` produces arithmetic evidence without a long
recursive `decide` reduction.

For closed arithmetic comparisons, `decide +kernel` can avoid the elaborator's large-numeral
simplification path while checking the full decision in the kernel. Use it only for decidable
goals with explicit numerical data; unfold a named predicate if instance search cannot expose
its decision procedure. The production moment and subset-count diagnostics use this mode
without changing their numbers or conclusions. Large primality searches still need the
checkpoint tactic above.

After the imports are built, check the file with `scripts/pg-iterate.sh <file>` and print the
axioms of the public result. Follow the shared build rules in [quickstart.md](quickstart.md).

Large finite index types have a separate issue: reducing a polynomial coefficient can expand
an entire specialized finite sum. Prove coefficient, evaluation, and degree facts with a
symbolic length first. If specialization still forces that reduction, package the explicit
construction into a proved existence specification, including equality to the construction,
and select its witness with `Classical.choose`. The specification then supplies the public
facts while the kernel keeps the large finite sum behind the choice boundary. This uses only
the standard choice principle and preserves a proved equality to the original polynomial;
see the difference-polynomial construction in
[`ScaleBracketFull.lean`](../../ArkLib/Data/CodingTheory/ProximityGap/ScaleBracketFull.lean).

The kernel can re-run a closed computation that the proof only meant to cite. During definitional
unfolding (`lazy_delta_reduction`) it calls its built-in natural-number evaluation whenever
neither side of a comparison has a free variable, and `HAdd`/`HMul` unfold to `Nat.add`/`Nat.mul`
through their reducibility hints. A closed term such as a dynamic-programming total, compared
against a numeral or against another closed sum over large finite sets, is then evaluated in full:
in `ListCongruenceEighthR16` this re-ran a 129-second, 7 GB dynamic program and then began
enumerating set intersections past 18 GB. The fix keeps the kernel's comparisons open: state the
assembly lemma generically in the data (a variable family `F` instead of the concrete sets), use
the certified values of the dynamic program only by rewriting, and where a definitional equality
must stay symbolic add an instance argument such as `[NeZero 16]` so the right-hand side is not
closed. The repaired file compiles in under a minute at a 5.4 GB peak, with no statement changed.

Concrete `Finset`s over large finite function types, for example `Fin 42 → Fin 10`, should be kept
irreducible (mark their definitions `@[irreducible]` and work through characterising lemmas). Otherwise the elaborator and
the `constructorNameAsVariable` linter unfold `Finset.univ` of the Pi type and hit `maxRecDepth`;
see `AnchoredHalfRateSponsorList`.

A related trap: unfolding a definition whose body mentions `Fintype.card (Fin N)` at a numeral
argument can make the kernel's literal arithmetic evaluate the cardinality by running
`List.finRange` for all `N` steps. At `N = 2^30` this exceeded 9 GB in
`CarbonMCAGenCurveIntervals` (kernel time grows from 33 ms at `2^8` to 43 s and 4 GB at `2^18`).
Rewrite with `Fintype.card_fin` before the numeral is exposed, for example
`rw [prizeDimension, Fintype.card_fin] <;> rfl` in a small helper lemma; the same check then
takes under 10 ms.
