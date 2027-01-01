# 2BQ implementation notes · Savage's theorem on probabilities

Follow `[Fis94]` §6, Theorem 6.1. The chapter states the theorem and refers to the book of Savage (1954), which was not read. The proof here is our own, and it uses well-known ideas.

1. **Rules.** In [FineComparison.lean](../GameTheoryLib/NormalForm/FineComparison.lean), the main tool is the rule for two parts: compare `A` with `A'` and `B` with `B'`, and then compare the unions.
2. **Halves.** Put parts of an event on two balanced sides, and make the rest smaller and smaller. The limit gives two halves that are equally likely.
3. **The measure.** In [SavageProbability.lean](../GameTheoryLib/NormalForm/SavageProbability.lean), halve the set of all states again and again. Count how many of the $`2^n`$ parts fit into an event. Errors are at most a few parts, and they vanish in the limit.
4. **The converse.** It is enough that each event has a half of its probability.
5. **The example.** In [RandomNumber.lean](../GameTheoryLib/Examples/NormalForm/RandomNumber.lean), the share of the first `n` numbers has a limit along an ultrafilter from Mathlib.

**Compared with the source.**

- In S5, the source asks for a partition into small events. We ask for finitely many small events that cover all states. This is the same, because we can remove the overlaps.
- The source calls the result a probability measure, and says later that it only has to be additive for finitely many events. So we do not use the measures of Mathlib.
- The source asks for `0 < c < 1` and an event with a positive probability in the last part. We also allow the other cases.
- The source does not state the converse.

EconCSLib and LeanInfoTheory are not used here.

Savage's theorem on acts (Theorem 7.1) is in [phase 2BR](2BR.md).

Not covered: Villegas' condition for probabilities that are additive for infinitely many events.
