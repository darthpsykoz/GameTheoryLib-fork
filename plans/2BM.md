# 2BM implementation notes · From comparisons to numbers

Follow `[Fis94]` §4, Theorem 4.4, and §6, Theorem 6.2. The chapter refers to other papers for the proofs. The proofs here are our own. Lotteries are from [2BG](2BG.md).

1. **Lotteries.** In [PartialPreference.lean](../GameTheoryLib/NormalForm/PartialPreference.lean), the multiples of `p - q` for comparable lotteries form a convex cone. The continuity condition
   says that a small change in a direction of the cone stays in the cone. Then Mathlib's extension theorem of Riesz gives a utility function. The vector space can have any dimension.
2. **Events.** In [ComparativeProbability.lean](../GameTheoryLib/NormalForm/ComparativeProbability.lean), use Farkas' lemma with rational numbers. The multipliers become numbers of copies after
   a multiplication with all denominators.
3. **The example.** In [FiveTeams.lean](../GameTheoryLib/Examples/NormalForm/FiveTeams.lean), the weights have exactly four ties between events that do not overlap. All other ties come from them. The fan breaks these ties
   in a way that is not possible with probabilities. Lean checks all 1024 pairs of events.

**Compared with the source.**

- The chapter asks for a partial order in Theorem 4.4. We do not need that the preference is transitive.
- In the condition S4', the chapter writes `A ≽ B` without a definition in this section. We read it as in §3 of the chapter: `A` is more likely than `B`, or neither is more likely than the other.
- The chapter says that finitely many states need a more general condition than S4, and gives no example that shows this. It is known that Kraft, Pratt and Seidenberg (1959)
  found the first one, with five states. We did not read their paper, and the numbers here are our own.

EconCSLib and LeanInfoTheory are not used here.

The theorem of Savage for infinitely many states (Theorem 6.1) is in [phase 2BQ](2BQ.md).

Not covered: comparable differences (Theorems 3.4 and 3.5). Some utilities that are not linear (§5) are in [phase 2BN](2BN.md).
