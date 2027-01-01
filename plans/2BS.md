# 2BS implementation notes · Savage's theorem for all acts

Follow `[Fis94]` §7, Theorem 7.1, with the condition P7. The chapter says that P7 extends the result from simple acts to all acts, and refers to the books of Savage (1954) and Fishburn (1970), which were not read. The proof here is our own.

1. **Expected values.** In [AdditiveIntegral.lean](../GameTheoryLib/NormalForm/AdditiveIntegral.lean), define the expected value of a bounded function as a supremum of finite sums. Mathlib's integral needs a measure that is additive for infinitely many events, so it does not fit here.
2. **Opposite preferences.** In [SavageIntegral.lean](../GameTheoryLib/NormalForm/SavageIntegral.lean), collect the conditions that stay true for the opposite preference with the utility `-u`. Then each lower bound also gives an upper bound.
3. **Bounded utility.** If the utility is not bounded, then there is an act that is better than each outcome. This contradicts P7.
4. **Simple acts below.** Approximate an act from below by acts with finitely many outcomes. This is easy where there is a worse outcome.
5. **The worst outcomes.** Let all outcomes in an event be nearly as bad as possible. Divide the event into two halves, and improve the act in one of them. Then P7 gives a lower bound for the other half.
6. **The converse.** It is in [SavageCharacterization.lean](../GameTheoryLib/NormalForm/SavageCharacterization.lean).
7. **The example.** In [RandomWait.lean](../GameTheoryLib/Examples/NormalForm/RandomWait.lean), a random wait is always finite, but worse than each fixed wait.

**Compared with the source.**

- The source writes the expected utility as an integral, and the probability only has to be additive for finitely many events. We define this integral.
- The source states P7 with a conditional preference. We change the acts only in the event, and allow all acts in the other states. By P2, this is the same.
- The source does not state the converse.

EconCSLib and LeanInfoTheory are not used here.

Not covered: probabilities that are additive for infinitely many events (Villegas' condition), and utilities that depend on the state.
