# 2BR implementation notes · Savage's theorem on choices between acts

Follow `[Fis94]` §7, Theorem 7.1. The chapter describes the steps of the proof in a few lines and refers to the books of Savage (1954) and Fishburn (1970), which were not read. The proof here is our own.

1. **Probabilities.** In [SavagePreference.lean](../GameTheoryLib/NormalForm/SavagePreference.lean), compare bets with the same prize. Then [phase 2BQ](2BQ.md) gives the probability.
2. **Shares.** An outcome between a good and a bad one is as good as a bet with a fixed share, in each event.
3. **Utility.** In [SavageUtility.lean](../GameTheoryLib/NormalForm/SavageUtility.lean), replace all outcomes of an act by the best and the worst one. This is a bet, and its probability is the expected utility.
4. **All outcomes.** Different choices of the best and the worst outcome give the same utility after scaling. So they fit together.
5. **The converse.** Divide the expected utility into the part for an event and the part for the other states.
6. **The example.** [NumberPrizes.lean](../GameTheoryLib/Examples/NormalForm/NumberPrizes.lean) uses the random number of phase 2BQ.

**Compared with the source.**

- The source reduces acts to lotteries and then uses the theorem of von Neumann and Morgenstern. We replace outcomes directly. So we do not have to show that each lottery comes from an act.
- In P3, the source uses a conditional preference in an event. We change an act only in this event. By P2, this is the same.
- The source also has condition P7 and covers acts with infinitely many outcomes. We do not use P7, and the result is only for acts with finitely many outcomes.
- The source does not state the converse. We only show it for finitely many outcomes.

EconCSLib and LeanInfoTheory are not used here.

Condition P7, acts with infinitely many outcomes, and the theorem that the utility function is bounded are in [phase 2BS](2BS.md).
