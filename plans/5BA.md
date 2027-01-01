# 5BA implementation notes · Mistakes with information

Follow `[Gea94]` §17. The chapter states the results without proofs, and refers to Geanakoplos (1989) and Samet (1990). The proofs here are our own.

1. **Information sets.** In [InformationErrors.lean](../GameTheoryLib/Information/Knowledge/InformationErrors.lean), `P : Ω → Set Ω` is any function. Phase 5O uses equivalence relations. These are the special case `fun ω => {ω' | r ω ω'}`, and it satisfies all three conditions.
2. **Optimal rules.** The person takes each information set at face value. We compare sums with the prior, not conditional expectations. So a set with probability zero gives no condition.
3. **One induction for all theorems.** In a self-evident event, take a state with an information set that is not inside a larger one. Remove this set (if information is nested) or the states with exactly this set (if the person knows what they know). The rest is self-evident again.
4. **The converse.** For each condition that fails, there is a bet with at most three states that matter. All states have the same probability.
5. **The example.** [BloodTest.lean](../GameTheoryLib/Examples/Information/BloodTest.lean) has the three doctors and the scientist of the chapter.

**Compared with the source.**

- The theorem on decisions is the same. The rule `g` for the partition does not have to be optimal.
- In the theorem on bets, the chapter has a weaker condition than nested information (positively balanced). We use nested information.
- In the theorem on disagreement, the chapter also has a weaker condition (balanced). We use the condition of Samet: a person knows what they know.

EconCSLib and LeanInfoTheory are not used here.

Not covered: (positively) balanced information and the proof that these conditions are necessary, and equilibria of games with information that is not a partition.
