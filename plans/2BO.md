# 2BO implementation notes · Bargains around a bad law

Follow `[BeKo02]` §3. The chapter describes the results in words. The proofs here are our own.

1. **Known costs.** In [BuyingRights.lean](../GameTheoryLib/NormalForm/BuyingRights.lean), a contract has a choice of care and a payment in any direction. The reply of the injurer can depend on the whole offer.
   An equilibrium is subgame perfect, because each offer gets a best reply. The sum of the costs does not depend on payments, and this gives the result for all real numbers `cost`, `damage` and `liability`.
2. **Unknown costs.** The chapter assumes a positive density. We only need that the probabilities are strictly increasing. The formulas with the density are separate theorems.
3. **The noisy factory.** In [NoisyFactory.lean](../GameTheoryLib/Examples/NormalForm/NoisyFactory.lean), the costs are uniform. The chapter compares how often the two laws are not efficient. We compare how much is lost on average.
4. **The laundry.** In [LaundryAndFactories.lean](../GameTheoryLib/Examples/Coalitional/LaundryAndFactories.lean), we compute the worths from the incomes of the firms. The bargaining set is the usual one of the library, with the theorem for three players from phase [8AR](8AR.md).

**Compared with the source.**

- In §3.3, the text for `v(3) = 1` says that firm 1 earns 9. It must be firm 3. This is only a misprint.
- The chapter uses the bargaining set `M**` without a definition. We use the bargaining set of Maschler, Solan and Zamir, which is for single players against single players. The points of the chapter are also in this set.
- The chapter says that the worths are the same for all assumptions about the other firms. We take the income that a coalition can be sure of.

EconCSLib and LeanInfoTheory are not used here.

Not covered: bargaining with offers in turns, the general theorem of Myerson and Satterthwaite for this model, and the Shapley value and nucleolus of the two games.
