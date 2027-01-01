# 5AY implementation notes · What players must know to reach an equilibrium

Follow `[HiKo02]`, §15. The results are from Aumann and Brandenburger (1995), which we did not compare.

1. **The model.** [EquilibriumConditions.lean](../GameTheoryLib/Information/Knowledge/EquilibriumConditions.lean) adds actions and payoff functions to the `BeliefSpace` from 5P. The source describes the model in words only.
2. **Conjectures.** `conjecture i ω a` is the probability that the others play as in `a`. So we do not need a type for the actions of the others. `conjectureAbout i ω j` is the law of one action.
3. **Knowledge.** "Know" means to believe with probability one. This is weaker than knowledge, so the theorems are stronger.
4. **Known conjectures.** The law of the actions after a change of the own action only depends on the conjecture. So it is a product law, and the expected payoff is the one of the mixed extension.
5. **The common prior.** The source does not prove the independence. Our proof uses the smallest belief subspace that contains the true state. There, all conjectures are constant. So the own action is independent of the actions of the others. An induction over the players gives a product.
6. **The example.** [TwoBettors.lean](../GameTheoryLib/Examples/Information/TwoBettors.lean) is our own. It shows that Theorem 11 needs the condition (a), and that Corollary 13 needs the common prior.

**Compared with the source.** In Corollary 13, the source says that the prior gives a positive weight to the event that the game is played. We ask for a positive probability of the true state, because a prior says nothing about states of probability zero. Sets of states and actions can be infinite, but beliefs have finite support.

Not covered: examples that show that the condition (b) is needed, and the relation to correlated equilibria.
