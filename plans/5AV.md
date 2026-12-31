# 5AV implementation notes · Goals with private information

Follow `[Palf02]`, §3.1–3.2: Definitions 16–19, Example 5, and Theorems 20–22. This continues the implementation theory of 2R, with the same `Mechanism`.

1. **Beliefs.** `BayesianDomain` in [Implementation.lean](../GameTheoryLib/Information/Bayesian/Implementation.lean) has weights for all type profiles and each player. Only proportions matter, so conditional beliefs and a common prior are both possible. The source also uses conditional beliefs, without a common prior.
   `BayesianGame` from 5L has a common prior, so we do not use it here. Only pure strategies are considered, as in the source.
2. **Bayesian monotonicity.** Definition 19 of the source does not say that the other outcomes are independent of the type of the player who objects. The proof of Theorem 21 says that this is easy to add, but we do not see how to keep the inequalities for all types. The independence is a necessary condition anyway,
   as the proof of Theorem 20 shows. So we put it into the definition. See the [errata](HGT-errata.md#objections-that-depend-on-the-own-type).
3. **Best outcomes.** Theorem 22 of the source asks for a best outcome of each player, and it must be strictly better for this player than the best outcomes of the others. Another outcome could still be best for two players, and then the argument with the highest number does not work, see the [errata](HGT-errata.md#best-outcomes-for-two-players).
   So we assume that no outcome is best for two players. This is true in the exchange economies of Theorem 21. The best outcome may depend on the own type here, because players name it in their message.
4. **The rules.** An objection has a number, an outcome and a function. In the source, it is a function or a number. With both, a player can win against other objections without a change of the own wish in all other cases.
5. **The example.** In [ExtraMessage.lean](../GameTheoryLib/Examples/Information/ExtraMessage.lean), all strategies are checked by a calculation in the kernel. Some numbers of the source are hard to read in our copy. We checked that the claims of the source hold for the numbers that we use.

Not covered: types that are not possible (Jackson's theorem), two players in general, refinements (§3.3), and virtual implementation with private information.
