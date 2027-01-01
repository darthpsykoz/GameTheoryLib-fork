# 2BP implementation notes · Laws, vetoes and agencies

Follow `[BeKo02]` §4, which describes a model of Eskridge and Ferejohn (1992). Their paper was not read. The chapter gives the results for one picture of the ideal points (Diagram 1), without proofs.

1. **The model.** In [LawMaking.lean](../GameTheoryLib/NormalForm/LawMaking.lean), the House, the Senate and the President choose one after the other. A plan says what each of them does after each proposal. In an equilibrium, each decision is a best one in each situation. So the equilibria are subgame perfect.
2. **The vote after a veto.** Here all members of both houses count. In a vote, strange equilibria are possible, because one vote often changes nothing. So we assume that nobody votes against the own interest. Members who are indifferent can vote in both ways.
3. **Existence.** The policies that can pass are a compact set, if people agree when they are indifferent. This holds for all ideal points.
4. **Results.** To show that an equilibrium gives a policy, look at proposals a bit next to it. All people strictly prefer them to the status quo, so they pass.
5. **The example.** [CleanAirAct.lean](../GameTheoryLib/Examples/NormalForm/CleanAirAct.lean) has numbers in the order of Diagram 1.

**Compared with the source.**

- The source says that the result of legislation is `2 S - q`. This needs `H ≤ 2 S - q`, which holds in the diagram. In general, it is the larger one of `H` and `2 S - q`.
- For delegation, we do not need the position of the status quo.
- The votes of the majority are decisions of the median member. The theorem `majority_of_median` gives the reason for strict preferences.

EconCSLib and LeanInfoTheory are not used here.

Not covered: other orders of the ideal points for the delegation and veto games, and policies with more than one dimension.
