# 5BB implementation notes · Common knowledge of actions, and no speculation

Follow `[Gea94]`: the theorem and the corollary in §6, the theorem at the end of §9, and the nonspeculation theorem in §10.

1. **The sure-thing principle.** In [CommonActions.lean](../GameTheoryLib/Information/Knowledge/CommonActions.lean), the rule gives an action for each set of states. The principle is for any nonempty family of disjoint sets, so the theorem is also true for infinitely many states.
2. **Equilibria.** They use the optimal rules of phase 5BA, so the players can also have information that is not a partition. Each player has an own prior.
3. **The same information.** The new partition has the public event as one class. We use the first part of the theorem on harmless information from phase 5BA: on a self-evident event, a single action is not better than the optimal rule.
4. **No speculation.** The chapter compares with a player who ignores the information. This is the partition with one class.
5. **The example.** In [TwoEnvelopes.lean](../GameTheoryLib/Examples/Information/TwoEnvelopes.lean), the money is a natural number. So Lean can check all cases in which the bet looks good.

**Compared with the source.**

- The chapter states the nonspeculation theorem for partitions. It also says in §17 that the three conditions are enough, and we prove this version.
- The theorem says that the safe actions are an equilibrium, but the proof in the chapter does not show this. We add this step.
- Phase 5L has Bayesian games with types and mixed actions. Here the states, the information sets and pure actions are enough.

EconCSLib and LeanInfoTheory are not used here.

Not covered: the theorem on rational expectations in markets (§11), the dynamic models (§§7 and 12, but the repeated prisoners' dilemma of §12 is in [phase 10O](10O.md)), and infinitely many states (§13).
