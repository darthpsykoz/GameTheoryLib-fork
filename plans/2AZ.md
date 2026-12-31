# 2AZ implementation notes · Equilibria that no group can break

Follow `[LT11]`, §1.5.4.2: the definition of strong and `k`-strong equilibria, equation (1.16), and Theorem 33.

1. **The definition.** Read literally, formula (1.16) says that no player at all gains from the change of a group, not even a player outside of it. The text of the source is weaker: it says that not all members of the group can gain. We follow the text. This is the usual definition of Aumann. See [StrongEquilibrium.lean](../GameTheoryLib/NormalForm/StrongEquilibrium.lean).
2. **Theorem 33 of the source is not correct as it is stated.** It says that the strong equilibria are the Nash equilibria that are Pareto optimal. [TwoOfThree.lean](../GameTheoryLib/Examples/NormalForm/TwoOfThree.lean) has a counterexample with three players for one direction, and one with two players for the other
   direction. We prove the correct version for two players: no profile is better for both players.
3. **Congestion games.** Holzman and Law-Yone (`[HL97]`) show that strong equilibria exist if each player uses one resource. We know the result but not the text of the paper. The proof in [StrongCongestion.lean](../GameTheoryLib/NormalForm/Potential/StrongCongestion.lean) is our own. The players can have different sets of
   resources to choose from.
4. **Channels.** The games in `ChannelChoice` (`[LT11]` §9.3) and `SharedChannels` are examples. In the collision game of the source (Example 34), two users decide to send or to wait. We do not treat this small example.

Not covered: mixed strong equilibria, players who use several resources, and robust equilibria (§1.5.4.3).

`SequentialRules.IsStrongEquilibrium` in [VetoCore.lean](../GameTheoryLib/ExtensiveForm/VetoCore.lean) is the same idea for sequential voting rules. The two definitions are not connected.
