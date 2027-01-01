# 8AT implementation notes · Teams along a line or in a hierarchy

Follow `[Gre94]`, Definition 6.2 and Theorem 6.3. The chapter gives no proof and refers to `[GrWe86]`. The proof here is our own, and the papers were not compared.

1. **One definition for lines and hierarchies.** In [Teams.lean](../GameTheoryLib/Coalitional/Teams.lean), a team has a highest member, the boss, and no gaps below the boss. In a line, this is the same as a consecutive coalition (`exists_isTeam_iff`).
2. **From the bottom to the top.** The payoff of player `i` is the best one as the boss of a team in which the others get at least the payoffs that they already have. In Lean, this is a recursion along `<`.
3. **Splitting the players.** The best team of a highest player is one part. The best teams of the other players do not meet it. This is the only step that needs that the players above each player form a chain.
4. **Without transferable utility first.** The theorem for `NTUGame` needs a bound for the payoffs of a team. The theorem for `CoalitionalGame` follows from it.
5. **The example.** [ThreeTowns.lean](../GameTheoryLib/Examples/Coalitional/ThreeTowns.lean) is our own, with the river from the text in §6.

**Compared with the source.**

- The source has the new game `V_c`, in which a coalition is split into its consecutive pieces. Here only the teams matter: if no team can improve, then no coalition that is split into teams can improve. With transferable utility, we assume that each coalition is worth at most the sum for some partition into teams.
- The source has the same payoffs for the players `1, …, t` for all `t`. Here this is the statement for each `R` that contains all players below its members.
- Hierarchies are not in the source. `[Dem04]` studies them.

Not covered: coalitions that are paths in a tree, games with infinitely many players, and the applications to public goods.
