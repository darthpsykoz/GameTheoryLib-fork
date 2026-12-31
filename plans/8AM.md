# 8AM implementation notes · Random choices that small groups cannot rig

Follow `[Lin94]`, Example 4.6 (pages 1382–1383) and Example 4.7 (page 1384).

1. **The baton game.** In [BatonGame.lean](../GameTheoryLib/Coalitional/BatonGame.lean), the state of the game is the list of the earlier holders, the holder and the set of all others. The plan of the group sees all of it. The source says that the best plan is to pass the baton out of the group. We prove it.
2. **The recursion.** Use the recursion of the source. On page 1383, one of the initial conditions is $f(s,s+1)=0$, see the [errata](HGT-errata.md#the-start-of-the-baton-game). This cannot be right: for $s=0$, the last player is a member of the group. We use $f(0,t)=1$ for $t\ge1$.
3. **The upper bound.** Compare $f$ with $t/(\varepsilon(s+1)^{1-\varepsilon})$ by induction. Then choose $\varepsilon=1/\log(s+1)$.
4. **The equality game.** In [EqualityGame.lean](../GameTheoryLib/Coalitional/EqualityGame.lean), a number is a pair. This replaces the remainder modulo $\sqrt n$. Count the numbers for which a cheating player succeeds.
5. **The lower bound for two players.** The product inequality of [8AG](8AG.md) gives it directly.

**Differences from the source.** The source mentions that, by Ajtai and Linial, the influence is of the order $t/n$ for groups of the size $n/\log n$. Our bound has an additional factor $\log n$. So it shows that the chance goes to zero for groups that are much smaller than $n/\log n$. The lower bound for two players is for
games in the standard form with coins.

Not covered: the bound of Ajtai and Linial, protocols for other functions of two numbers, and more than two players in the equality game.

The protocol of Alon and Naor is in [8AN](8AN.md).
