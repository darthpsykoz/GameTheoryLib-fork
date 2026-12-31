# 2AY implementation notes · Rules that lead almost always to a goal

Follow `[Palf02]`, §2.3.2, pages 2299–2300. The source describes the rules of Abreu and Matsushima and the idea of the proof in words. The exact assumptions and the details are our own. We did not compare them with the paper `[AM92]`.

1. **Favorite lotteries.** The source says that lotteries exist that separate the preferences of a player. In [FavoriteLottery.lean](../GameTheoryLib/NormalForm/FavoriteLottery.lean), we give a formula: start with equal probabilities and go a fixed distance in the direction
   of the centered utility. One formula for all utilities also separates two different players. We need this below.
2. **The fine for the first liar.** In the source, one fine is for all players who are the first to lie. If a player stops to lie, then others may become the first liars, and their fines can hurt this player. So in
   [VirtualImplementation.lean](../GameTheoryLib/NormalForm/VirtualImplementation.lean), we compare pairs of players. If $j$ is a first liar compared with $l$, then the outcome is the favorite lottery of $l$. So $l$ likes the fine of $j$.
   This is why no two players may have the same preferences.
3. **A tiny fine for each lie.** If nobody else lies in round $k$, then a lie in this round changes nothing in the last case. The tiny fine makes it strictly worse.
4. **Three players.** The report of all players but one decides in each round. This needs three players.
5. **The elimination.** By `IsStrictEliminationResult.eq_survives` from 2M, the order of the elimination does not matter. So we remove false types first, and then the lies in each round, one round after the other. The better message is always one that is still there.
6. **Possible states.** The planner knows a set $D$ of possible profiles of types. The condition about different players is only needed in these states.
7. The example in [SecondChoice.lean](../GameTheoryLib/Examples/NormalForm/SecondChoice.lean) is our own.

Not covered: two players, infinitely many types, incomplete information (§3.3.4), and exact implementation with weakly dominated messages.
