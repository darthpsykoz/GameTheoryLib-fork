# 2BC implementation notes · Random places for three sellers

Follow `[GT92]`, §4.1. The source reports the result of Shaked in one sentence, without a proof. The paper of Shaked was not read, so the proof here is our own.

1. **Shares.** In [ThreeSellers.lean](../GameTheoryLib/NormalForm/ThreeSellers.lean), give the share at $a$ if the places $a$, $u$ and $v$ are different. Use the left and the right market from [2AA](2AA.md).
2. **Integrals.** Average over $v$ and then over $u$. On each piece, the function is a polynomial of degree at most two. The borders of the pieces do not matter.
3. **From the game to the integrals.** The order of the sellers does not matter, so let the third seller be the first one in the list. Then draw the two other places one after the other with [ProductMeasure.lean](../GameTheoryLib/MathlibExtras/ProductMeasure.lean).
4. **The equilibrium.** By [ContinuousGames.lean](../GameTheoryLib/NormalForm/ContinuousGames.lean), it is enough to look at deviations to fixed places.

**Differences from the source.** The source says that the sellers use these random places. We prove that this is a Nash equilibrium. We also say that all places outside of the middle half are worse.

Not covered: whether there are other equilibria in which all sellers use the same mixed strategy, the equilibrium of Osborne and Pitchik in which one seller stays in the middle, and other distributions of the customers.
