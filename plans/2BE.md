# 2BE implementation notes · Games with many players

`[KhS02]` is a survey of games with a continuum of players. We formalize the version for finitely many players. Corollary 10 is about this, and note 88 says that the Shapley–Folkman theorem was used for a finite set of actions. The chapter has no proof of this kind, so the proofs here are our own.

1. **Classes of actions.** In [LargeGames.lean](../GameTheoryLib/NormalForm/LargeGames.lean), each action of each player has a class, and the payoffs depend on the distribution of the classes. If the class is the action, then we get the model of §3.1 with one group of players. If the class is a pair of a group and an action, then the payoffs can depend on what each group does.
2. **Almost a fixed point.** We already have a fixed-point theorem for mixed actions ([SimplexProduct.lean](../GameTheoryLib/MathlibExtras/SimplexProduct.lean)) and the Shapley–Folkman theorem ([ShapleyFolkman.lean](../GameTheoryLib/MathlibExtras/ShapleyFolkman.lean)). Together they give a pure profile that is best against a distribution close to its own.
3. **Two meanings of a deviation.** In the source, the distribution stays the same if one player moves. In a game with finitely many players, the move changes the distribution. The theorems cover both.
4. **Examples.** Both examples are our own. [SeekersAvoiders.lean](../GameTheoryLib/Examples/NormalForm/SeekersAvoiders.lean) shows that the error cannot be zero. [SensitivePlayer.lean](../GameTheoryLib/Examples/NormalForm/SensitivePlayer.lean) shows that the payoffs need a common modulus of continuity.

**Compared with the source.** Corollary 10 is about a compact metric set of actions and a *tight* sequence of games, and it claims a small error for *all* players. Tightness says nothing about a small part of the players, and [SensitivePlayer.lean](../GameTheoryLib/Examples/NormalForm/SensitivePlayer.lean) is a counterexample. The claim needs compactness instead of tightness, or "all players except a small part" instead of "all players". For a finite set of actions, `exists_forall_card_exists_gain_le` gives both versions.

Not covered: the theorems for a continuum of players, infinite sets of actions, and Loeb spaces.
