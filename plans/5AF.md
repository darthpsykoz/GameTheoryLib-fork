# 5AF implementation notes · Two players learn to share

Follow `[LT11]` §5.6.2 (pages 147–149). The book gives Theorem 156 without a proof. The proofs here are our own.

1. In [SharingGame.lean](../GameTheoryLib/Repeated/Learning/SharingGame.lean), the demands are real numbers, and demands that are not feasible pay
   nothing. The payoff of a player rises strictly with the own share, and it is zero for the share zero. We do not use the discounted payoff of the
   book, since fictitious play does not depend on it.
2. For fictitious play with infinitely many actions, only the sums over the past rounds matter (`TwoPlayerGame.isFictitiousPlay_iff_sum_le` in
   [FictitiousPlayTwoPlayer.lean](../GameTheoryLib/Repeated/Learning/FictitiousPlayTwoPlayer.lean)). For this, two lemmas of this file no longer need
   finitely many actions.
3. Let the first demands be `a` and `b`. Assume that the first player may ask for `v - b`, and the second one for `v - a`. By induction, the other player
   only asked for `b` or `v - a` so far. A demand up to `a` always works. A demand between `a` and `v - b` works only against `b`. All larger demands
   never work. So the best demand is `a` or `v - b`.
4. The first player asks for `a` if `b` had at most the share `u₁(a) / u₁(v - b)` of the past rounds. The second one asks for `b` if `a` had at most the
   share `u₂(b) / u₂(v - a)`. The first of these numbers is larger if and only if `(a, v - a)` has the larger product of the payoffs.
5. As long as both players do the same, both shares are equal. One round changes them less and less. So they come between the two numbers at some time.
   From then on, one player always insists and the other one always gives way. If the shares never came between the numbers, then they would stay on one
   side, and there they move towards the numbers.
6. For the existence of a play, a player asks for the first own demand if both demands are equally good. If the two players are equal, then with this rule,
   they always do the same.

**Differences from the source.** The book does not assume that `v - b` and `v - a` are possible. It says that the result is the weighted Nash solution. Both
points are in the [errata](LT11-errata.md#learning-to-share). In [SharedReceiver.lean](../GameTheoryLib/Examples/Repeated/SharedReceiver.lean), the
condition on the start is that each sender has at least the rate $r_j$ of equation (5.22).

Not covered: how long it takes until the players agree, and the frequencies of the demands if both products are equal.
