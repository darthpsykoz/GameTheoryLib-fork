# 5BG implementation notes · What Ann expects Bob to expect

Follow `[AH02]` §9, Proposition 9.5. The chapter refers to Samet (1998) and to Markov chains for the proof. We did not read this paper. The
proof here is our own. Belief spaces are from [5P](5P.md), and bets are in [5Q](5Q.md).

1. **No Markov chains.** In [IteratedExpectations.lean](../GameTheoryLib/Information/Knowledge/IteratedExpectations.lean), follow the states whose value is not close to the minimum. The set
   of these states grows whenever a player appears who cannot distinguish one of its states from a state outside. So the distance between the maximum
   and the minimum shrinks by a fixed factor, and we never need the probabilities of long products.
2. **Any order.** The time between two steps does not matter in this proof. So each player only has to appear infinitely often.
3. **The common prior.** The limit is a linear function of the random variable, so it is an expectation. If it does not change when one more player
   is put at the beginning, then it comes from a consistent distribution. This gives the versions for many players and for two players.
4. **The example.** In [OpenShop.lean](../GameTheoryLib/Examples/Information/OpenShop.lean), one number changes the beliefs of both players.

**Compared with the source.**

- The source only considers regular belief systems: there are finitely many states, no smaller belief subspace, and every player gives a
  positive probability to the true state. These are our assumptions. We also need finitely many players.
- The example shows that the last assumption is necessary.

EconCSLib and LeanInfoTheory are not used here.
