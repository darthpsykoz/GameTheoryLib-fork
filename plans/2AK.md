# 2AK implementation notes · Power allocation with relays

Follow `[LT11]`, §8.4 (pages 228–234): Theorem 189 for relays that decode, Theorem 191 (iii) for relays that amplify by constant factors, and the number of
equilibria for two bands (pages 233–234). For the proofs, the book refers to papers of Belmega and others. We did not read these papers, and the proofs
here are our own.

1. In [ParallelChannels.lean](../GameTheoryLib/Examples/NormalForm/ParallelChannels.lean), the payoff is a sum of rates over the channels. If each rate is
   continuous, and concave in the own power, then the existence theorem for concave games applies (`NormalForm/Existence.lean`). This is also the
   argument of the book.
2. With interference, the rate is `log (1 + f / I)`, where `f` is the received power and `I` is the noise plus interference. An equilibrium means that all users
   fill water. The proof is the same as in [2K](2K.md), but here the gains depend on the receiver.
3. In [ChannelsWithRelays.lean](../GameTheoryLib/Examples/NormalForm/ChannelsWithRelays.lean), a relay with a constant factor only changes the gains and the
   noise (8.40). We multiply the numerator and the denominator of (8.40) by the noise.
4. A relay that decodes gives the smaller one of two rates (8.33). The received power in (8.34) contains a square root of the own power. It is concave if
   the factor of the root is nonnegative. This is the condition of Theorem 189. For the interference we only need that the power of two signals is never
   negative.
5. In [TwoBands.lean](../GameTheoryLib/Examples/NormalForm/TwoBands.lean), a user is described by the power on one band. The best power is a decreasing affine
   function of the power of the other user, cut off at zero and at the budget. Two such functions after each other are an increasing affine function with
   bounds.
6. In [ClampedAffine.lean](../GameTheoryLib/MathlibExtras/ClampedAffine.lean), a fixed point is one of the bounds, or a fixed point of the affine function. So
   there are at most three, unless the affine function is the identity. The iterates are monotone, so they converge.

**Differences from the source.**

- The book has two users. The existence theorems here are for finitely many users.
- We use the natural logarithm instead of the logarithm with the base two. This multiplies all payoffs by one constant.
- The book says that there can be one, two, three or infinitely many equilibria. We also give an example for each case.
- The condition for one equilibrium (the product of the two slopes is below one) is not in the book.

Theorem 190 for relays that estimate the signal is in [2AS](2AS.md). Case (i) of Theorem 191, where the factor of the relay depends on the powers, and convergence for
more users and bands follow in [2AL](2AL.md).
