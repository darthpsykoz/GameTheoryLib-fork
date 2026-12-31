# 8AI implementation notes · Market prices in large economies

Follow `[Kann92]`, §7, pages 384–385. The source describes the results of Debreu and Scarf in one paragraph, without proofs. `[And92]`, §1, also states the theorem. We know the main idea of the proof (the set of better changes, and a hyperplane) from
the literature. The details are our own, and we did not compare them with the paper `[DS63]`.

1. The model is `ExchangeEconomy` from 8O. A coalition can improve only if *all* members do better. This gives the largest set of stable allocations, so the theorem of Debreu and Scarf is stronger.
2. In [MarketPrices.lean](../GameTheoryLib/Coalitional/MarketPrices.lean), `replicate r` is the economy with the players `N × Fin r`.
3. **Zero is not a mixture of better changes.** Here we round the numbers of copies up and make the changes a little smaller, so that the sums are exact. We do not need convex preferences in this step.
4. **The hyperplane.** The set of better changes is not open. So we add all vectors with positive entries. The result is open, and it does not contain zero, because more goods are better.
5. In [EqualTreatment.lean](../GameTheoryLib/Coalitional/EqualTreatment.lean), copies get equal bundles. This uses that a mixture of different bundles is better than the worse one. The source calls such preferences strictly convex.
6. **Existence.** Kannai says that the theorem of Scarf, the theorem of Debreu and Scarf, and compactness give a competitive equilibrium. We follow this. So this proof does not use a fixed-point theorem directly. The proof of Scarf's
   theorem in 8O uses covers of a simplex.
7. The example in [EdgeworthBox.lean](../GameTheoryLib/Examples/Coalitional/EdgeworthBox.lean) is our own.

Not covered: goods that some players do not own, preferences without convexity, production, how fast the stable allocations come close to an equilibrium, and economies with a continuum of players.
