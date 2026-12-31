# 8AJ implementation notes · Almost market prices

Follow `[And92]`, Theorem 5.1 (Dierker and Anderson) and the four main steps of its proof on page 434. The source refers to the original paper for the details, which are our own here. The source uses the Shapley–Folkman theorem
without a proof. Neither Mathlib nor this library had it, so we prove it in the usual way from Carathéodory's theorem.

1. **The Shapley–Folkman theorem.** In [ShapleyFolkman.lean](../GameTheoryLib/MathlibExtras/ShapleyFolkman.lean), add one coordinate for each set. Affinely independent points with unit vectors in these coordinates are linearly independent, so we can count them.
2. **Preferences.** `ExchangeEconomy` from 8O has continuous and quasiconcave utilities. Anderson's theorem does not need them, so [PriceGap.lean](../GameTheoryLib/Coalitional/PriceGap.lean) has a second structure `PreferenceEconomy` with any relation. Each
   `ExchangeEconomy` gives a `PreferenceEconomy`, and the notions of a stable allocation and of a competitive equilibrium agree.
3. **The gap.** The source counts the second part of the gap only if better bundles are cheaper than the own goods. We take the absolute value. This gap is at least as large, and the same bound is still true.
4. **The bound.** The source writes the bound with a norm of the goods of a player. We use an upper bound `M` for each amount of a good.
5. **Counting players.** The bound for the number of players with a large gap is a direct consequence. In a sequence of growing economies with the same `M`, the average gap goes to zero.
6. The example in [ThreeTraders.lean](../GameTheoryLib/Examples/Coalitional/ThreeTraders.lean) is our own.

Not covered: convergence of the bundles themselves for strongly convex preferences (§5.2), and rates of convergence (§5.3).
