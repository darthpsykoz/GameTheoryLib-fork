# 8AK implementation notes · A continuum of traders

Follow `[And92]`, Definition 6.1 and Theorem 6.2 (Aumann). The source only sketches the proof: it names Aumann's original proof, which is similar to the proof of the theorem of Debreu and Scarf. The details here are our own.

1. **No atoms.** The definition in Mathlib (`NoAtoms`) says that each set of positive measure can be cut into two parts of positive measure. We need parts with given sizes. This is Sierpiński's theorem, which Mathlib does not have. The proof in
   [DivisibleMeasure.lean](../GameTheoryLib/MathlibExtras/DivisibleMeasure.lean) adds small sets step by step. We do not need the stronger theorem of Lyapunov, which the source names.
2. **Prices.** The proof of Anderson's theorem in 8AJ already had a separation argument. It is now a lemma of its own in [OrthantSeparation.lean](../GameTheoryLib/MathlibExtras/OrthantSeparation.lean), and both theorems use it.
3. **Countably many changes.** In [ContinuumEconomy.lean](../GameTheoryLib/Coalitional/ContinuumEconomy.lean), we only look at rational changes of the own goods. So we need no theorem on measurable selections.
4. **Preferences.** `PreferenceEconomy` from 8AJ works for any type of players, so we use it again. The source takes a measurable map into a space of preferences. We only ask that two measurable plans can be compared in a measurable way (`HasMeasurablePreferences`).
   This is true if there are utilities that depend on the trader and the bundle in a measurable way.
5. **Assumptions.** The source assumes local non-satiation for quasi-equilibria. We assume that the preferences are monotone as in 8AJ. For competitive equilibria, we ask that more of a single good is already better, which is assumption M4 of the source, and
   that a slightly smaller bundle is still better. The source states this part with the weaker assumption M3.
   We also assume that the preferences are transitive, which the source does not ask for in this theorem. So our theorem is weaker than Theorem 6.2 of the source in these points. The measure of all traders can be any finite number, not only one.
6. The example in [ManyTraders.lean](../GameTheoryLib/Examples/Coalitional/ManyTraders.lean) is our own.

Not covered: large traders (see [8BQ](8BQ.md)), existence of a competitive equilibrium in a continuum economy, Lyapunov's theorem, and economies with infinitely many goods.
