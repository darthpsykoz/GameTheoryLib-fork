# 2BJ implementation notes · Choices, and preferences with a threshold

Follow `[Fis94]` §3: Corollary 3.1 for countable sets, Theorem 3.3, and Arrow's condition on pp. 1404–1405. The chapter refers to other sources for the proofs. The proofs here are our own.

1. **Utility functions.** In [ChoiceFunctions.lean](../GameTheoryLib/NormalForm/ChoiceFunctions.lean), the classes of equally good options are a countable linear order. Mathlib embeds it into the rational numbers.
2. **Arrow's condition.** The preference between two options is the choice from the menu with these two options. Three options on one menu give transitivity.
3. **Interval orders.** In [ThresholdPreference.lean](../GameTheoryLib/NormalForm/ThresholdPreference.lean), each option has two sets of options, its left end and its right end. We only need that inclusion is a partial order, and that a countable partial order has a strictly increasing function to the rational numbers.
4. **Semiorders.** Here the ends are pairs of an option and a side. Their order is total and transitive, so step 1 gives the numbers.
5. **A constant threshold.** Sort the finitely many options, and add them from the worst one to the best one. The new number must lie between finitely many bounds.
6. **The example.** [SugarInCoffee.lean](../GameTheoryLib/Examples/NormalForm/SugarInCoffee.lean) makes the example on p. 1403 precise, with a threshold of 100 grains.

**Compared with the source.**

- Fishburn asks that an interval order is asymmetric. We only ask that no option is better than itself. Then the other condition gives the asymmetry (`IsIntervalOrder.asymm`).
- He states Arrow's condition for a finite set and strict preferences. We allow any set with finite menus, and use the relation "at least as good".
- He says that the threshold can be constant for a finite semiorder. We also state the converse, and take the constant `1`.

Mathlib has no interval orders and no semiorders. EconCSLib and LeanInfoTheory are not used here.

Not covered: Theorem 3.1 and Corollary 3.1 for uncountable sets, Theorem 3.2 on partial orders, and continuous utility functions.
