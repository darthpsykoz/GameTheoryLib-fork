# 2BL implementation notes · When a number can describe a preference

Follow `[Fis94]` §3 (Theorems 3.1 and 3.2, Corollary 3.1) and §4 (Theorem 4.3). The chapter refers to other sources for the proofs, or gives none. The proofs here are our own.

1. **No quotients.** The chapter first puts equal options together. In [OrdinalUtility.lean](../GameTheoryLib/NormalForm/OrdinalUtility.lean), we say directly that a separating option can also be equal to one of the two options.
2. **Partial orders first.** The function is a weighted count of the separating options. We count the worse ones, and also the worse or equal ones. With only one of the two counts, a preference can be lost if one of the two options is itself a separating one.
3. **Weak orders.** The theorem of Cantor follows, because two options without a preference are then equal in all comparisons. For the other direction, we need the countably many gaps between the values of the utility function.
4. **The lexicographic order.** The proof does not use the theorem of Cantor. It counts disjoint intervals.
5. **Two parts.** In [UtilityForms.lean](../GameTheoryLib/NormalForm/UtilityForms.lean), the second statement follows from the uniqueness in phase 2BG.
6. **The example.** In [PhoneChoice.lean](../GameTheoryLib/Examples/NormalForm/PhoneChoice.lean), there is one buyer for each case.

**Compared with the source.**

- Phase 2BJ has Corollary 3.1 for countable sets, with rational values. Here the set can have any size.
- Theorem 4.3 is for lotteries with finitely many results on any set. Here the sets of parts are finite, except for the second part in the second statement.

EconCSLib and LeanInfoTheory are not used here.

Not covered: continuous utility functions, and comparable differences (Theorems 3.4 and 3.5). Linear utility functions for partial orders (Theorem 4.4) are in [phase 2BM](2BM.md).
