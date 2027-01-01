# 8AV implementation notes · Public goods, personal prices and voluntary gifts

Follow `[Kur94]` §2.1. The chapter states the theorems of Foley without proofs. The proofs here are our own.

1. **Vectors instead of lists of goods.** In [PublicGoods.lean](../GameTheoryLib/Coalitional/PublicGoods.lean), bundles are points of real vector spaces, and prices are linear functions.
2. **What the core theorem needs.** The proof only adds the conditions of an equilibrium. It does not use convex sets, continuity, or a cone. It needs that personal prices are not negative for goods that can be produced. This follows if players always want more.
3. **Existence.** Foley uses a fixed point for general preferences. In [LindahlPrices.lean](../GameTheoryLib/Coalitional/LindahlPrices.lean), utility is money plus a benefit. Then one hyperplane is enough. The sum rule in [SumRule.lean](../GameTheoryLib/MathlibExtras/SumRule.lean) has no game theory in it.
4. **Gifts.** In [VoluntaryGifts.lean](../GameTheoryLib/NormalForm/VoluntaryGifts.lean), no derivatives are used. So the result is a weak inequality.
5. **The example.** In [StreetLamps.lean](../GameTheoryLib/Examples/Coalitional/StreetLamps.lean), all equilibria with gifts are known.

**Compared with the source.**

- The chapter assumes that the technology is a cone. Then the largest profit is zero. We put "no profit" into the definition, and do not need the cone.
- The chapter's existence theorem (2.1C) has general preferences. We only prove it for utility in money, but in both directions.
- The chapter describes free riding in words. The theorem on gifts is well known, and not in the chapter.

EconCSLib and LeanInfoTheory are not used here.

Not covered: Lindahl equilibria for general preferences, public competitive equilibria with taxes (Theorems 2.1A and 2.1B), and local public goods (§3). Tax games (§2.3) are in [phase 8BK](8BK.md).
