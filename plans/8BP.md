# 8BP implementation notes · Markets in which traders can have enough

Follow `[Mer02b]` §§5.1–5.2. The chapter has the definition, an example and short remarks, and refers to Drèze and Müller (1980). The proofs here are our own.

1. **Existence.** In [SatiatedMarket.lean](../GameTheoryLib/Coalitional/SatiatedMarket.lean), use prices in the unit ball, not on a sphere. The dividend is `1 - ‖q‖`, so it is zero on the boundary.
   This gives the fixed point without any assumption on who can have enough. Zero must be in the interior of the sets of trades.
2. **First welfare theorem.** Without an additional assumption, only a weak form is true: not all traders can be strictly better off. For efficiency, each trader must have at most one best trade.
   The chapter does not say which form it means.
3. **Second welfare theorem.** The chapter says that dividends can give any efficient allocation. We assume that the trades are in the interior, which is the usual way to get cheaper trades.
4. **The examples.** In [EnoughBread.lean](../GameTheoryLib/Examples/Coalitional/EnoughBread.lean), the first market is from the chapter. The second one is our own and shows why the first theorem needs the assumption.

EconCSLib and LeanInfoTheory are not used here.

Not covered: Theorem 2 (limits of values are dividend equilibria), Proposition 3, and the rest of §5.
