# 8BQ implementation notes · Markets with small and large traders

Follow `[GS92]` §§2–3. The chapter states Shitovitz's theorem and omits the proof. It gives the main idea, which uses integrals of sets and so Lyapunov's theorem. We do not have Lyapunov's theorem. The proof here is our own.

1. **The model.** In [MixedMarket.lean](../GameTheoryLib/Coalitional/MixedMarket.lean), the small traders are a measure space without atoms, and the large traders are a finite type with weights. Both use `PreferenceEconomy`.
   The chapter has one measure space and allows countably many large traders.
2. **The theorem.** Follow the proof of Aumann's theorem in [ContinuumEconomy.lean](../GameTheoryLib/Coalitional/ContinuumEconomy.lean). There, the blocking coalition is a small group. Here, it is the whole market without a small group that leaves, because the large traders can only move a little.
   So there are three kinds of changes: some small traders improve, some small traders leave, and a large trader improves.
3. **Convexity.** Only the large traders need convex preferences. They mix the bundles in the allocation with a better bundle.
4. **Assumptions.** We only need monotone preferences and measurable preferences of the small traders. We also assume that there are some small traders (`μ ≠ 0`).
   Our efficiency prices are weaker than in the chapter: a better bundle does not cost less, but it can cost the same. In the chapter, it costs more. This would need the continuous and strongly monotone preferences of the chapter.
5. **The example.** In [OneCompany.lean](../GameTheoryLib/Examples/Coalitional/OneCompany.lean), we check one stable allocation of the chapter, not the whole core.

EconCSLib and LeanInfoTheory are not used here.

Not covered: several large traders of the same type (Theorem 4.1), small traders of the same type as the large ones (Theorem 4.2), and §§5–7.
