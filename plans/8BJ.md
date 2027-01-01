# 8BJ implementation notes · The Shapley value without transferable utility

Follow `[McL02]` §3. The chapter refers to Shapley (1969) and Aumann (1985), which we did not read.

1. **Shapley payoffs.** In [ShapleyNTU.lean](../GameTheoryLib/Coalitional/ShapleyNTU.lean), the weights are positive. The condition `IsBoundedFor` says that the weighted game is defined. We use `NTUGame` with closed sets.
2. **Bargaining.** `BargainingGame.toNTUGame` adds all payoffs below an agreement. The proof uses the hyperplane condition for the Nash solution, and not derivatives.
3. **Standard games.** In [ShapleyNTUAxioms.lean](../GameTheoryLib/Coalitional/ShapleyNTUAxioms.lean), these are the conditions (1) to (3) of the chapter, for convex sets that are not empty.
4. **Normal vectors.** `exists_weights_of_convex` is the old separation argument for an arbitrary convex set.
5. **Transferable utility.** The solution of a game is the sum of the solutions of its unanimity games, by induction on a set of coalitions.

**Compared with the source.**

- The chapter adds the sets of two games without the closure. But a sum of closed sets does not have to be closed, and the proof of Lemma 3.2.2 uses that the sum of `V` and the zero game is a half-space for each coalition. This is only true for the closure. So we take the closure in the axiom.
- The chapter considers solutions on the games with a Shapley payoff. We also do this: the axioms and the theorem say nothing about other games.
- We do not prove that a Shapley payoff exists. Some games have none.

EconCSLib and LeanInfoTheory are not used here.

Not covered: the axioms of Kern (Theorem 3.2.7), weighted versions (§3.3), and the value of Harsanyi (§4).
