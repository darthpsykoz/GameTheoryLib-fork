# 8BG implementation notes · Three players can bargain with rankings only

Follow `[Thoms94]` §4.2, Theorem 6. The chapter refers to Shapley (1984) and Shubik (1982), which we did not read. It describes the steps of the construction in a figure, but it does not
prove that they exist and converge. The proof here is our own.

1. **Problems.** In [OrdinalSolution.lean](../GameTheoryLib/Coalitional/Bargaining/OrdinalSolution.lean), the sets are not convex, because increasing functions do not keep convex sets. So we do not use `BargainingGame`.
2. **Balancing.** The arrows in the figure of the chapter lead to a point `q` such that each player can go back to `p` and the result is on the boundary. This definition does not use an order of the players.
3. **Existence.** One coordinate determines the other two. We use that an interval is connected, for two closed sets. So we do not need to prove that the other two coordinates are continuous functions.
4. **Convergence.** The point that balances an inner point is outside, and balancing once more leads inside again. So we only look at every second point. These points increase.
5. **Invariance.** Balancing points are unique. So it is enough that the transformation keeps the boundary.

**Compared with the source.**

- The steps in the chapter stay on the boundary. Our steps are inside of the problem, and the limit is on the boundary. We do not claim that both limits are equal.
- The chapter says that every player gains in the caption of its figure. We prove it.
- We also prove that the solution treats all players in the same way.

EconCSLib and LeanInfoTheory are not used here.

Not covered: more than three players, and the theorem on the same function for all players (Theorem 7).
