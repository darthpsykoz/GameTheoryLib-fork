# 2BD implementation notes · An odd number of equilibria

Follow `[vSt02]`, §§2.3, 2.4 and 2.6. The source gives the idea of the walk for Theorem 2.8 and refers to other papers for details. It explains in words why almost all games are nondegenerate. The proofs here are our own.

1. **One polytope.** The source uses one polytope for each player and a product of two graphs. In [NondegenerateGames.lean](../GameTheoryLib/NormalForm/NondegenerateGames.lean), we use the product of the two polytopes. It has two inequalities for each action of each player: the probability is zero, or the payoff is one.
2. **Edges.** [PolytopeEdges.lean](../GameTheoryLib/MathlibExtras/PolytopeEdges.lean) is about all simple polytopes. The only fact that we need is that an edge has two ends.
3. **Counting instead of paths.** The source builds paths and cycles. To get an odd number, it is enough to count the pairs of a vertex and an edge in two ways. So we do not define graphs.
4. **Almost all games.** A game with too many best responses has a singular matrix of payoff differences. Each of these matrices is linear in the payoffs, and we can use [GenericMatrix.lean](../GameTheoryLib/MathlibExtras/GenericMatrix.lean).
5. **Name.** The library already has `IsNondegenerate` for games with two actions for each player, with another meaning ([Classification.lean](../GameTheoryLib/Repeated/Learning/FictitiousPlayTwoPlayer/Classification.lean)). So the property here is called `HasFewBestResponses`.
6. **Example.** [MeetingPoint.lean](../GameTheoryLib/Examples/NormalForm/MeetingPoint.lean) is our own. The game with two equilibria shows that the theorem is not true for degenerate games.

**Compared with the source.** The assumption (2.17) on the signs of the payoffs is not needed in the theorem, because we add a constant in the proof. The theorem on almost all games is stated for the Lebesgue measure.

Another Lean project, [TfnpLean](https://github.com/stegra05/TfnpLean), has the graph of Lemke and Howson for games with rational payoffs. Its goal is the complexity of finding an equilibrium. We do not use it, and we did not compare the proofs.

Not covered: the paths themselves and the algorithm, the other definitions of nondegenerate games (Theorem 2.10), and games with more than two players.
