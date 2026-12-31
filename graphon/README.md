# Graphon games

This folder is an add-on to GameTheoryLib that exists only in this fork. It is a separate Lean package, so the main library does not depend on it and builds without it.

A graphon game has a continuum of players. The payoff of a player depends on the own action and on a local aggregate, the average of all actions weighted by a graphon. The statements follow F. Parise and A. Ozdaglar, *Graphon Games: A Statistical Framework for Network Games and Interventions*, Econometrica 91 (2023). The theorem numbers below are those of the [preprint, version 5](https://arxiv.org/abs/1802.00080v5).

## Results

Here `m` is the concavity constant of the payoffs, `ℓ` is the interaction constant, and `T` is the graphon operator.

| Result | File | Source |
|---|---|---|
| The graphon operator is bounded and compact | [KernelOperator](GraphonGames/KernelOperator.lean) | |
| Its norm is its largest eigenvalue, for scalar actions | [Spectrum](GraphonGames/Spectrum.lean) | |
| Best responses are unique, Lipschitz in the aggregate, and measurable in the player | [BestResponse](GraphonGames/BestResponse.lean), [Response](GraphonGames/Response.lean) | |
| With bounded actions, a Nash equilibrium exists | [Equilibrium](GraphonGames/Equilibrium.lean) | Theorem 1 |
| If `ℓ ‖T‖ < m`, then the equilibrium is unique and best-response play converges to it | [Equilibrium](GraphonGames/Equilibrium.lean) | Theorem 2 |
| A bound on the change of the equilibrium if the graphon and the payoffs change | [Stability](GraphonGames/Stability.lean) | Theorem 3 |
| Equilibria on blocks of identical players, such as those of a step graphon | [Pullback](GraphonGames/Pullback.lean) | Theorem 4 |
| Finite network games without loops are graphon games | [Network](GraphonGames/Network.lean) | |
| The equilibrium of a linear-quadratic game is the Bonacich centrality | [LinearQuadratic](GraphonGames/LinearQuadratic.lean) | Example 2 |
| `‖T‖³` is at most four times the cut norm | [CutNorm](GraphonGames/CutNorm.lean) | |
| If graphons converge in the cut norm, then the equilibria converge, for scalar actions | [External](GraphonGames/External.lean) | |

Differences from the paper:

- Players form any finite measure space, and not only the unit interval. The equilibrium condition holds for almost every player.
- Payoffs need no derivative. A bound on payoff differences replaces the Lipschitz bound on the gradient.
- Best responses must be measurable in the player. The conditions for this are stated here, and the paper leaves them implicit.

## External library

Graphons and the cut norm come from [cameronfreer/graphon](https://github.com/cameronfreer/graphon) (Apache 2.0), at a fixed commit. It asks for Lean 4.32, and this package uses 4.36. The modules that are used here compile on 4.36 without changes. Its theorems on sampled graphs do not compile there yet.

## Not covered

- Networks sampled at random from a graphon, and the rate of convergence (Theorem 5). This needs the sampling theorems of the external library on Lean 4.36.
- Convergence in the cut distance, which also relabels the players.
- Interventions by a planner, incomplete information, and dynamic or mean field games on graphons.

## Build

In this folder, run `lake exe cache get` and `lake build`. The file [Checks](GraphonGames/Checks.lean) shows how to use the theorems. It also makes the build fail if a main theorem uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
