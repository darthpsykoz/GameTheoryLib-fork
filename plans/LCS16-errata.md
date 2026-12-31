# LCS16 · Errata and proof notes

These are GameTheoryLib's working notes from the Lean formalizations ([2E](2E.md), [2F](2F.md), [2G](2G.md)) of Lã, Chew and Soong,
*Potential Game Theory: Applications in Radio Resource Allocation* (Springer, 2016). “Proved” refers to the Lean statement or
counterexample. Only Chapter 2 was used. The numbers of the theorems were recorded during the formalization. The book was not at hand when
these notes were collected, so they have no page numbers.

| Finding | Book | Status |
|---|---|---|
| [Uniqueness](#uniqueness) | Theorem 2.3 | Assumption missing, counterexample and repair proved |
| [Approximate improvements](#approximate-improvements) | Theorem 2.7 | False for ordinal potentials, counterexample and version for exact potentials proved |
| [Play with best responses](#play-with-best-responses) | Theorem 2.8 | False, counterexample and repair proved |
| [Counting profiles](#counting-profiles) | Theorem 2.13 | Assumption missing, counterexample and repair proved |

## Uniqueness

Theorem 2.3 says that there is only one equilibrium if the payoffs are differentiable and there is a continuous, strictly concave
ordinal potential. The potential also has to be differentiable.

Let two players choose $x,y\in[-1,1]$, with the potential $-|x-y|-(x^2+y^2)/4$. A player with the action $a$ against $b$ gets
$-(|a-b|+(a^2-b^2)/4)^2$. The payoffs are differentiable. But each profile with $x=y$ is an equilibrium. This is proved in
[ConcavePotentialTies.lean](../GameTheoryLib/Examples/NormalForm/ConcavePotentialTies.lean) (`differentiable_payoff`,
`strictConcaveOn_potential` and `isNashEquilibrium_diagonal`).

**Repair.** With a differentiable potential, the theorem holds (`isNashEquilibrium_eq_of_strictConcaveOn_potential` in
[Concave.lean](../GameTheoryLib/NormalForm/Potential/Concave.lean)).

## Approximate improvements

Theorem 2.7 says that moves with a gain of more than $\varepsilon$ stop after finitely many steps if the payoffs are bounded, also for
ordinal potentials. Let two players choose real numbers $x$ and $y$, with the payoffs $\arctan(x-y)$ and $\arctan(y-x)$. The sum $x+y$ is an
ordinal potential. For each $\varepsilon<\pi/4$, there is an endless sequence of such moves, and for $\varepsilon<\pi/2$ there is no
$\varepsilon$-equilibrium. This is proved in [UnboundedPotential.lean](../GameTheoryLib/Examples/NormalForm/UnboundedPotential.lean)
(`exists_infinite_path` and `not_isApproxNashEquilibrium`).

**Repair.** For an exact potential that is bounded above, the moves stop (`IsExactPotential.no_infinite_path` in
[Approximate.lean](../GameTheoryLib/NormalForm/Potential/Approximate.lean)).

## Play with best responses

Theorem 2.8 says that all play with best responses stops in a finite game with a pseudo-potential. A player can have several best
responses, and the pseudo-potential only has to be highest at one of them. In a game with two rows and three columns, the play can go around
four profiles forever. This is proved in [PseudoPotentialCycle.lean](../GameTheoryLib/Examples/NormalForm/PseudoPotentialCycle.lean)
(`isPseudoPotential` and `best_response_cycle`).

**Repair.** The play stops if the players only choose best responses at which the pseudo-potential is highest
(`IsPseudoPotential.no_infinite_path` in [BestResponse.lean](../GameTheoryLib/NormalForm/Potential/BestResponse.lean)).

## Counting profiles

Theorem 2.13 says that one gets a pseudo-potential by counting the profiles from which best-response play can arrive. This fails in the
same game with two rows and three columns (`not_isPseudoPotential_ncard`).

**Repair.** It holds in finite games without a cycle of best responses (`isPseudoPotential_ncard` in
[BestResponse.lean](../GameTheoryLib/NormalForm/Potential/BestResponse.lean)).

## Author follow-up

No correspondence is recorded.
