module

public import GameTheoryLib.Repeated.Learning.Convergence
public import GameTheoryLib.Repeated.Learning.Decentralized
public import GameTheoryLib.Repeated.Learning.FictitiousPlay
public import GameTheoryLib.Repeated.Learning.FictitiousPlayRationalizable
public import GameTheoryLib.Repeated.Learning.FictitiousPlayTwoPlayer
public import GameTheoryLib.Repeated.Learning.FictitiousPlayZeroSum
public import GameTheoryLib.Repeated.Learning.Potential
public import GameTheoryLib.Repeated.Learning.Reinforcement
public import GameTheoryLib.Repeated.Learning.ReinforcementSettling
public import GameTheoryLib.Repeated.Learning.SharingGame
public import GameTheoryLib.Repeated.Learning.SmallSteps
public import GameTheoryLib.Repeated.Learning.ZeroSumPlay

/-!
# Convergence of learning in games

Dual averaging approaches variationally stable sets and the equilibria of concave potential games.
Fictitious play has approximate equilibrium beliefs in finite potential games and in finite games of
two players with a constant sum of the payoffs. In all finite games, it only keeps rationalizable
actions. Two players who share an amount learn one of two efficient agreements. Players who only
know their own payoffs settle at a profile in which nobody is disappointed. Small steps follow the
replicator dynamics for a while.
-/
