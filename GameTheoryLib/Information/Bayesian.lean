module

public import GameTheoryLib.Information.Bayesian.Correlated
public import GameTheoryLib.Information.Bayesian.Defs
public import GameTheoryLib.Information.Bayesian.Existence
public import GameTheoryLib.Information.Bayesian.GlobalGame
public import GameTheoryLib.Information.Bayesian.Implementation
public import GameTheoryLib.Information.Bayesian.Jury
public import GameTheoryLib.Information.Bayesian.JuryThreshold
public import GameTheoryLib.Information.Bayesian.JuryUnanimity
public import GameTheoryLib.Information.Bayesian.Mediation
public import GameTheoryLib.Information.Bayesian.OneSided
public import GameTheoryLib.Information.Bayesian.Subjective

/-!
# Bayesian games

Games with incomplete information and a common prior: Nash and Bayesian equilibria, existence,
correlated equilibria, and private information on one side. Games without a common prior are reduced
to this case. Players can also communicate before they choose, for example with a mediator. A
planner can also choose the rules of a game that lead to a goal. Jurors with private signals vote on
a verdict.
-/
