module

public import GameTheoryLib.Coalitional.Bargaining.Consistency
public import GameTheoryLib.Coalitional.Bargaining.Defs
public import GameTheoryLib.Coalitional.Bargaining.Directional
public import GameTheoryLib.Coalitional.Bargaining.DisagreementPoint
public import GameTheoryLib.Coalitional.Bargaining.Guarantees
public import GameTheoryLib.Coalitional.Bargaining.KalaiSmorodinsky
public import GameTheoryLib.Coalitional.Bargaining.Multiplication
public import GameTheoryLib.Coalitional.Bargaining.Nash
public import GameTheoryLib.Coalitional.Bargaining.NewPlayers
public import GameTheoryLib.Coalitional.Bargaining.OrdinalInvariance
public import GameTheoryLib.Coalitional.Bargaining.OrdinalSolution
public import GameTheoryLib.Coalitional.Bargaining.Proportional
public import GameTheoryLib.Coalitional.Bargaining.RandomDictator
public import GameTheoryLib.Coalitional.Bargaining.RelativeGuarantees
public import GameTheoryLib.Coalitional.Bargaining.RiskAversion
public import GameTheoryLib.Coalitional.Bargaining.RiskSensitivity
public import GameTheoryLib.Coalitional.Bargaining.WeightedNash
public import GameTheoryLib.Coalitional.Bargaining.Weights
public import GameTheoryLib.Coalitional.Bargaining.Welfare

/-!
# Bargaining

Bargaining games, the Nash solution, with its consistency and its characterization by weights, the
Kalai–Smorodinsky solution, the proportional solutions, and the solutions that maximize a welfare
function, such as the Nash solution with unequal weights. Bargaining with a player who becomes more
cautious, and bargaining when new players arrive or when the disagreement point changes.
If payoffs are products, then the Nash solution does not depend on the order of the bargaining.
Bargaining can be compared with tossing a coin, and two players must be able to measure utility.
For three players, a ranking of the outcomes is enough.
If all first players must lose the same percentage when new players arrive, then only two solutions
are left.
If nobody wants to wait for the disagreement point, then the solution has a fixed direction.
-/
