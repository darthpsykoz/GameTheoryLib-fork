module

public import GameTheoryLib.Repeated.Finite.AlmostPerfect
public import GameTheoryLib.Repeated.Finite.CredibleFolk
public import GameTheoryLib.Repeated.Finite.Defs
public import GameTheoryLib.Repeated.Finite.FolkTheorem
public import GameTheoryLib.Repeated.Finite.LongHorizon
public import GameTheoryLib.Repeated.Finite.MinmaxFolk
public import GameTheoryLib.Repeated.Finite.PenalCodes
public import GameTheoryLib.Repeated.Finite.Renegotiation
public import GameTheoryLib.Repeated.Finite.RenegotiationLimit
public import GameTheoryLib.Repeated.Finite.SubgamePerfect
public import GameTheoryLib.Repeated.Finite.TriggerTypes

/-!
# Games with a fixed number of rounds

Equilibria of a game that is played `T` times, and folk theorems for large `T`, also with credible
threats: the threat is a bad equilibrium of the stage game, or the minmax value. If some
players can be irrational, then cooperation is possible until the last round. This is also true if
small gains do not matter. With discounting, the infinite game is a limit of long games in this
sense. If the players renegotiate in each round, then the payoffs are often efficient.
-/
