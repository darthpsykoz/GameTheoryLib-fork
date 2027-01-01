module

public import GameTheoryLib.Information.Knowledge.Agreement
public import GameTheoryLib.Information.Knowledge.BeliefSpace
public import GameTheoryLib.Information.Knowledge.Betting
public import GameTheoryLib.Information.Knowledge.CommonActions
public import GameTheoryLib.Information.Knowledge.CommonKnowledge
public import GameTheoryLib.Information.Knowledge.CommonPBelief
public import GameTheoryLib.Information.Knowledge.Consistency
public import GameTheoryLib.Information.Knowledge.EquilibriumConditions
public import GameTheoryLib.Information.Knowledge.InformationErrors
public import GameTheoryLib.Information.Knowledge.IteratedExpectations

/-!
# Knowledge

What players know about each other: common knowledge, the agreement theorem, and announcements that
end in agreement. In belief spaces, the players can also be wrong about each other.
There is a common prior if and only if the players cannot find a bet that looks good to all of them.
It is also enough to ask what each player expects the other players to expect.
We also say what rational players must know about each other so that they play an equilibrium.
Some mistakes with information make more information harmful, and others do not.
Private information alone gives no reason to bet or to trade.
If something is only almost common knowledge, then the results are almost the same.
-/
