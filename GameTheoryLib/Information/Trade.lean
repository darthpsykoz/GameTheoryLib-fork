module

public import GameTheoryLib.Information.Trade.AdverseSelection
public import GameTheoryLib.Information.Trade.BestTrade
public import GameTheoryLib.Information.Trade.CoaseBounds
public import GameTheoryLib.Information.Trade.CoaseConjecture
public import GameTheoryLib.Information.Trade.Defs
public import GameTheoryLib.Information.Trade.Efficient
public import GameTheoryLib.Information.Trade.FixedPrice
public import GameTheoryLib.Information.Trade.Partnership
public import GameTheoryLib.Information.Trade.Possible
public import GameTheoryLib.Information.Trade.RepeatedOffers
public import GameTheoryLib.Information.Trade.SecondBest
public import GameTheoryLib.Information.Trade.TwoTraders

/-!
# Trade with private values

Each player knows only the own value of a good. When can the good go to the player with the highest
value, such that nobody wants to lie, everybody wants to take part, and no money comes from outside?
One seller and one buyer cannot do this if both orders of their values are possible. Partners who
split up can do it if their shares are not too unequal. If it is not possible, then we look for the
possible trade with the largest mean gain.

`AdverseSelection` treats a different case: only the seller knows the quality of the good, and the
value of the buyer also depends on it. Then the market can break down.

`FixedPrice` and `RepeatedOffers` treat a seller who names the prices. A seller who can fix all
offers in advance needs only one price. A seller who can always change the price can get less. If
the players are very patient, then this seller has no power (`CoaseConjecture`).
-/
