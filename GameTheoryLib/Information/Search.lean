module

public import GameTheoryLib.Information.Search.Advertising
public import GameTheoryLib.Information.Search.Bargaining
public import GameTheoryLib.Information.Search.Market
public import GameTheoryLib.Information.Search.PrivateCosts
public import GameTheoryLib.Information.Search.ReservationValue
public import GameTheoryLib.Information.Search.Sales
public import GameTheoryLib.Information.Search.SalesProfit
public import GameTheoryLib.Information.Search.SampleSize
public import GameTheoryLib.Information.Search.SeveralPrices
public import GameTheoryLib.Information.Search.StoppingRule

/-!
# Search for a good offer

A searcher pays for each new offer. When is it time to stop? The best rule accepts the first offer
that is at least as good as a fixed value, and it does not matter whether old offers stay open.

`Market` uses this rule for buyers who look for a low price. If all sellers are equal, then they ask
the monopoly price, also if the search is almost free. If the sellers have different costs of
production, then their prices can be different.

`SeveralPrices` and `SampleSize` treat buyers who decide at the start how many prices they see. If
some of them see one price and some see two, then equal sellers also ask different prices.

`SalesProfit` and `Sales` treat buyers who know all prices, next to buyers who do not compare them.
Then the shops have sales at random times. In `PrivateCosts`, each shop has a private cost, and the
prices only look random.

In `Advertising`, the buyers do not search. Sellers send them messages with their prices.

In `Bargaining`, a buyer and a seller who meet can bargain, and both can still find other partners.
-/
