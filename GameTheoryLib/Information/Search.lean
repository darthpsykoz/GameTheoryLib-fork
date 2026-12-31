module

public import GameTheoryLib.Information.Search.Market
public import GameTheoryLib.Information.Search.ReservationValue
public import GameTheoryLib.Information.Search.StoppingRule

/-!
# Search for a good offer

A searcher pays for each new offer. When is it time to stop? The best rule accepts the first offer
that is at least as good as a fixed value, and it does not matter whether old offers stay open.

`Market` uses this rule for buyers who look for a low price. If all sellers are equal, then they ask
the monopoly price, also if the search is almost free. If the sellers have different costs of
production, then their prices can be different.
-/
