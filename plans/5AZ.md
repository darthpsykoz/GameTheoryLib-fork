# 5AZ implementation notes · Why shops have sales

Follow `[BaWo02]`, §5. The model is from Varian (1980), which we did not compare.

1. **The game.** [SalesProfit.lean](../GameTheoryLib/Information/Search/SalesProfit.lean) uses `StrategicGame` with the prices in `Icc c v`. `u` is the mass of the buyers of one shop who do not compare prices, and `m` is the mass of the informed buyers. In the source, `u = U / N` and `m = I`.
2. **The expected profit.** With equal prices, we only need bounds: a shop that shares the lowest price gets at most half of the informed buyers.
3. **Random prices.** [Sales.lean](../GameTheoryLib/Information/Search/Sales.lean) uses `measureExtension` from the theorem of Glicksberg. The payoffs are not continuous, so the equilibrium does not come from that theorem.
4. **Only one law.** The source studies the support of the law. We use 5AQ instead: the lowest price of the rivals has the equilibrium law of the model in which buyers see one or two prices.
5. **Private costs.** [PrivateCosts.lean](../GameTheoryLib/Information/Search/PrivateCosts.lean) has a formula for the solution of the differential equation (8.2). Then the difference of two profits is one integral, and we do not need derivatives of the cost. It is enough that the cost increases strictly.
6. **Small differences.** The source refers to the continuity of the solution. With the formula, the prices change by at most as much as the costs.
7. **The example.** [TwoBakeries.lean](../GameTheoryLib/Examples/Information/TwoBakeries.lean) is our own.

Not covered: equilibria in which the shops have different laws, and repeated sales (§5.3).
