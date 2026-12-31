# 2AL implementation notes · Repeated water-filling

Follow `[LT11]`, §5.2 (page 127) and §8.4.3 (page 233). The book says that Scutari and others (2009) give conditions under which repeated water-filling
converges, but it does not state them. We did not read this paper. The condition and the proofs here are our own.

1. In [WaterFilling.lean](../GameTheoryLib/MathlibExtras/WaterFilling.lean), take the water-filling allocations `x` for `α` and `y` for `β` with the same
   budget. In each coordinate, `(x - y) ^ 2 ≤ (x - y) * ((ν - μ) - (α - β))`. The levels `ν` and `μ` cancel in the sum. The inequality of Cauchy and Schwarz
   gives `‖x - y‖ ≤ ‖α - β‖`.
2. In [TakingTurns.lean](../GameTheoryLib/MathlibExtras/TakingTurns.lean), every bound for all errors stays a bound. After each player has updated once, the
   bound is smaller by the factor `κ`. This works for all schedules in which each player updates again and again.
3. In [WeakInterference.lean](../GameTheoryLib/Examples/NormalForm/WeakInterference.lean), the error of a user is the distance to the equilibrium, divided
   by a weight. Suppose that all errors are at most `M`. Then the noise plus interference of user `i`, divided by the own gain, changes by at most
   `κ * M * w i`.
4. An equilibrium exists by 2AK. A second equilibrium does not change under best responses, so it converges to the first one.
5. In [ChannelsWithRelays.lean](../GameTheoryLib/Examples/NormalForm/ChannelsWithRelays.lean), a relay with full power has a factor that depends on the
   powers. Without direct links, the fraction in the rate is `a * t / (b + c * t)` for the own power `t`. This is concave. This is case (i) of
   Theorem 191. The book says that the direct links are negligible, and we take them to be zero.
   After (8.40), the book writes the factor as a function of the shares `θ`, but the printed formula has the budgets `P₁` and `P₂` without the shares.
   We use the powers that the users really send on the channel, `θ₁ P₁` and `θ₂ P₂`. See the [errata](LT11-errata.md#the-factor-of-a-relay).

The condition is sharp for two users with equal gains: for the cross gain one, there can be infinitely many equilibria (`infinite_equilibria`). For two bands, the
condition of 2AK is weaker. It uses the mean of the two relative gains, and here we use a bound for both.

Case (ii) of Theorem 191 says that the links from the relays to the receivers are negligible. If they are zero, then the relays do nothing, and this is the game
with interference of 2AK.

Not covered: convergence without weak interference for one common receiver, where the sum rate is a potential. This follows in [2AM](2AM.md).
