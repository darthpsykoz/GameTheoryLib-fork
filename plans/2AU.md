# 2AU implementation notes · Leaving an expensive channel

This phase continues [2AT](2AT.md). There, two examples show that the time in Proposition 152 of `[LT11]` is too short for the distance to the stationary law. But Example 153 of the
book is about the way to the highest potential in a congestion game with increasing costs. Here is an example for this case.

1. **Any game.** Let $f$ be one if player $i$ still uses the first action, and zero otherwise. If another player is drawn, then $f$ does not change. So one step makes the average of $f$
   smaller by at most the factor $1-m_i$. This is `le_sum_logitLaw_single` in [LogitTime.lean](../GameTheoryLib/NormalForm/Potential/LogitTime.lean).
2. **The game.** In [ExpensiveChannel.lean](../GameTheoryLib/Examples/NormalForm/ExpensiveChannel.lean), with $k$ users one channel costs $wk$ and the other one costs $1+wk$. Let
   $0\le w$ and $wK<1$. If a user leaves the expensive channel, then the cost of this user falls from at least $1$ to less than $1$. So the potential grows, and the only profile with
   the highest potential has all users on the cheap channel.
3. **The time.** All users start on the expensive channel. The average share of the users on it is at least $(1-1/K)^n$ after $n$ steps. Since $1-1/K\ge e^{-1/(K-1)}$, a share
   of at most $\varepsilon$ needs $n\ge(K-1)\log(1/\varepsilon)$.

The book does not say how it measures the distance to the highest potential. We use the share of the users who have to change. The bound holds for each noise.
