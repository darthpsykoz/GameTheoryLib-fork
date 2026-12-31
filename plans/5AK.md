# 5AK implementation notes · Fictitious play in zero-sum games

`[Rag94]` §3 (pages 744–745) defines fictitious play for a matrix game and says that the best average payoffs converge to the value. It refers to Robinson (1951) for the
proof. `[LT11]` §5.3.1.2 says that fictitious play does not converge in rock, paper, scissors. This is wrong, see the
[errata](LT11-errata.md#fictitious-play-in-rock-paper-scissors).

1. In [ZeroSumPlay.lean](../GameTheoryLib/Repeated/Learning/ZeroSumPlay.lean), $V_t(i)$ is the total payoff of the row $i$ against the past columns, and $U_t(j)$ is the
   total payment for the column $j$ against the past rows. The *gap* is $V_t(r_t)-U_t(c_t)$, for the choices $r_t$ and $c_t$. The claim is that it grows slower than each
   linear function of the time. For the induction, the numbers $V_0$ and $U_0$ are arbitrary, and the players choose from subsets of the rows and columns.
2. The induction is on the number of rows plus columns. Take $L$ so large that the claim holds after $L$ rounds if one row or one column is not available. Cut the time into
   blocks of the length $L$.
3. If a row or a column is not chosen in a block, then step 2 applies to this block. So the gap grows by at most $\epsilon L/2$.
4. If all rows and columns are chosen in a block, then all rows have nearly the same total payoff at the end, and so have all columns. The average of $`V_T(r_t)-V_0(r_t)`$ over
   the past rounds is equal to the one of $`U_T(c_t)-U_0(c_t)`$. So the gap is at most the one at the start plus a constant that depends only on $L$, the matrix and the errors.
5. So the gap is at most the one at the start plus this constant plus $\epsilon T/2$.
6. In [FictitiousPlayZeroSum.lean](../GameTheoryLib/Repeated/Learning/FictitiousPlayZeroSum.lean), compare the past choices with optimal strategies. This gives the value.
7. For a game with two players and the sum $k$ of the payoffs, the payoffs of the first player form a matrix. The payoff of the second player is $k$ minus this. If both
   players change their strategies one at a time, then the sum of the two new payoffs is at most $k+\epsilon$. If only one changes, this is the condition for an
   $\epsilon$-equilibrium.
8. The strategies form a compact set. So if there is only one equilibrium, then the beliefs converge to it.

**Older results.** For zero-sum games with two actions for each player, the library had a direct proof with a bound for the rate. The rate was only inside the proof. Now
`TwoPlayerGame.hasFictitiousPlayProperty_zeroSum` holds for all finite zero-sum games. The estimates of the direct proof stay in
[Interior.lean](../GameTheoryLib/Repeated/Learning/FictitiousPlayTwoPlayer/Interior.lean) and [Gaps.lean](../GameTheoryLib/Repeated/Learning/FictitiousPlayTwoPlayer/Gaps.lean).

Not covered: a bound for the number of rounds, and the game of Shapley, where the beliefs do not converge. The game is in [5AL](5AL.md).
