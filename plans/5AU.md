# 5AU implementation notes · Agreement needs t + 1 rounds

[`Lin94`](../REFERENCES.md), Theorem 2.1 (ii) (page 1346), says that `t + 1` rounds are enough, and that fewer rounds are not. The first part is in [5W](5W.md). The source gives no proof of the second part. The method here, with links
between situations in layers, is from `[MR02]`. We wrote the details for bad players who can send any messages.

1. In `GameTheoryLib/Information/Communication/RoundBound.lean`, at most one player lies in each round. After a lie, this player follows the protocol again. This is allowed, because a bad player can do anything.
2. In `RoundProtocol.run`, the states of bad players have no meaning for the result. But they are computed as in the protocol. So a situation is a state for each player, also for the liars.
3. **Links.** Two situations are linked if at most one player has a different state. By induction over the rounds, all situations are connected through links.
4. **The end.** For two linked situations, we need a player who is good in both runs and has the same state. At most $2R+1$ players do not work, where $R\le t$ is the number of rounds. The result of 5W gives more than $3t$ players, and this is
   enough. For $t=0$, use that there are two players.
5. We do not need that the bad players in linked situations are almost the same. This makes the proof shorter, but it needs more than $2t+1$ players.

Not covered: the bound for players who only stop to send messages, and protocols that end earlier if there are fewer liars.
