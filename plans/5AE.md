# 5AE implementation notes · Two users ask the same server

Follow `[LT11]` §9.5.1 (pages 268–271). The book lists the properties of the game without proofs. The proofs here are our own.

1. In [ServerRequests.lean](../GameTheoryLib/Examples/Repeated/ServerRequests.lean), a plan gives probabilities for each list of own earlier actions, as
   in (9.61). The game is studied until the server is free again after a packet or a missing packet. The cost `c` is one.
2. The payoff is the expected gain in the first `n` slots of this round. All results are for each `n` or for all large `n`. The book speaks about the
   average payoff over all rounds. We do not define this average.
3. For the plan with two steps of memory, let `wA`, `wB`, `wC` be the probabilities that the server is free after no, one or two requests in a row,
   and let `p` be the probability that it waits for the other user. The gain from here on is at least
   `-p + wB / 2 - (3/4)^n * (wA + wB + 4/3 * wC)`, as long as `wB + wC ≤ 2 * p`. The proof is an induction on `n`, with one inequality for each action
   of the other user.
4. For a plan that only looks at the last action, let `T` be the probability of a packet after a request. If `T < 1/2`, then the other user sends only
   packets, or one request and then only packets.
5. If `1/2 ≤ T`, then the other user follows its beliefs. First it sends a request. Now the server is free with the probability `r`, and waits for the
   other user with the probability `p`. If `r ≤ 4 * p`, then the other user sends a packet. If not, then it sends one more request and then a packet.
   After the packet, it starts again. This wins at least `1/10 - 2 * (9/10)^n`.
6. The amount `δ` depends on the plan. For `1/2 ≤ T`, it is `1/20`.

**Differences from the source.** The book gives the plan after TD and after SR. We also use the probabilities `1/3` and `2/3` after W, and `1/2` and `1/2`
after W and then SR. The plan `twoStep` never waits, so this only matters for lists that never occur. Two misprints are in the
[errata](LT11-errata.md#requests-to-a-server).

Not covered: the property that waiting is weakly dominated by sending a packet, uniqueness of the equilibrium strategies, and the game with batteries in
§9.5.2.
