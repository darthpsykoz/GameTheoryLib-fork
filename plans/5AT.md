# 5AT implementation notes · Private computation needs a majority

[`Lin94`](../REFERENCES.md), Theorem 3.5 (page 1369), says that the bound $n>2t$ of [5Y](5Y.md) cannot be improved. On page 1370, the source says that this follows because two players cannot compute "or", and refers to other papers.
The proof here is our own.

1. In `GameTheoryLib/Information/Communication/PrivacyLimit.lean`, a protocol has random choices and private messages in rounds. Each player sees the own number, the own choice and all messages that arrive.
2. **Weak privacy.** We only ask that the things a group sees are also *possible* for the other secret numbers. If they have the same probability, as in 5Y, then they are also possible. So the negative result is stronger with the
   weak definition. We do not need any probabilities.
3. **Two groups.** Let $T$ and the others both learn nothing else, and let all say yes in a run. There is a run in which only $T$ says yes and sees the same as before. There is also a run in which only the others say yes and see the same as
   before. The messages between the groups are the same in all these runs.
4. Combine the choices of $T$ from the last run with the choices of the others from the run before. Now everybody says no. By induction over the rounds, each player sees the same as in the own run, so each player still computes yes.
5. For more players, divide them into two groups with at most $t$ players each. This is possible for $2\le n\le2t$.
6. In `GameTheoryLib/Examples/Information/TwoProviders.lean`, two providers cannot find out in private if both say yes. But they can compare their answers. This example is our own.

The protocol of 5Y is not written as a `RandomProtocol`. So the two results are not one theorem in Lean.

Not covered: which functions two players can compute in private (Chor and Kushilevitz 1991), and the bound for players who do not follow the rules.
