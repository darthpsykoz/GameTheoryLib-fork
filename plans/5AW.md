# 5AW implementation notes · The electronic mail game

The source is `[MSZ20]`, Exercise 9.46, which has no solution in the book. The game is from `[Rub89]`. We did not compare the paper with our proof.

1. **The model.** A state is the number of messages that are sent. There are infinitely many states, but each type only considers one or two of them possible. So `SubjectiveGame` from 5Q fits, and we do not need a prior on an infinite set. `weights_belief` shows that the beliefs come from the law `P`.
2. **One proof for both players.** For each `n`, exactly one player cannot distinguish `n` and `n + 1` messages (`unsure n`). So the chain is one induction on `n`, and it uses the same lemma in each step.
3. **More general laws.** The proof only uses `M P (n + 1) < L P n`. In the story, the numbers `P n` decrease and `M ≤ L`.
4. **What the players know.** The text of the exercise only asks about the strategies. We also show that the players have beliefs about beliefs of any order, and no common belief.

**Compared with the source.** The two players have different payoffs for choosing `A` alone: in the normal state `1` for the first player and `0` for the second one, and in the unusual state the other way round. This may be a misprint. We allow any numbers that are not negative, so the theorem is true for both readings. With the numbers of the source, the assumption on the first player in the normal state is not necessary (`isBayesianEquilibrium_iff_of_pos`). If `M < 1`, then it is not an equilibrium that both choose `B` when both know that the state is unusual. So `isNashEquilibrium_stateGame` has an assumption about this.

Part (c) of the exercise asks for an opinion, so it is not covered. Other ways to send messages and other notions of almost common knowledge are not covered.
