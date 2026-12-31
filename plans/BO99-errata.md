# BO99 · Errata and proof notes

These are GameTheoryLib's working notes on Başar and Olsder, *Dynamic Noncooperative Game Theory* (2nd edition, SIAM, 1999). The statements that the Lean files cite were compared with the book.
Other sections were not read. The results that the library uses stand.

| Finding | Book | Status |
|---|---|---|
| [States that cannot be reached](#states-that-cannot-be-reached) | Theorem 6.6, p. 278, and Corollary 6.1, pp. 280–281 | “Only if” and uniqueness only hold at states that can be reached; not in Lean |
| [The reaction map](#the-reaction-map) | Proof of Proposition 3.16, p. 135 | Misprint |

## States that cannot be reached

Theorem 6.6 says that strategies are a feedback Nash equilibrium if and only if the equations (6.16) hold, and these are for all states $x$. But the inequalities (3.28) in the definition only
look at states that some strategies reach from the initial state. The proof also says this, and then goes on as if they were all states. For example, let the first of two steps
always lead to the state $0$, and let the cost of the second step be the square of the action. Then the rule “play $x$” in the second step satisfies the definition, but not (6.16) at $x=1$.
In the same way, the equilibrium of Corollary 6.1 is only unique at the states that can be reached.

**Repair.** Only ask for (6.16) at states that can be reached, or ask in the definition that the strategies are an equilibrium from each state. The library does the second
(`IsFeedbackNash` in [FeedbackNash.lean](../GameTheoryLib/Dynamic/FeedbackNash.lean)). It proves the direction from the equations to the equilibrium (`isFeedbackNash_of_stageNash`).

## The reaction map

In the proof of Proposition 3.16, the map $T^2$ goes from the strategies of the leader to those of the follower, as in Remark 3.18, and not the other way round.

## Author follow-up

No correspondence is recorded.
