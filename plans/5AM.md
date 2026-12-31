# 5AM implementation notes · Fictitious play and rationalizable actions

`[Rag02]` §12 (page 1709) says that fictitious play converges in "strongly dominance solvable" games and refers to a paper of Milgrom and Roberts (1991). `[LT11]` Table 6.2
(page 178) also lists dominance solvable games, with the comment "unbounded time". Both have no proof. The proofs here are our own. The result on supermodular games is a
known theorem of Milgrom and Roberts (1990). The two papers were not read.

1. In [FictitiousPlayRationalizable.lean](../GameTheoryLib/Repeated/Learning/FictitiousPlayRationalizable.lean), let all fictitious plays stay in the sets $D_i$ after the round
   $T$. An action outside of $D_i$ has a frequency of at most $T/t$ after $t$ rounds.
2. Let there be plays that use the action $a$ in later and later rounds. The beliefs before these rounds have a limit point $z$, since the strategies form a compact set. By step
   1, $z$ only uses actions in $D$. And $a$ is a best response to $z$, since it is one to the beliefs. So $a$ is a best reply to a belief on $D$.
3. So after some round, only best replies to beliefs on $D$ are in use. There are finitely many actions, so one round works for all of them and for all plays.
4. Repeat step 3. By 2L, only the rationalizable actions are left after finitely many steps.
5. In [Rationalizable.lean](../GameTheoryLib/NormalForm/Rationalizable.lean), a rationalizable action is never strictly dominated by another action, so it survives all rounds of
   elimination. If only one profile survives, then the play is equal to it.
6. In [SupermodularRationalizable.lean](../GameTheoryLib/NormalForm/SupermodularRationalizable.lean), let $x_i$ be the supremum of the rationalizable actions, and let $b_i$ be the
   greatest best response to $x$. If $a$ is a best reply to a belief on actions below $x$, then $a\vee b_i$ is also a best response to $x$. So $a\le b_i$. So $x_i\le b_i$ for each
   player, and then the greatest equilibrium is above $x$ by 2K. The lower bound is the same with the order turned around.

**The time.** The round after which nothing changes depends on the game, but not on the play. This is stronger than the comment in the table. There is no formula for it.

**Example.** In [PowerSteps.lean](../GameTheoryLib/Examples/Repeated/PowerSteps.lean), a link with the power $a$ has the quality $a/(8+b)$, where $b$ is the power of the other
link. Each link wants the quality $1/3$. The numbers are our own.

Not covered: a bound for the number of rounds, and other learning rules. Regret matching is in [5AN](5AN.md).
