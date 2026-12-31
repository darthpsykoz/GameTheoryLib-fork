# 5AL implementation notes · Fictitious play without a limit

`[Rag02]` §12 (page 1708) has the game of Shapley (1964). The rows of the payoffs are $(2,1),(0,0),(1,2)$, then $(1,2),(2,1),(0,0)$, then $(0,0),(1,2),(2,1)$. The only
equilibrium uses all actions with the probability $1/3$. The play starts with the first actions. The text says that the players go around in a cycle, that the runs get at least
four times longer in each cycle, and that the beliefs do not converge. The proof here does not need the lengths of the runs.

1. In [LimitPoints.lean](../GameTheoryLib/Repeated/Learning/FictitiousPlay/LimitPoints.lean), let the beliefs of a fictitious play converge to $z$. If the action $b$ is better than $a$
   against $z$, then it is better against the beliefs from some round on. So $a$ is not chosen any more, and its frequency tends to zero. So $a$ is not in use in $z$. This holds
   for each finite game.
2. In [ShapleyCycle.lean](../GameTheoryLib/Examples/Repeated/ShapleyCycle.lean), a pair is *bad* if both players get nothing. In a good pair, they get three together.
3. After a good pair, the next pair is good. For example, after the pair $(1,1)$ the first row is still the best one, and the second column does not become better than the first
   one. There are six good pairs, and the check is the same for each of them. Ties do not matter.
4. Let $V_t(i)$ be the total payoff of the row $i$ against the columns before the round $t$, and let $U_t(j)$ be the same for the column $j$. Then
   $`\max V_{t+1}+\max U_{t+1}\ge\max V_t+\max U_t+3`$, since the players could keep their last actions.
5. So the best payoffs against the beliefs are at least three in total. In the equilibrium, they are two. So the beliefs do not converge to it. By step 1, they do not converge at
   all.
6. The pairs $(1,2),(2,3),(3,1)$ are bad. Repeat them in this order. After three rounds, all actions have the same total payoff. So this is a fictitious play for one way to
   break the ties, and each action has the frequency $1/3$ in the long run.

Not covered: the order of the pairs, the lengths of the runs, and the theorem of Krishna and Sjöström on almost all games (page 1708).
