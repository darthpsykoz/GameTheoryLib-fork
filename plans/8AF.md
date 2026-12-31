# 8AF implementation notes · Tribes

Follow `[Lin94]`, §4.1, Example 4.3 (page 1375).

1. In [Tribes.lean](../GameTheoryLib/Coalitional/Tribes.lean), the players are pairs of a tribe and a member. A vote is one set of members for each tribe. So the number of votes with a condition for each tribe is a product, and we use `Fintype.piFinset`.
2. The source chooses the size of the tribes such that yes and no have the same probability, up to rounding. It says that one can change the rule a little to get exactly $1/2$. We do not make this change. In our rule, the probability of yes is
   between $1/2$ and $3/4$.
3. The source gives the order of the influence for some numbers of players. For each $n\ge 2$, we take $2^b$ tribes with $b$ members and let the other players have no vote. For this, the file has a general result about players without a vote.
4. The constant 12 is not the best one.

Not covered: the influence of groups that are smaller than a tribe, and the fact that a group needs about $n/\log n$ members to decide almost always.
