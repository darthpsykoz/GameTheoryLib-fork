# 5AH implementation notes · Small steps in cross learning

Follow `[LT11]` §§6.4.2–6.4.3 (pages 162–165). The book says that cross learning with infinitesimal steps follows the replicator dynamics, and refers to Börgers
and Sarin (1993). This paper was not read. The proofs here are our own.

1. [Replicator.lean](../GameTheoryLib/NormalForm/Replicator.lean) has the dynamics (6.17). For the existence, use the scores
   from [Existence.lean](../GameTheoryLib/Population/Existence.lean), but for all players at the same time. The common part is now in
   [Tilt.lean](../GameTheoryLib/MathlibExtras/Tilt.lean).
2. In [SmallSteps.lean](../GameTheoryLib/Repeated/Learning/SmallSteps.lean), one round of cross learning with the step $l$ changes $x_i(c)$ by
   $`l u_i(a)([a_i=c]-x_i(c))`$. This is linear in $l$, so (6.15) holds without a limit.
3. **A fixed time.** Let $e_t$ be the average of the squared distance after $t$ rounds. The variance of one round is at most $l^2$ for each probability. The path
   of the dynamics differs from its tangent by at most $Kl^2$ on an interval of the length $l$. So $e_{t+1}\le(1+Ml)e_t+Bl^2$. For $lt\le T$, this gives
   $e_t\le BTe^{MT}l$.
4. **An action that is always better.** Let $c$ be better by at least $g\le1$, and let $p$ be its probability. Then the average of $e^{-gp/l}$ does not grow. To see
   this, fix the actions of the others, let $u$ be the payoff of $c$, and use $e^z\le1+z+z^2$ for $|z|\le1$. The terms cancel exactly:
   $(1-p)(gup-g^2p(1-p))+p(-gu(1-p)+g^2(1-p)^2)=0$.
5. By 5AG, the strategies come close to a pure profile. If this profile does not use $c$, then $p\le\delta$, and this has at most the probability
   $e^{-g(p_0-\delta)/l}$.

The points 3 and 4 answer different questions. For a fixed $l$, the players always settle in the end, although the replicator dynamics can go in circles.

The paths for several players are unique, see [9S](9.md#9s-one-path-from-each-start). Not covered: Arthur's rule (6.11)–(6.13) with its own normalization, steps that go to zero with the time, and Theorem
168.
