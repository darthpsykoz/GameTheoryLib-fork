# 5AN implementation notes · Regret matching and rationalizable actions

`[LT11]` §6.5 has a procedure that leads to the set of correlated equilibria, see 5M. In §1.4.4.2, the book says for the prisoner's dilemma that the sets of pure, mixed and
correlated equilibria have only one element. We show this for all finite games that iterated strict dominance solves. The proofs are our own.

1. In [CorrelatedRationalizable.lean](../GameTheoryLib/NormalForm/CorrelatedRationalizable.lean), let $D_i$ be the set of the actions of player $i$ that have a positive
   probability in a correlated equilibrium. After the recommendation $a$, player $i$ has a belief on $D$, the conditional law. The action $a$ is a best reply to this belief. So
   $D_i$ only has actions that are rationalizable by correlated beliefs.
2. If each player has only one such action, then the correlated equilibrium gives the probability one to this profile. A finite game has a mixed equilibrium, so this law is a
   correlated equilibrium.
3. By 5AM, the condition holds for dominance solvable games and for supermodular games with only one pure equilibrium.
4. In [RationalizablePlay.lean](../GameTheoryLib/Repeated/NoRegret/RationalizablePlay.lean), let the empirical law of play converge to the set of correlated equilibria. If a profile
   uses an action that is not rationalizable, then its probability is zero in each correlated equilibrium. So its frequency is at most the distance to the set, and tends to zero.
5. There are finitely many profiles. So the share of all rounds with such actions tends to zero. If only one profile is left, then its frequency tends to one.

**Compare with fictitious play.** In 5AM, the other actions disappear after finitely many rounds. Here, only their share tends to zero.

**Example.** In [PowerSteps.lean](../GameTheoryLib/Examples/Repeated/PowerSteps.lean), each gain is at most $225$, and there are eight actions. So the constant $1600$ of the
procedure is larger than $7\cdot225=1575$.

Not covered: a rate, and rules that only look at the own regret for fixed actions, which lead to coarse correlated equilibria.
