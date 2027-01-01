# 8BH implementation notes · All first players lose the same percentage

Follow `[Thoms94]` §6.5, Theorem 25. The chapter refers to Chun and Thomson (1989), which we did not read, and gives no proof. The proof here is our own.

1. **Families.** In [RelativeGuarantees.lean](../GameTheoryLib/Coalitional/Bargaining/RelativeGuarantees.lean), a solution is a family with one rule for each set of players. The axioms only speak about comprehensive games with the disagreement point zero.
2. **The guarantee.** The chapter takes the infimum of a quotient of quotients. We ask for an inequality without fractions, so we do not need to divide by zero.
3. **Kalai–Smorodinsky.** We need a symmetric game for many players such that the given game remains for the first players. For two players, phase 8AX uses a circle with three players. For any number of players, we use the vectors with entries in `ZMod 3`. Two different translations of the unit vectors have at most one vector in common.
4. **Egalitarian.** The large game is the same as in phase 8AX.

**Compared with the source.**

- We prove "if and only if" in both cases.
- We also prove that a relative guarantee cannot be larger than one.

EconCSLib and LeanInfoTheory are not used here.

Not covered: the other comparisons in §6.5, and the replication of players in §6.6.
