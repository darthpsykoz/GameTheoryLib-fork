# 2BI implementation notes · Accident law and damages for broken contracts

Follow `[BeKo02]` §2. The chapter uses first-order conditions, or short arguments in words. The proofs here compare payoffs directly. So no derivatives and no convexity are needed.

1. **One proof for many rules.** In [AccidentLaw.lean](../GameTheoryLib/NormalForm/AccidentLaw.lean), a rule is only fixed where the chapter needs it. If both people take too little care, then any share between zero and one is allowed. This covers pure negligence, contributory negligence and comparative negligence at the same time. The proof adds the two conditions for an equilibrium.
2. **Reversed roles.** The chapter says in note 9 that a rule for the victim is a rule for the injurer with the names exchanged. We use this for the second theorem.
3. **Contracts.** In [ContractDamages.lean](../GameTheoryLib/NormalForm/ContractDamages.lean), the probability of a failure only depends on the seller, and the value only on the buyer.
4. **The example.** In [SparePart.lean](../GameTheoryLib/Examples/NormalForm/SparePart.lean), all equilibria have simple numbers.

**Compared with the source.**

- The chapter says that the injurer's standard can be "sufficiently large" if the victim has the efficient standard. We give a bound. The chapter also says that the equilibrium is unique. We prove this for the rules in the two theorems, but not for a large finite standard.
- For reliance damages, the chapter says that the buyer invests too little. This is a mistake, see the [errata](HGT-errata.md#damages-for-a-lost-investment).
- We assume that a delivery is always possible. Otherwise, the investment does not matter to a buyer who gets it back for sure.

EconCSLib and LeanInfoTheory are not used here.

Not covered: levels of activity, several injurers, errors of the court, and taking of land (equations (7) and (8)). Bargaining (the Coase theorem, §3) is in [phase 2BO](2BO.md).
