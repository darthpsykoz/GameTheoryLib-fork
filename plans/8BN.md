# 8BN implementation notes · Bargaining in a parliament with a random proposer

Follow `[Ban02]` §4, Proposition 10. The chapter refers to Banks and Duggan (2000) for the proof. We did not read that paper, so the proofs here are our own.

1. **The definition.** In [RandomProposer.lean](../GameTheoryLib/Coalitional/RandomProposer.lean), do not model the whole game. State the conditions for stationary strategies without delay:
   the value of a new period, which proposals are accepted, and the best proposals. A member who is indifferent accepts.
2. **Existence.** Look for a fixed point in the space of expected utilities, not in the space of distributions. This space has finite dimension. Then each member needs only finitely
   many proposals, and the set of outcomes may be in a space of infinite dimension.
3. **Closed graph.** The main step is that the accepted proposals do not disappear suddenly. Use strict concavity if a coalition accepts two proposals, and compactness if it accepts only one.
4. **Patient members.** In [PatientProposers.lean](../GameTheoryLib/Coalitional/PatientProposers.lean), use Jensen's inequality for the whole result, not for each proposer.
   On an interval, a common member of two winning coalitions does the same work as a member with a veto.
5. **The source needs one more assumption.** The chapter allows that a member never proposes. In [SilentMember.lean](../GameTheoryLib/Examples/Coalitional/SilentMember.lean), this gives
   an equilibrium outside the core, for a majority rule and for a rule with a veto.

See the [errata notes](HGT-errata.md#members-who-never-propose).

EconCSLib and LeanInfoTheory are not used here.

Not covered: the claim that equilibria change continuously with the discount factors, and the claim that there is never a delay if all discount factors are smaller than one.
