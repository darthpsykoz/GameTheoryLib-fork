# 8BM implementation notes · Committees and ministries that each decide one issue

Follow `[Ban02]` §4, Propositions 8 and 9. The chapter gives a short proof of Proposition 8 with medians and Brouwer's theorem, and we follow it.
For Proposition 9 it refers to Austen-Smith and Banks (1990), which we did not read, so this proof is our own.

1. **Committees.** In [IssueCommittees.lean](../GameTheoryLib/Coalitional/IssueCommittees.lean), write the median of a committee as the minimum over all majorities of the largest best number
   in the majority. Then it is clearly continuous, and committees of any size are allowed. Brouwer's theorem gives a fixed point.
2. **Less is needed.** The chapter assumes disjoint committees with an odd number of members. The proof needs neither. A tie is not a majority, so it does not change the decision.
3. **Ministries.** In [Ministries.lean](../GameTheoryLib/Coalitional/Ministries.lean), use squared distances. Two parties can never both gain from a change away from the median,
   because the sum of their losses does not become smaller on any issue.
4. **The example.** In [ThreeMinistries.lean](../GameTheoryLib/Examples/Coalitional/ThreeMinistries.lean), the median is not the ideal of a party. So the government has two parties.
   The chapter has an example with nine voters in which the committees do not choose the outcome that no majority can improve on. Our example with five voters shows the same.

EconCSLib and LeanInfoTheory are not used here.

Not covered: the model of Laver and Shepsle with more parties, and Proposition 10.
