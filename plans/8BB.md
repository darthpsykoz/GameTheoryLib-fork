# 8BB implementation notes · Votes whose order does not matter

Follow `[Ban02]` §3 (Conditions C and S, Propositions 5 and 6) and §4 (Proposition 7).

1. **Amendments.** In [IssueByIssue.lean](../GameTheoryLib/Coalitional/IssueByIssue.lean), the last votes are against the status quo. By induction, the winner of each part is the option `a` or is defeated by it.
2. **Issues.** An outcome is a function on the issues. One agenda is enough for projects, where the values are yes and no, and for votes on numbers.
3. **Kramer's theorem.** Black's theorem of phase 2S gives the medians. We only need that the peak on one issue does not depend on the other issues.
4. **Projects.** More than half of the voters only pay if there are few projects. With many projects, compare the costs with the cost of project `m`.
5. **The example.** [RoadsAndParks.lean](../GameTheoryLib/Examples/Coalitional/RoadsAndParks.lean) has numbers for both parts.

**Compared with the source.**

- Banks assumes that there are no ties. We only ask that an option is defeated by the status quo or by `a`. An option that ties with the status quo is allowed.
- The list for the amendments need not contain all outcomes.
- In Proposition 7, he uses separable and strictly convex preferences on a box. We use single peaks on each issue that do not depend on the other issues, for any linear orders.
- Proposition 6 needs at least three voters. With one voter, the only project can win.

EconCSLib and LeanInfoTheory are not used here.

Not covered: agendas that the voters propose (Proposition 4), and the other models of the chapter.
