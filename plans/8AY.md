# 8AY implementation notes · Votes on amendments

Follow `[Ban02]` §3, Proposition 3. The chapter refers to Banks (1985) for the proof. The proof here is our own, and the paper was not compared.

1. **The agenda.** In [Amendments.lean](../GameTheoryLib/Coalitional/Amendments.lean), the votes are a tree of the type `Agenda` from [8AB](8AB.md). So the theorems about voters who look ahead apply.
2. **The winner.** A private list `chain` goes through the options from the end and keeps each option that defeats all options kept so far. The winner is the head of this list. The proof is an induction on the list.
3. **The Banks set.** The definition uses a set `Y`, as in the chapter. The best option of `Y` is the one that defeats all others in `Y`. To get an order of the options from `Y`, we sort it.
4. **Options that all voters like less.** The chapter assumes an odd number of voters and the majority rule. We only need that two winning coalitions always have a common member.
5. **The example.** [RejectedAmendment.lean](../GameTheoryLib/Examples/Coalitional/RejectedAmendment.lean) uses the voters of [LastWord.lean](../GameTheoryLib/Examples/Coalitional/LastWord.lean).

Not covered: the claim that the Banks set has at least three options if no option defeats all others, voters who choose the order (Propositions 4 to 6), and committees.
