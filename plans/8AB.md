# 8AB implementation notes · Agendas

Follow `[Mou94]`, §3.2 (pages 1106–1108), for trees in which each vote has two sides. Use the votes of [8Z](8.md#8z-votes-over-several-options).

1. In [Agenda.lean](../GameTheoryLib/Coalitional/Agenda.lean), an agenda is a binary tree. The winner is found from the bottom to the top. In a tie, the
   left side wins. The relation between the options can be any relation, so the file does not need voters.
2. The source refers to the literature for the top cycle and does not state the theorem. The statement and the proof here are our own version of this
   known result. To add an option, replace an option in the tree by a vote that this option wins.
3. For an infinite set of options, chains of defeats still give an agenda with a given winner (`Agenda.exists_winner_eq_of_reflTransGen`). With McKelvey's
   theorem of [8AA](8AA.md), the person who writes the agenda can then choose each point of the space.
4. In [AgendaVoting.lean](../GameTheoryLib/Coalitional/AgendaVoting.lean), a plan has one choice for each vote in the tree. Voters who look ahead choose
   the part with the better winner. Here an indifferent voter chooses the left part.
5. Theorem 5 of the source has two parts. It says that the iterated elimination of dominated plans leaves one result, and that this is the result of the
   subgame perfect equilibrium. We only prove the second part, for votes with two sides: to look ahead is an equilibrium for each part of the tree, and the
   result is the winner. There are other Nash equilibria, for example if all voters always choose the left part and no voter can change this alone.
6. The example in [LastWord.lean](../GameTheoryLib/Examples/Coalitional/LastWord.lean) is our own version of a known effect. The voters look ahead, but the
   result is worse for all of them than another option.

Not covered: the iterated elimination of dominated plans, votes with more than two sides, a different voting rule for each vote (Theorem 5
allows this), and agendas in which each new option meets the winner so far. For the last kind, fewer options can win.
