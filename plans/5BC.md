# 5BC implementation notes · Approximate common knowledge

Follow `[Gea94]` §14, which presents results of Monderer and Samet (1989). Their paper was not read.

1. **The definition.** In [CommonPBelief.lean](../GameTheoryLib/Information/Knowledge/CommonPBelief.lean), a player gives an event at least the probability `q`. We multiply this inequality by the probability of the information, so there is no division by zero. For common belief, some event `E` must be evident with probability `q`.
2. **One lemma for averages.** Let `S` be the union of all information sets of a player that meet `E`. Then `E` has at least the share `q` of `S`. This follows from the law of iterated expectations of phase 5O.
3. **Agreement.** The chapter uses the next theorem with a quadratic loss. We compare all players with the mean on `E`. This is shorter and gives the better bound `1 - q`.
4. **Almost the same information.** As in phase 5BB, `E` is one class of the new partition.
5. **Equilibria survive.** A player who cannot exclude `E` takes the given action. We need an equilibrium of the remaining game. A strategy is a function of the state, so the existence theorem of phase 1 applies directly.
6. **The example.** In [OneMessage.lean](../GameTheoryLib/Examples/Information/OneMessage.lean), there are three states. This is the electronic mail game of phase 5AW without answers.

**Compared with the source.**

- The last theorem is false as printed, see [the notes](HGT-errata.md#a-game-that-is-almost-common-knowledge). We prove it if the event itself is evident, and in general with twice the error and the given actions only in the given state.
- For almost the same information, we assume that all states have a positive probability. In a state without probability, a player could take any action, and then the new information is not enough for the actions.
- The payoffs only have to be bounded for changes of the own action in the same state.
- The game in the last theorem can change with the state, as long as the given actions are an equilibrium.

EconCSLib and LeanInfoTheory are not used here.

Not covered: events that are only evident on average, and actions that are only close to the given actions.
