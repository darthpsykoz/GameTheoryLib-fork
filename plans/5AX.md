# 5AX implementation notes · Games with a mediator

Follow `[Mye94]`, §2 for general Bayesian games and §3 for a sender and a receiver.

1. **Machines.** [Mediation.lean](../GameTheoryLib/Information/Bayesian/Mediation.lean) uses one model for all ways to communicate: reports go into a machine, and messages come out. This is the communication system of the source. The game with the machine is a `BayesianGame`, so the theorems from 5L apply. Strategies can be mixed.
2. **Plans.** A plan of a mediator is a machine whose reports are types and whose messages are actions. The definition of incentive compatibility has all changes of the report and the action at once, as in (5) of the source. We multiply by the probability of the type, so types of probability zero need no special case.
3. **The proof.** One lemma (`planPayoff_simulate`) says that each deviation from the plan can be copied in the game with the machine. The revelation principle and the equal payoffs follow from it.
4. **Two players.** [Mediator.lean](../GameTheoryLib/Information/Communication/Mediator.lean) uses `PersuasionGame` and `IsOptimalRule` from 5E. `isMediated_iff` connects the simple conditions (6) and (7) with the general definition.
5. **The example.** [CarrierPigeon.lean](../GameTheoryLib/Examples/Information/CarrierPigeon.lean) has the numbers of table 4. The source only sketches why perfect messages do not help. The source takes a pigeon that arrives with probability `1 / 3`. We allow each probability up to `1 / 2`. We checked the two best plans of the source.

**Compared with the source.** The source lets each type have any beliefs about the other types. Here the types have a common prior, because `BayesianGame` has one. Sets of types, reports and messages can be infinite, but laws have finite support.

Not covered: the other parts of the chapter, with several stages and sequential equilibria (§4 and later), and the question which plan the players should choose.
