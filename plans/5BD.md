# 5BD implementation notes · Voting in a jury

Follow `[Ban02]` §5, Proposition 12(a). The chapter refers to Feddersen and Pesendorfer (1998) for the proof. The proofs here are our own.

1. **The game before the signals.** In [Jury.lean](../GameTheoryLib/Information/Bayesian/Jury.lean), the jurors choose a probability for each signal, and the payoff is the probability of the right verdict. The definition draws first the signals and then the votes. The [theorem of Harsanyi](../GameTheoryLib/Information/Bayesian/Defs.lean) says why it is enough to look at this game: each signal has the probability `1 / 2`.
2. **The set of votes for conviction.** The votes are a finite set of jurors. So the probabilities are sums over all sets, and a change of one vote splits the sum into two parts.
3. **Chebyshev without measures.** The variance of the number of votes is an identity for Bernstein polynomials in Mathlib.
4. **Unanimity.** In [JuryUnanimity.lean](../GameTheoryLib/Information/Bayesian/JuryUnanimity.lean), the payoff is linear in the two probabilities of one juror. So an equilibrium is a condition on two signs.
5. **The limits.** We compute them. The source only says that they are not zero.

**Compared with the source.**

- The jury has `m + 1` members, because the exponent is the number of the other jurors.
- The source says that sincere votes are an equilibrium for the majority rule, for five jurors. Here it is for each odd number. The bound for the errors is not in the source.

EconCSLib and LeanInfoTheory are not used here.

Not covered: Proposition 12(b), for voting rules where a fixed share of the votes is enough. We only have the majority rule.
