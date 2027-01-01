# 5BE implementation notes · Juries where a share of the votes is enough

Follow `[Ban02]` §5, Proposition 12(b). The chapter refers to Feddersen and Pesendorfer (1998) for the proof. The proofs here are our own.

1. **The other votes.** In [JuryThreshold.lean](../GameTheoryLib/Information/Bayesian/JuryThreshold.lean), there are `a + b + 1` jurors, and `a + 1` votes are needed. A vote decides if `a` of the others vote for conviction and `b` do not.
2. **Two symmetric cases.** The case `a < b` is the case `b < a` with conviction and acquittal exchanged. We prove one lemma about real numbers and use it twice.
3. **A formula.** If the vote after one signal is certain, then the two probabilities of an acquittal have a fixed ratio. So the condition for an equilibrium becomes a linear equation after taking a root.
4. **Both sides of the share.** The limit needs that the needed share is between the two expected shares. This follows from the strict inequality for the logarithm.
5. **New lemmas in phase 5BD.** [Jury.lean](../GameTheoryLib/Information/Bayesian/Jury.lean) now has bounds for both errors for any equal strategies.

**Compared with the source.**

- The source says that an equilibrium exists for all large `n`. Here it exists for all `n ≥ 1`, and it is the only one of this kind.
- The needed share can depend on `n`, if it converges to a number between zero and one.

EconCSLib and LeanInfoTheory are not used here.
