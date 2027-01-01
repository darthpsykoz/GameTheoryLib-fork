# 5BF implementation notes · Why a parliament gives power to a committee

Follow `[Ban02]` §5, Proposition 13. The chapter refers to Gilligan and Krehbiel (1987) for the proof, and to Crawford and Sobel (1982) for the
equilibria with intervals. We did not read these papers. The proofs here are our own.

1. **The open rule.** In [OpenRule.lean](../GameTheoryLib/Information/Communication/OpenRule.lean), the messages can have any type. The policy is a decreasing function of the state, so it is
   continuous except at countably many points.
2. **A formula for the loss.** Integrate the derivative of `t * U t`, where `U t` is the payoff of the committee. Together with the best choices of the parliament, this gives
   the loss of the parliament, up to the outcome in the state `1`. So we do not need to know all equilibria.
3. **Intervals.** The borders satisfy `t (i + 1) - 2 * t i + t (i - 1) = -4 * c`. The states at a border are indifferent, and this is enough because the policies decrease.
4. **The closed rule.** In [ClosedRule.lean](../GameTheoryLib/Information/Communication/ClosedRule.lean), cut the states into four intervals and compare the losses on each one.
5. **The comparison.** The loss is about `c / 3` or more under the open rule, and about `c ^ 2` under the closed rule.

**Compared with the source.**

- The source compares with the open-rule equilibrium that has the most intervals. We compare with all equilibria under the open rule.
- The source does not say where the old policy `s` is. We assume `-1 < s < 0`, and then the four intervals exist for small `c`. The bound for `c` depends on `s`.
- Under the closed rule, we use the equilibrium of the source. We do not say that it is the only one.
- The source asks for the best decision of the parliament for its belief after each proposal. We ask that the whole rule is best in advance, and that each decision is best for some belief. We do not
  check that this belief follows from the rule of Bayes after the proposals that the committee uses.
- One sign in the source is a misprint, see the [errata](HGT-errata.md#the-answer-to-an-interval).

EconCSLib and LeanInfoTheory are not used here.
