# 8AW implementation notes · Bargaining with a cautious player

Follow `[Thoms94]` §5.3, Theorem 15. The chapter states the theorem without a proof. The proofs here are our own.

1. **Sure outcomes.** In [RiskAversion.lean](../GameTheoryLib/Coalitional/Bargaining/RiskAversion.lean), we only keep the payoffs from sure outcomes, as a set `K`. The outcomes themselves and the lotteries are not needed.
2. **Basic games.** The chapter asks that all efficient agreements are sure outcomes. We ask that each agreement is at most a sure outcome, and prove that this is the same.
3. **The new game.** It can contain all payoffs below a mixture, or only the mixtures. So the theorem fits both kinds of bargaining games in the library.
4. **The Nash solution.** The proof compares two products, and uses that the maximum is unique. No derivatives are needed.
5. **The example.** In [CautiousPartner.lean](../GameTheoryLib/Examples/Coalitional/CautiousPartner.lean), two players always get the same share. So both lose if one of them becomes cautious.

**Compared with the source.**

- The chapter says that the Nash solution is not "strongly risk sensitive", without an example. Our example shows it.
- For the Kalai–Smorodinsky solution, the chapter also says that the cautious player does not gain. We only prove the part about the other players. With more than two players, the solution need not be efficient in the games of our library.

EconCSLib and LeanInfoTheory are not used here.

Not covered: Theorem 16 (risk and units of utility), Theorem 17 (a bad sure outcome as the disagreement point), and solutions for different numbers of players (§6).
