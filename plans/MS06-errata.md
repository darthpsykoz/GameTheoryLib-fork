# MS06 · Errata and proof notes

These are GameTheoryLib's working notes from the Lean formalizations ([10B1](10B1.md), [10B2](10B2.md), [10C](10C.md), [10D](10D.md),
[10E1](10E1.md), [10E2](10E2.md), [10P](10P.md), [10R](10R.md), [10S](10S.md), [10T](10T.md)) of Mailath and Samuelson, *Repeated Games and Reputations: Long-Run Relationships* (Oxford
University Press, 2006). “Proved” refers to the Lean statement or counterexample. Numbers and pages follow the printed book. Only the
sections that the plans cite were read.

The folk theorems that the library uses stand.

| Finding | Book | Status |
|---|---|---|
| [Payoffs with a product structure](#payoffs-with-a-product-structure) | Remark 14.1.1, p. 446 | True for two players, false for three, counterexample proved; already corrected by the authors |
| [Example 4.4.3](#example-443) | Example 4.4.3, pp. 117–118 | The strategies are not subgame perfect; the conclusion is right. Checked by hand |
| [Example 4.6.1](#example-461) | After Proposition 4.6.1, p. 133 | The proposition does not apply to this example, proved; the result for the example is right |
| [Proof of Proposition 4.6.2](#proof-of-proposition-462) | Proposition 4.6.2, p. 136 | The inequality for $L$ must be strict; the proposition is right. Checked by hand |
| [Proof of Proposition 4.6.3](#proof-of-proposition-463) | Proposition 4.6.3, pp. 139–140 | The punishment can be too short, and $v^i$ depends on the discount factor; a version is proved. Checked by hand |

## Payoffs with a product structure

The remark is about equilibria in which no player has to know the private states of the others. It says that the set $V$ of continuation
payoffs is the product of its projections $V_i$, because the payoff of each player does not depend on the own state (Lemma 14.1.1).

For two players this is right: the payoff of each player depends only on the state of the other one, so the two payoffs can be chosen
independently (`IsBeliefFree.range_payoff_eq` in [Factorization.lean](../GameTheoryLib/Repeated/PrivateMonitoring/Factorization.lean)).

For three players it is false. Let the action of Player 1 alone decide the payoffs of Players 2 and 3: both get $1$ or both get $-1$.
Each player gets a private fair bit in each round and plays it in the next round. No player can change the own payoff, so this is an
equilibrium for all beliefs. All states are possible. But Players 2 and 3 always have the same continuation payoff, so $V$ is not a
product. This is proved in [PrivatePayoffRange.lean](../GameTheoryLib/Examples/Repeated/PrivatePayoffRange.lean) (`isBeliefFree`,
`reachable` and `range_ne_product`).

**Known.** The authors already correct this. Their [list of corrections](https://web.sas.upenn.edu/gmailath/book) restricts the remark to two players.

**Repair.** State the remark for two players. The characterization in §14.2 is for two players.

## Example 4.4.3

The example constructs punishments for the game in Figure 4.4.2. The path for $T$ rounds has $Q$ rounds of $DD$, then rounds of $AD$, and
$S$ rounds of $BB$ at the end. For $T > 2Q + S$, each deviation restarts the punishment for the rounds that are left. The book says that
the most profitable deviation from $AD$ is in the first of these rounds.

This is not right. In the last round of $AD$, exactly $S$ rounds are left, and the new punishment is $BB$ in all of them. So Player 2 can
take $A$ instead of $D$, gets $4$ instead of $1$, and loses nothing. An example is $Q = 3$, $S = 9$ and $T = 16$, which satisfies all
conditions of the book.

**Repair.** Also for $T > 2Q + S$: if at most $Q + S$ rounds are left after a deviation, then play $AA$ until the end. Let $m + S$ rounds
be left after a deviation from $AD$. If $m \le Q$, then $AA$ is a sufficient threat, because $3m + 3 \le 2S$. If $m > Q$, then the restart
costs $Q \ge 3$, and the deviation gains $3$.

The conclusion of the example is right. For this game, it is proved with other strategies in
[SevereThreats.lean](../GameTheoryLib/Examples/Repeated/SevereThreats.lean) (`folk`). The mistake and the repair were checked by hand and
with a small computation, not in Lean.

## Example 4.6.1

After the proof of Proposition 4.6.1, the book says that the vector of the best equilibrium payoffs is infeasible in Example 4.6.1, and so the limit is efficient. The example only uses
pure actions. The best equilibrium payoff of each player is $4$. But $(4, 4)$ is feasible, because it is the middle between $(5, 3)$ and $(3, 5)$. This is proved in
[OscillatingHorizon.lean](../GameTheoryLib/Examples/Repeated/OscillatingHorizon.lean) (`favorites_feasible`).

**Repair.** Use Remark 4.6.2 instead: the limit in the example has more than one point, so it is efficient. This remark is proved in
[RenegotiationLimit.lean](../GameTheoryLib/Repeated/Finite/RenegotiationLimit.lean) (`IsRenegotiationLimit.not_forall_lt_of_ne`).

## Proof of Proposition 4.6.2

The length $L$ of the punishment is chosen with $L \min_i (v_i - u_i(a^i)) \ge M - \min_i v_i$. With equality, this can be too short.

Let $L (v_i - u_i(a^i)) = M - v_i$, and let player $i$ get $M$ by a deviation. The gain now is $(1 - \delta)(M - v_i)$. The loss later is $(1 - \delta)(\delta + \dots + \delta^L)(v_i - u_i(a^i))$, and
this is smaller for each $\delta < 1$.

**Repair.** Take a strict inequality. Then the proof works, and the proposition is proved in
[Renegotiation.lean](../GameTheoryLib/Repeated/Discounted/Renegotiation.lean) (`eventually_isWeaklyRenegotiationProof`).

## Proof of Proposition 4.6.3

**The length of the punishment.** The proof chooses $L$ with $L \min_i (u_i(a^\ast) - u_i(a^i)) \ge M - \min_i u_i(a^\ast)$. But after the punishment of $i$, the players do not return to $a^\ast$. They play a profile with payoffs $v^i$, and
$v^i_i$ can be less than $u_i(a^\ast)$. Player $i$ can deviate again from this profile. Then the gain is up to $M - v^i_i$, and the loss in each round is only $v^i_i - u_i(a^i)$. So $L$ can be too short.

**The worst equilibrium.** $v^i$ is the worst efficient equilibrium for $i$. The set of equilibria depends on the discount factor, but the statement fixes $v^i$ before it. In the proof, a new equilibrium exists only for large discount factors.

**Repair.** Take $L$ with $L (v^i_i - u_i(a^i)) > M - v^i_i$ for both $i$. Define $v^i$ for the equilibria of all discount factors together, or with a condition on the stage game. The second version is proved in
[StrongRenegotiation.lean](../GameTheoryLib/Repeated/Discounted/StrongRenegotiation.lean) (`eventually_isStronglyRenegotiationProof`).

## Author follow-up

No correspondence is recorded.
