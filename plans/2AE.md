# 2AE implementation notes · Licenses for a patent

Follow `[Kam92]`, §§2, 3, 5 and 7 (pages 336–351).

1. In [Licensing.lean](../GameTheoryLib/Examples/NormalForm/Licensing.lean), we write the price as $c + K e - Q$, so $K = (a - c) / e$ as in (6). The
   source gives the quantities (3a) and (3b) without a proof. Uniqueness comes from the concave potential of the example
   [Cournot.lean](../GameTheoryLib/Examples/NormalForm/Cournot.lean). That file has a new theorem for firms with different costs per unit. Each firm
   can produce at most $(K + 1) e$, which is the demand at the price $c - e$. More would always be a loss.
2. The auction is not a game here. We take the value of a license from (10) and (11), and look for the best number of licenses. The source finds the
   maximum with derivatives and treats $k$ as a real number. We also take real numbers in the theorems about the maximum, and factor the differences.
3. For a fixed fee, the decision to buy is a game with two strategies for each firm. We say when a set of buyers is an equilibrium for a given fee.
   The source defines the value of a license in this way, but does not write down the condition for the other firms. We do not compute the best fee.
   Equation (22) for the value of a license lacks the factor $n$. It follows from (20) and (21) with this factor (`feeValue_of_le`), see the [errata](HGT-errata.md#licenses-for-a-fixed-fee).
4. For the payment for each unit, the formula (27) is a definition. We do not derive it from the game.
5. The last part of Proposition 3 says that the inventor gets less from payments for each unit than from an auction, if the patent is not drastic.
   This is true for real $k$. If $k$ must be an integer, then it can be false: for $n = 100$ and $K = 19 / 10$, the inventor gets less in every
   auction. We prove the comparison if $K$ is an integer or if $2 K \ge n + 1$. See the [errata](HGT-errata.md#payments-for-each-unit).
6. For Proposition 4, we show that the profit of all firms is never larger than $K e^2$, if $1 \le K$ and $2 K \le n + 1$. The auction reaches this
   for an integer $K$.

Not covered: new products (§4), a fixed fee together with a payment for each unit (§6), a payment for each unit for $K < 1$, the "chutzpah" mechanism
as a game (Propositions 5 and 6), and competition in prices (§8).
