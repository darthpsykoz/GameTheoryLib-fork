# 5AC implementation notes · Does it help a seller if the price can change?

Follow `[ACD02]`, §3 (pages 1909–1916) and §4.1 (pages 1926–1927). The seller has no costs, and the seller makes all offers.

1. In [FixedPrice.lean](../GameTheoryLib/Information/Trade/FixedPrice.lean), we prove the result of Stokey (1979) and of Riley and Zeckhauser (1983).
   The source uses it on page 1915 without a proof. We allow each law of the values on an interval $[a, b]$ with $a \ge 0$. We need no density and no
   monotone virtual values. The proof writes the payment as a mixture of fixed prices. We found this proof ourselves.
2. EconCSLib has the optimal auction of Myerson with densities. We did not use it, because our result needs no density.
3. In [RepeatedOffers.lean](../GameTheoryLib/Information/Trade/RepeatedOffers.lean), the source uses the rank $q$ of a type. We use the value itself.
   The state $w$ is the largest remaining value, so it falls. For uniform values, $w = 1 - Q$. The value function counts the probability of the remaining
   types, as $V(Q)$ in the equation (2).
4. We do not define sequential equilibria. The beliefs of the seller are part of the state: the remaining types are those up to $w$. Then we ask for a
   best answer after each state and each price. Both players compare with all plans.
5. We check only the buyers with $v \le w$. A buyer with $v > w$ can only be there after an own mistake. For such a buyer, the rule $A$ is not always a
   best answer: after a price a little below $A(v)$, it can be better to wait. The source asks for optimal strategies after any history (page
   1910), so formally it includes these buyers. They have the probability zero in the beliefs of the seller.
6. The law of the values must not have atoms, because the state does not say if the type $w$ is still there. The definition does not ask for this, but
   its text says it.
7. In [PatientBuyers.lean](../GameTheoryLib/Examples/Information/PatientBuyers.lean), the source has $\gamma = 1 - 1/\delta + \sqrt{1 - \delta}/\delta$ in
   the equation (17). For $s = \sqrt{1 - \delta}$, this is $s / (1 + s)$, and the buyers accept up to $s v$. The source derives the solution from the
   first-order conditions. We prove that it is an equilibrium.
8. The source says that the first price and the profit go to zero. We also prove that the gain of both players goes to $1/2$.

Not covered: other equilibria, uniqueness, offers by the buyer, and the folk theorem (§4.2). The general
conjecture of Coase is in [5AD](5AD.md).
