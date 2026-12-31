# 2AI implementation notes · Users who only disturb receivers near them

Follow `[LT11]`, §9.3.3 (pages 262–264).

1. The book has three receivers whose ranges can overlap. It says that this extends to finitely many ranges. In
   [SpatialAccess.lean](../GameTheoryLib/Examples/NormalForm/SpatialAccess.lean), there are any receivers, and each one hears any set of users.
2. The book lists equilibria for no price: with three, two and one successful transmissions (C3, C2, C1), and with none (C0). The first three have a
   common reason: all transmissions are successful, and each receiver hears a user. We prove this for each price from zero to one. For C0, we only have
   fixed actions, but the book also allows any mixed strategies of the other users.
3. The price $c$ is our addition. It has the same meaning as in §9.2.2. Without a price, there is always an equilibrium: all users transmit. With a price,
   this is not clear, and the equilibria are the stable sets of [StableSet.lean](../GameTheoryLib/Coalitional/StableSet.lean). In graph theory, such a set is
   called a kernel. These results are not in the book.
4. The circle with three users is possible in Figure 9.1. Take one user in each of the areas $A_{12}$, $A_{23}$ and $A_{13}$, who send to the receivers
   $1$, $2$ and $3$. Then the first disturbs the second, the second disturbs the third, and the third disturbs the first.
5. At most one transmission is successful for each receiver. So C3 has the best sum of payoffs, as the book says.

Not covered: the numbers of equilibria. Equilibria in mixed strategies for a price are in [2AJ](2AJ.md).
