# 2AG implementation notes · How do users of a shared channel find a solution?

Follow `[LT11]`, §9.2.1.6 (pages 251–252), equations (9.13)–(9.16).

1. In [AccessAdjustment.lean](../GameTheoryLib/Examples/NormalForm/AccessAdjustment.lean), a solution meets each need with "at least". The book asks for
   equality in (9.13). At the smallest solution, both are the same.
2. The book chooses the solution with the smallest effort, for example with the smallest sum. We prove more: one solution is the smallest for each
   user at the same time.
3. Our step is (9.16). There the user divides by $\omega(t)$, which is zero if somebody always transmits. Then (9.16) is not defined. We say that a user
   who cannot be successful often enough always transmits. If (9.16) is defined, then both steps are the same.
4. The book says that (9.16) converges to a solution from each start, without a proof. This is false. Take two users who need $1/10$ each and start with
   $19/20$. The needs are possible, but both users transmit always after one step. Then (9.16) is not defined, and with our step nothing changes any
   more. We prove the convergence for each start at or below the smallest solution. Other starts can also work, but we do not say which.
5. For two users, the book gives the sufficient condition $\rho_1 + \rho_2 \le 1/4$. The exact condition is $\sqrt{\rho_1} + \sqrt{\rho_2} \le 1$, and
   $\rho_1 + \rho_2 \le 1/2$ is sufficient.
6. The needs are positive in the results about the steps. A user with the need zero can stay silent, so we can leave
   this user out.

Not covered: the exact condition for more than two users, all starts from which the users succeed, and users who do not see $\omega(t)$.
