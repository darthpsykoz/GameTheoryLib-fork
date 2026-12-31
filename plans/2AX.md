# 2AX implementation notes · Repeated water-filling with several antennas

`[LT11]`, §8.2.1.1, pages 213 and 214, has users with several antennas who send to one receiver. The receiver treats all other users as noise, and the users repeat water-filling. The book says that
this converges to an equilibrium with the largest sum rate, and it refers to a paper of Yu and others (2004). We have not compared the paper. The proofs here are our own, in
[MultipleAntennasPlay.lean](../GameTheoryLib/Examples/NormalForm/MultipleAntennasPlay.lean).

1. **The potential.** The sum rate $`\sum_sp_s\mathbb E\log\det(I+\sum_iH_iQ_i^sH_i^*)`$ is an exact potential. The other term in the rate of user $i$ does not depend on the matrices of user $i$.
   This is the sum rate if the receiver decodes one user after the other. It is not the sum of the payoffs.
2. **Maxima.** By 2AW, all equilibria have the same received signals. So they have the same sum rate, and a maximum is one of them. So the equilibria are exactly the maxima.
3. **One best reply.** Fix the matrices of the other users. A best reply is an equilibrium of the game in which each other user has only one choice. So we can use the results of 2AW again.
   There are two cases with one best reply. The channel of each single user tells its matrices apart, or the channels are fixed and not zero and only the power counts for the budget. In the second
   case, a user does not waste power in a direction that does not reach the receiver.
4. **Convergence.** In 2AM, there is a general result for players who take turns, with a continuous potential on compact sets and one best reply for each player. Each limit point is an equilibrium. So
   each continuous function that has the same value at all equilibria converges. We use it for the sum rate, for the received signals, and for the matrices if there is only one equilibrium.

With fixed channels, there can be many equilibria. Then we do not prove that the matrices converge. We prove that the sum rate and the covariance matrix of the received signals converge. This is
weaker than the claim of the book.

A channel that is zero has more than one best reply. Such a user does not change the sum rate, but we do not include this case.

Not covered: the speed of the convergence, users who change at the same time, and several receivers.
