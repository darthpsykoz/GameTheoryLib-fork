# 2AN implementation notes · One equilibrium for almost all gains

Follow `[LT11]`, §8.2.1.1 (page 214). The book says that the equilibrium for parallel channels is unique with probability one, and that Mertikopoulos and
others (2011) prove this. We did not read this paper. The proof here is our own.

1. All equilibria have the same total power $T_q$ on each channel, with the noise (2AM). At an equilibrium, user $i$ has a level $\nu_i$. We have
   $`\nu_i\le T_q/h_{iq}`$, with equality on the channels that the user uses. So $\nu_i$ is the minimum of these numbers, and it is the same for all
   equilibria.
2. Let $d$ be the difference of two equilibria. Where $d$ is not zero, $`h_{iq}=T_q/\nu_i`$. This is a product of a number for $i$ and a number for $q$.
3. Let $`e_{iq}=d_{iq}/\nu_i`$. The rows of $e$ have the sum zero, because each user spends the whole budget. The columns also have the sum zero, because
   the received powers are equal.
4. In [GenericProducts.lean](../GameTheoryLib/MathlibExtras/GenericProducts.lean), we show that this is not possible for almost all gains, unless $e=0$. Take
   logarithms. If $e$ is not zero, then the logarithms of the gains are orthogonal to $e$. This also holds for each other matrix with zero sums that is
   zero wherever $e$ is zero. So it is enough to choose one matrix for each set of places. There are finitely many sets, and each one gives a subspace
   of measure zero.
5. The exponential function maps sets of measure zero to sets of measure zero.

The set of exceptions does not depend on the noise and the budgets. The gains are almost all with respect to the Lebesgue measure on all matrices, and we
only look at positive gains. So the result holds with probability one for each law of the gains with a density on the positive matrices.

If all gains are equal, then there can be infinitely many equilibria (`infinite_equilibria` in 2AK, where the cross gain is one).

Several antennas follow in [2AW](2AW.md).
