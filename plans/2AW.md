# 2AW implementation notes · Users and receivers with several antennas

`[LT11]`, §§8.2.1 and 8.2.2, refers to papers of Belmega, Lasaulce, Debbah and others for all proofs. We have not compared these papers. The proofs here are our own.

1. **One game.** Users choose covariance matrices $Q_i^s$ for each public signal $s$. The receiver decodes the users in groups. A number $r_s(i)$ gives the group of user $i$, and the
   interference comes from all other users $j$ with $r_s(j)\le r_s(i)$. If all numbers are equal, then each user treats all others as noise. If they are all different, then the receiver decodes one
   user after the other. See [MultipleAntennas.lean](../GameTheoryLib/Examples/NormalForm/MultipleAntennas.lean). The noise has the identity as covariance matrix, so the factor $\rho$ of the
   book is a part of the channel. The library uses natural logarithms.
2. **The slope.** From the tangent of the logarithm of the determinant, the change of the rate between two points is between the slopes at both points. With dominated convergence, this gives the
   slope of the average rate in [LogDetIntegral.lean](../GameTheoryLib/MathlibExtras/LogDetIntegral.lean). It is an average of terms with the trace of $`X^{-1}H_i(Q'_i-Q_i)H_i^*`$.
3. **The inequality for traces.** For one channel, let $X_m$ be the covariance matrix of the noise and the groups up to $m$, and $Y_m$ the same for other choices. Let $D_m=X_m-Y_m$ and
   $`\langle U,V\rangle_m=\mathrm{Re} \mathrm{tr}(UX_m^{-1}VY_m^{-1})`$. Then the sum of the slopes is
   $`\sum_m\langle D_m-D_{m-1},D_m\rangle_m`$. Each term is half of $`\langle D_m,D_m\rangle_m-\langle D_{m-1},D_{m-1}\rangle_m+\langle D_m-D_{m-1},D_m-D_{m-1}\rangle_m`$.
   The weights fall with $m$, so $`\langle D_{m-1},D_{m-1}\rangle_m\le\langle D_{m-1},D_{m-1}\rangle_{m-1}`$, and the first two parts are a telescoping sum. So the sum is at least half of
   $`\sum_m\langle D_m-D_{m-1},D_m-D_{m-1}\rangle_m`$. It is only zero if each group sends the same signal in both cases. See [LogDet.lean](../GameTheoryLib/MathlibExtras/LogDet.lean).
4. **One equilibrium.** By 2AV, a correlated equilibrium and a pure equilibrium have the same received signals of each group for almost all channels.
   So the rest is a question about the channel: does $`\sum_iH_iA_iH_i^*=0`$ for almost all channels imply that all $A_i$ are zero?
5. **Fast fading.** The sum is continuous in the entries, and the Gaussian law gives a positive probability to each nonempty open set. So the sum is zero for all channels. Let only one user send, and
   use polarization. See [MultipleAntennasFading.lean](../GameTheoryLib/Examples/NormalForm/MultipleAntennasFading.lean).
6. **Fixed channels.** Now $`HAH^*=0`$ does not imply $A=0$. But at an equilibrium, no user sends in a direction $u$ with $Hu=0$: the user could remove this direction and use the power
   for all directions. So the difference $A$ of two equilibria satisfies $Au=0$ if $Hu=0$. With $`HAH^*=0`$, this gives $A^3=0$, and so $A=0$.
   See [MultipleAntennasFixed.lean](../GameTheoryLib/Examples/NormalForm/MultipleAntennasFixed.lean).

Not covered: the approximations for many antennas in (8.12) to (8.15). The convergence of water-filling follows in [2AX](2AX.md).
