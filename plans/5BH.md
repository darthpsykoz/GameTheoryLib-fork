# 5BH implementation notes · Statistics as a game against nature

Follow the appendix of `[Schw94]`. The articles by Schwarz (1987, 1991) on regression were not read.

1. **Mathlib first.** Mathlib has the risk, the Bayes risk and the minimax risk for random rules. In [MinimaxRules.lean](../GameTheoryLib/Information/Statistics/MinimaxRules.lean), only add the lemma on rules with a constant risk.
2. **The estimate.** In [ProportionEstimate.lean](../GameTheoryLib/Information/Statistics/ProportionEstimate.lean), use the binomial and the beta distribution of Mathlib. Get the mean of the beta distribution from the fundamental theorem of calculus. Do not divide by the probability of the data, so no conditional distributions are needed.
3. **Regression.** In [RegressionGame.lean](../GameTheoryLib/Information/Statistics/RegressionGame.lean), project on finitely many functions in $L^2$.
4. **The example.** In [FourExperiments.lean](../GameTheoryLib/Examples/Information/FourExperiments.lean), use four experiments, because the square root of four is a whole number.

**Compared with the source.**

- The source does not say if the statistician may choose at random. Our result also covers random estimates.
- For the regression, nature uses a normal distribution in the source. We take the given law of $x$ and only add or subtract one number. So nature does not need the normal distribution, and the same proof works for any finite set of functions of $x$.

EconCSLib and LeanInfoTheory are not used here.

Not covered: sequential tests, and random predictions in the regression game.
