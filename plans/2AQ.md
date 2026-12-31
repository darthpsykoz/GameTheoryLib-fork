# 2AQ implementation notes · Costs of changing the action

Follow `[LT11]`, §5.5 (pages 144–146). The book has two players who take turns and minimize $`f_j(a_j)+\beta_t c(a)`$ plus the cost of the change. Here
the players maximize, there can be more of them, and the order of the turns is free. The payoffs only need an exact potential in each step.

1. **Finite costs** (Theorem 155). The player in turn can also keep the action. So the cost of a step is at most the increase of the payoff, and this is the
   increase of the potential. Add all steps. The potential $\Phi_t$ can depend on the time if
   $`\Phi_t(p_{t+1})\le\Phi_{t+1}(p_{t+1})`$. In the book, this holds since the weights $\beta_t$ go down, but only for $c\ge0$. See the
   [errata](LT11-errata.md#costs-of-a-change).
2. **The play stops** if each change costs at least $\varepsilon>0$, since the costs go to zero. This is our addition.
3. **Limits** (Lemma 7). The book assumes that the play converges. We have this version for continuous payoffs and costs that can change with the time. The
   book needs less for $f_j$ (lower semicontinuous), and it does not name the assumptions on $c$ and on the costs.
4. **Limits without convergence** (our addition). If only small changes are cheap, then the steps go to zero by item 1. So the profiles
   $`p_t, p_{t+1},\ldots,p_{t+B}`$ have the same limit along an ultrafilter. In this time, each player has a turn. Compare with
   [best replies in turns](2AM.md): there, best responses must be unique.
5. **Quadratic costs** (our addition). Move only the fraction $s$ of the way to a better action. With a concave payoff, the gain is at least $s$ times the
   full gain, but the cost is at most $`K s^2 d^2`$. For small $s$, this is a contradiction to an equilibrium with costs.
6. **Example.** In [FillTheChannel.lean](../GameTheoryLib/Examples/NormalForm/FillTheChannel.lean), the user in turn closes the fraction
   $`1/(1+\alpha)`$ of the gap to the capacity. So the gap shrinks to the fraction $`\alpha/(1+\alpha)`$ in each step, and the shares are geometric sums.
