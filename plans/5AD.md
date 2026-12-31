# 5AD implementation notes · The Coase conjecture

Follow `[ACD02]`, Theorem 6 (page 1917) and Theorem 9 (page 1927). The definitions are from [5AC](5AC.md).

1. The source refers to Gul, Sonnenschein and Wilson (1986), Theorem 3, for the proof. We do not have this paper. For Theorem 6, page 1917 also derives
   the result from Theorem 4, which bounds the number of rounds, but it has no proof of this bound. The proof in
   [CoaseConjecture.lean](../GameTheoryLib/Information/Trade/CoaseConjecture.lean) is our own. It works with a gap ($l > 0$) and without a gap ($l = 0$).
2. Our equilibria are special. The next price depends only on the state, and the seller never mixes. The source calls these equilibria strong-Markov
   (page 1927). A stationary equilibrium of the source can use mixed prices after a mistake of the seller. We do not treat these. For the case with a
   gap, Theorem 6 holds for all sequential equilibria. We do not prove this.
3. Our definition asks for best answers of all values in $[0, w]$, also of values that never occur, such as $v < l$. The source only has the types that
   occur. So an equilibrium of the source must first be extended to these values. We do not prove that a simple equilibrium exists for each law. For
   uniform values, 5AC gives one without a gap, and [KnownGain.lean](../GameTheoryLib/Examples/Information/KnownGain.lean) gives one with a gap.
4. We assume that higher types accept higher prices, and that no price is negative. In the source, these are results of Fudenberg, Levine and Tirole
   (1985): the first is Lemma 1, and page 1925 cites the second.
5. The discount factor replaces the time between two offers: $\delta = e^{-r z}$, and $z \to 0$ means $\delta \to 1$.
6. The bound for $\delta$ does not depend on the equilibrium. For the law, it uses only $l$, $b$ and the probability of some interval below
   $l + \varepsilon / 2$.
7. The example in KnownGain is our own. The values are uniform on $[l, b]$. The condition $b \le 2 l$ means that $l$ is also the best price of a seller
   who has only one offer. Page 1915 has a similar case for two values. (Remark without a proof in Lean: for larger
   $b$, a first price a little above $l$ is better for the seller.)
8. The law has no atoms. So the model with two values (Theorem 5) is not included.

Not covered: Theorem 4 (existence and uniqueness), Theorem 5, the second part of Theorem 6 (all trade ends early), Theorem 10, and offers by the buyer.
