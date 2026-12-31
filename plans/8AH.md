# 8AH implementation notes · Committees of committees

Follow `[Lin94]`, §4.2, Theorem 4.5 and the example of the iterated majority of three (page 1380).

1. The source calls a rule symmetric if the opposite votes give the opposite answer. In [Committees.lean](../GameTheoryLib/Coalitional/Committees.lean), we call this neutral, because a symmetric game usually has another meaning.
2. **Three committees.** The source gives no formula. For a neutral rule, the influence of a group gives the probability that the group can reach yes. The committees vote independently, so the influence for three committees is a polynomial in the
   influences for one committee.
3. The count for independent committees is the same as for the tribes in [8AF](8AF.md). The lemma `card_forall_blockVotes` is now public.
4. **Repeated committees.** `Voter d` is a type that is defined by recursion. So the induction on $d$ needs no renaming of the voters.
5. The source says that a group of $k$ voters has an influence of the order $`k/n^\alpha`$ with $`\alpha=\log 2/\log 3`$. We prove this with the constant one, and also that a group of $`n^\alpha`$ voters can be enough.

Not covered: the circle game (Theorem 4.4), where each voter has only an influence of the order $\log n/n$.
